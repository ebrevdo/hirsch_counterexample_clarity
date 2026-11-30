import HirschJournal.HierarchyNames
import HirschJournal.OutputTranslation

/-!
# Reading the native class in its physical subtree

The direct class records its origin and the positive-height recursion
adds only the actual price attachment. This identifies the local output
normal with the linear representative in the declared physical coordinates.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha T S : Type} [DecidableEq Client]
variable [Fintype L] [Fintype C] [Fintype T] [Fintype S]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C Alpha → LevelSlice L C T S)

local notation "Name" => coordinateNames fallback ms time slope probes load
local notation "Native" => nativeSlice fallback ms time slope probes load

structure ClassRoute (Client L : Type) where
  client : Client
  direct : DirectClass L
  path : List (Client × L × ℕ)

/-- The native class's originating module and path to the current module. -/
def classRoute :
    (height : ℕ) → (m : ModulePlacement Client L C Alpha) →
      ((Native) height m).Class → ClassRoute Client L
  | 0, m, _ => ⟨m.1,.leaf,[]⟩
  | _height + 1, m, .inl (i,false) => ⟨m.1,.f i,[]⟩
  | _height + 1, m, .inl (i,true) => ⟨m.1,.g i,[]⟩
  | height + 1, m, .inr ⟨j,k⟩ =>
    let child := (children ms m.1 height).get j
    let label := (child.2.parent.map Prod.snd).getD fallback
    let route := classRoute height child k
    {route with path := route.path ++ [(m.1,label,height + 1)]}

omit [DecidableEq Client] [Fintype L] [Fintype C] [Fintype T] [Fintype S] in
private theorem propagated_append {C : Type} (ε : ℕ → ℝ)
    (path tail : List (Client × L × ℕ))
    (output : PhysicalSpace Client L C →ₗ[ℝ] ℝ) :
    propagatedNormal ε (path ++ tail) output =
      propagatedNormal ε tail (propagatedNormal ε path output) := by
  induction path generalizing output with
  | nil => rfl
  | cons a path ih =>
    obtain ⟨parent,i,height⟩ := a
    exact ih _

/-- The normal of every native class is the actual global physical
representative after pulling coordinates back by their declared names. -/
theorem native_output_normal (ε : ℕ → ℝ) :
    ∀ height (m : ModulePlacement Client L C Alpha), m ∈ ms → m.2.height = height →
      (∀ n ∈ ms, 0 < n.2.height → (load n).data.ε = ε n.2.height) →
      ∀ k c (point : PhysicalSpace Client L C),
        let route := classRoute fallback ms time slope probes load height m k
        ((Native) height m).output k c (point ∘ (Name) height m) =
          propagatedNormal ε route.path (directNormal route.client c route.direct) point := by
  intro height
  induction height with
  | zero => exact fun _ _ _ _ _ _ _ => rfl
  | succ height ih =>
    intro m hm hh scale k c point
    rcases k with ⟨i,part⟩ | ⟨j,k⟩
    · cases part <;> rfl
    let child := (children ms m.1 height).get j
    let label := (child.2.parent.map Prod.snd).getD fallback
    have hChild := mem_children_iff.mp (List.get_mem (children ms m.1 height) j)
    have hScale := scale m hm (by omega)
    rw [hh] at hScale
    have hchild := ih child hChild.1 hChild.2.1 scale k c point
    dsimp only at hchild
    change priceNormal m.1 label point +
      (load m).data.ε * ((Native) height child).output k c
        (point ∘ (Name) height child) =
      propagatedNormal ε
        ((classRoute fallback ms time slope probes load height child k).path ++
          [(m.1,label,height+1)])
        (directNormal (classRoute fallback ms time slope probes load height child k).client c
          (classRoute fallback ms time slope probes load height child k).direct) point
    rw [hScale, hchild, propagated_append]
    rfl

omit [DecidableEq Client] [Fintype L] [Fintype C] [Fintype T] [Fintype S] in
private theorem offset_append (ownerHeight : Client → ℕ) (shift ε : ℕ → ℝ)
    (path tail : List (Client × L × ℕ)) (initial : ℝ) :
    outputOffset ownerHeight shift ε (path ++ tail) initial =
      outputOffset ownerHeight shift ε tail (outputOffset ownerHeight shift ε path initial) := by
  induction path generalizing initial with
  | nil => rfl
  | cons a path ih =>
    obtain ⟨parent,i,height⟩ := a
    exact ih _

/-- The installed physical class reading has exactly the predicted affine
offset in local charts. At the root the root's own shift is zero. -/
theorem native_output_offset (ε shift : ℕ → ℝ) (ownerHeight : Client → ℕ) :
    ∀ height (m : ModulePlacement Client L C Alpha), m ∈ ms → m.2.height = height →
      (∀ n ∈ ms, ownerHeight n.1 = n.2.height) →
      (∀ n ∈ ms, 0 < n.2.height → (load n).data.ε = ε n.2.height) →
      (∀ n ∈ ms, 0 < n.2.height → (load n).data.childShift = shift (n.2.height - 1)) →
      ∀ k c,
        let route := classRoute fallback ms time slope probes load height m k
        outputOffset ownerHeight shift ε route.path (shift (ownerHeight route.client)) =
          shift height + ((Native) height m).offset k c := by
  intro height
  induction height with
  | zero =>
    intro m hm hh owner _ _ _ _
    change shift (ownerHeight m.1) = shift 0 + 0
    rw [owner m hm, hh, add_zero]
  | succ height ih =>
    intro m hm hh owner scale childShift k c
    rcases k with ⟨i,part⟩ | ⟨j,k⟩
    · cases part <;> change shift (ownerHeight m.1) = shift (height + 1) + 0 <;>
        rw [owner m hm, hh, add_zero]
    let child := (children ms m.1 height).get j
    let label := (child.2.parent.map Prod.snd).getD fallback
    have hChild := mem_children_iff.mp (List.get_mem (children ms m.1 height) j)
    have hScale := scale m hm (by omega)
    rw [hh] at hScale
    have hShift := childShift m hm (by omega)
    rw [hh, Nat.add_sub_cancel] at hShift
    have hchild := ih child hChild.1 hChild.2.1 owner scale childShift k c
    dsimp only at hchild
    let route := classRoute fallback ms time slope probes load height child k
    change outputOffset ownerHeight shift ε (route.path ++ [(m.1,label,height+1)])
      (shift (ownerHeight route.client)) =
      shift (height + 1) + (load m).data.ε *
        ((load m).data.childShift + ((Native) height child).offset k c)
    rw [offset_append, show outputOffset ownerHeight shift ε route.path
        (shift (ownerHeight route.client)) = _ from hchild]
    change shift (ownerHeight m.1) + ε (height + 1) *
      (shift height + ((Native) height child).offset k c) = _
    rw [owner m hm, hh, hScale, hShift]

/-- The route of a native class agrees with the resource attachment
chain of its actual origin, followed by the ascent of the current
module. This records the class's color-independent root. -/
theorem class_route_chain :
    ∀ height (m : ModulePlacement Client L C Alpha), m ∈ ms → m.2.height = height →
      ∀ (k : ((Native) height m).Class) {root tail}, AttachmentChain ms m root tail →
        let route := classRoute fallback ms time slope probes load height m k
        ∃ owner ∈ ms, owner.1 = route.client ∧ route.direct.valid owner.2.height ∧
          AttachmentChain ms owner root (route.path ++ tail) := by
  intro height
  induction height with
  | zero =>
    intro m hm hh k root tail chain
    exact ⟨m, hm, rfl, hh, chain⟩
  | succ height ih =>
    intro m hm hh k root tail chain
    rcases k with ⟨i,part⟩ | ⟨j,k⟩
    · cases part
      · exact ⟨m, hm, rfl, Nat.pos_of_ne_zero (by omega), chain⟩
      · exact ⟨m, hm, rfl, Nat.pos_of_ne_zero (by omega), chain⟩
    let child := (children ms m.1 height).get j
    let label := (child.2.parent.map Prod.snd).getD fallback
    obtain ⟨hchild, hcHeight, i, hAttach⟩ :=
      mem_children_iff.mp (List.get_mem (children ms m.1 height) j)
    have hi : label = i := by
      change (child.2.parent.map Prod.snd).getD fallback = i
      rw [show child.2.parent = some (m.1,i) from hAttach]
      rfl
    have attach : child.2.parent = some (m.1,label) := hi.symm ▸ hAttach
    have hstep : child.2.height + 1 = m.2.height := by rw [show child.2.height = height from hcHeight, hh]
    have extended : AttachmentChain ms child root ((m.1,label,m.2.height) :: tail) :=
      .step hm attach hstep chain
    rw [hh] at extended
    obtain ⟨owner,howner,hclient,hvalid,hpath⟩ := ih child hchild hcHeight k extended
    refine ⟨owner,howner,hclient,hvalid,?_⟩
    change AttachmentChain ms owner root
      (((classRoute fallback ms time slope probes load height child k).path ++
        [(m.1,label,height + 1)]) ++ tail)
    rw [List.append_assoc]
    exact hpath

end HirschJournal.Scheduler.Layout
