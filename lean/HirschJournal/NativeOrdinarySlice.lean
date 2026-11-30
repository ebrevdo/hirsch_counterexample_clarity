import HirschJournal.InitialAttachment
import HirschJournal.OwnedRows

/-!
# The flattened native ordinary slice

The recursive native root product and the list of authored ordinary
rows describe the same native slice, with root output floors supplied
separately as the raised red rows.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha T S : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype S]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C Alpha → LevelSlice L C T S)
variable (U : Set (Declared (entries ms))) (point : Declared (entries ms) → ℝ)

local notation "Native" => nativeSlice fallback ms time slope probes load
local notation "Names" => declaredNames fallback ms time slope probes load
local notation "Product" => nativeProduct fallback ms time slope probes load
local notation "RootNames" => productNames fallback ms time slope probes load

def OrdinaryFeasible : Prop :=
  ∀ h m (hm : m ∈ ms) (hh : m.2.height = h) (r : ((Native) h m).Row),
    introduced fallback ms time slope probes load h m r →
      Supported ((Names) hm hh ⁻¹' U) (((Native) h m).normal r) →
        ((Native) h m).bound r ≤ ((Native) h m).normal r (point ∘ (Names) hm hh)

def RootRaisesFeasible (raise : (Product).Class → C → ℝ) : Prop :=
  ∀ (a : Roots ms) (k : (rootChild fallback ms time slope probes load a).Class) c,
    let s := ((Native) a.val.2.height a.val)
    Supported ((Names) a.property.1 rfl ⁻¹' U) (s.output k c) →
      raise ⟨a,k⟩ c ≤ s.output k c (point ∘ (Names) a.property.1 rfl) + s.offset k c

omit [Fintype Client] in
theorem feasible_child_of_parent {height : ℕ}
    {m : ModulePlacement Client L C Alpha} (hm : m ∈ ms) (hh : m.2.height = height+1)
    (parentFeasible : ((Native) (height+1) m).FeasibleOn ((Names) hm hh ⁻¹' U)
      (point ∘ (Names) hm hh)) (j : kids ms m height) :
    let child := childAt ms m height j
    let e := (Names) (child_at_mem ms m height j) (child_at_height ms m height j)
    ((Native) height child).FeasibleOn (e ⁻¹' U) (point ∘ e) := by
  dsimp only
  intro r hr
  apply parentFeasible (.child ⟨j,r⟩)
  intro v hv
  let child := childSlice fallback ms time slope probes load m height
  change (child j).normal r (Blocks.projection j (childProjection v)) = 0
  apply hr
  intro i hi
  exact hv (childCoord ⟨j,i⟩) hi

omit [Fintype Client] in
private theorem no_extra_native_rows
    (owned : OrdinaryFeasible fallback ms time slope probes load U point)
    (rootNonnegative : ∀ h m (hm : m ∈ ms) (hh : m.2.height = h),
      m.2.parent = none → ∀ k c,
      Supported ((Names) hm hh ⁻¹' U) (((Native) h m).output k c) →
        0 ≤ ((Native) h m).output k c (point ∘ (Names) hm hh) + ((Native) h m).offset k c) :
    ∀ h m (hm : m ∈ ms) (hh : m.2.height = h),
      ((Native) h m).FeasibleOn ((Names) hm hh ⁻¹' U) (point ∘ (Names) hm hh) := by
  classical
  intro height
  induction height with
  | zero =>
    intro m hm hh r hr
    obtain ⟨c, arm⟩ := r
    cases arm with
    | some b =>
      exact owned 0 m hm hh (c, some b) trivial hr
    | none =>
      by_cases h : m.2.parent = none
      · have hp := rootNonnegative 0 m hm hh h () c hr
        change 0 ≤ (point ∘ (Names) hm hh) c + 0 at hp
        change 0 ≤ (point ∘ (Names) hm hh) c
        simpa only [add_zero] using hp
      · exact owned 0 m hm hh (c, none) h hr
  | succ h ih =>
    intro m hm hh row kept
    by_cases own : introduced fallback ms time slope probes load (h+1) m row
    · exact owned (h+1) m hm hh row own kept
    let child := childSlice fallback ms time slope probes load m h
    let attach := childLabel fallback ms m h
    let data := nodeData fallback ms time slope probes load m h (fun _ _ => 0)
    change Row L C (ParentSlice.ChildClasses child) T S (ParentSlice.ChildRows child) at row
    cases row <;> try exact False.elim (own trivial)
    case child childRow =>
      obtain ⟨j,r⟩ := childRow
      let owner := childAt ms m h j
      let hmChild := child_at_mem ms m h j
      let hcHeight := child_at_height ms m h j
      have hChildKeep : Supported ((Names) hmChild hcHeight ⁻¹' U) (((Native) h owner).normal r) := by
        intro d hd
        classical
        let move : Space L C (ParentSlice.ChildCoords child) := childMotion (Blocks.extension j d)
        have hout : ∀ i ∈ (Names) hm hh ⁻¹' U, move i = 0 := by
          rintro (i | i) hi
          · rfl
          rcases i with i | i
          · rfl
          rcases i with i | i
          · rfl
          rcases i with i | i
          · rfl
          let keep : Set (Σ a, (child a).Coord) :=
            {i | (Names) hm hh (childCoord i) ∈ U}
          change i ∈ keep at hi
          change Blocks.extension j d i = 0
          exact Blocks.extension_zero_outside (U := keepᶜ) (d := d)
            (fun i hi => hd _ (Set.notMem_compl_iff.mp hi)) i (Set.notMem_compl_iff.mpr hi)
        have he := kept move hout
        change ((Native) h owner).normal r
          (Blocks.projection (X := fun a => (child a).Coord) j (Blocks.extension j d)) = 0 at he
        rwa [Blocks.projection_extension_self] at he
      exact ih owner hmChild hcHeight r hChildKeep
    case fFloor i c =>
      change ¬ (m.2.parent ≠ none) at own
      have he := rootNonnegative (h+1) m hm hh (not_not.mp own) (.inl (i,false)) c kept
      change 0 ≤ F i c (point ∘ (Names) hm hh) + 0 at he
      change 0 ≤ F i c (point ∘ (Names) hm hh)
      simpa only [add_zero] using he
    case gFloor i c =>
      change ¬ (m.2.parent ≠ none) at own
      have he := rootNonnegative (h+1) m hm hh (not_not.mp own) (.inl (i,true)) c kept
      change 0 ≤ G i c (point ∘ (Names) hm hh) + 0 at he
      change 0 ≤ G i c (point ∘ (Names) hm hh)
      simpa only [add_zero] using he
    case yFloor k c =>
      change ¬ (m.2.parent ≠ none) at own
      have he := rootNonnegative (h+1) m hm hh (not_not.mp own) (.inr k) c kept
      change 0 ≤ data.propagated k c (point ∘ (Names) hm hh) + data.yOffset k c at he
      exact sub_le_iff_le_add.mpr he

omit [Fintype Client] in
private theorem feasibleFromRoot {h : ℕ} {m root : ModulePlacement Client L C Alpha}
    {path : List (Client × L × ℕ)} (chain : AttachmentChain ms m root path)
    (rootMember : root ∈ ms) (member : m ∈ ms) (height : m.2.height = h)
    (rootFeasible : ∀ a : Roots ms,
      (rootChild fallback ms time slope probes load a).FeasibleOn ((Names) a.property.1 rfl ⁻¹' U)
        (point ∘ (Names) a.property.1 rfl)) :
    ((Native) h m).FeasibleOn ((Names) member height ⁻¹' U) (point ∘ (Names) member height) := by
  subst h
  induction chain with
  | root hroot => exact rootFeasible ⟨_,rootMember,hroot⟩
  | @step m parent root path label hparent hattach hheight tail ih =>
    have hp := ih rootMember hparent
    have castParent : ∀ target (hh : parent.2.height = target),
        (Native target parent).FeasibleOn ((Names) hparent hh ⁻¹' U) (point ∘ (Names) hparent hh) := by
      intro target hh
      subst target
      exact hp
    have hc : m ∈ children ms parent.1 m.2.height := mem_children_iff.mpr ⟨member,rfl,label,hattach⟩
    obtain ⟨j,hj⟩ := List.get_of_mem hc
    have fromParent := feasible_child_of_parent fallback ms time slope probes load U point
      hparent hheight.symm (castParent _ hheight.symm) j
    have castChild : ∀ n (eq : (children ms parent.1 m.2.height).get j = n)
        (hn : n ∈ ms) (hh : n.2.height = m.2.height),
        (Native m.2.height n).FeasibleOn ((Names) hn hh ⁻¹' U) (point ∘ (Names) hn hh) := by
      intro n eq hn hh
      cases eq
      exact fromParent
    exact castChild m hj member rfl

omit [Fintype Client] in
/-- The ordinary hierarchy has no unaccounted rows at any restriction.
Together with nonnegative root raises it is exactly the raised root product. -/
theorem root_product_iff_flat
    (chains : ∀ m ∈ ms, ∃ root ∈ ms, ∃ path, AttachmentChain ms m root path)
    (raise : (Product).Class → C → ℝ) (hraise : ∀ k c, 0 ≤ raise k c) :
    (Product).RaisedFeasible ((RootNames) ⁻¹' U) (point ∘ (RootNames)) raise ↔
      OrdinaryFeasible fallback ms time slope probes load U point ∧
        RootRaisesFeasible fallback ms time slope probes load U point raise := by
  constructor
  · intro h
    let family := rootChild fallback ms time slope probes load
    have rootFeasible (a : Roots ms) :
        (family a).FeasibleOn ((Names) a.property.1 rfl ⁻¹' U) (point ∘ (Names) a.property.1 rfl) := by
      intro r hr
      have hs := (Blocks.supported_composed_projection
        (X := fun a => (family a).Coord) (a := a) (U := (RootNames) ⁻¹' U) ((family a).normal r)).mpr hr
      exact h.1 ⟨a,r⟩ hs
    refine ⟨?_,?_⟩
    · intro height m hm hh r _ hr
      obtain ⟨root,hroot,path,chain⟩ := chains m hm
      exact feasibleFromRoot fallback ms time slope probes load U point chain hroot hm hh rootFeasible r hr
    · intro a k c
      dsimp only
      intro hs
      have hkeep := (Blocks.supported_composed_projection
        (X := fun a => (family a).Coord) (a := a) (U := (RootNames) ⁻¹' U) ((family a).output k c)).mpr hs
      exact h.2 ⟨a,k⟩ c hkeep
  · rintro ⟨ordinary,red⟩
    let family := rootChild fallback ms time slope probes load
    have rootZero h m (hm : m ∈ ms) (hh : m.2.height = h) (root : m.2.parent = none)
        (k : ((Native) h m).Class) (c : C)
        (hr : Supported ((Names) hm hh ⁻¹' U) (((Native) h m).output k c)) :
        0 ≤ ((Native) h m).output k c (point ∘ (Names) hm hh) + ((Native) h m).offset k c := by
      subst h
      let a : Roots ms := ⟨m,hm,root⟩
      exact (hraise ⟨a,k⟩ c).trans (red a k c hr)
    have localFeasible := no_extra_native_rows fallback ms time slope probes load U point ordinary rootZero
    refine ⟨?_,?_⟩
    · rintro ⟨a,r⟩ hr
      have hRet := (Blocks.supported_composed_projection
        (X := fun a => (family a).Coord) (a := a) (U := (RootNames) ⁻¹' U) ((family a).normal r)).mp hr
      exact localFeasible _ _ a.property.1 rfl r hRet
    · rintro ⟨a,k⟩ c hr
      have hRet := (Blocks.supported_composed_projection
        (X := fun a => (family a).Coord) (a := a) (U := (RootNames) ⁻¹' U) ((family a).output k c)).mp hr
      exact red a k c hRet

end HirschJournal.Scheduler.Layout
