import HirschJournal.ModuleHierarchy
import HirschJournal.LayoutCounts

/-!
# Coefficient supports of the installed class hierarchy (§6)

An installed class has one direct origin. Both colors of one class follow
the same price chain. The coefficient bounds below refer to the actual
global normals of that chain.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

open SupportCount

variable {Client Label Color Alpha : Type}

/-- Identify the local class used by the finite occurrence index. -/
def directClassOf : {height : ℕ} → LocalClasses Label height → DirectClass Label
  | 0, _ => .leaf
  | height + 1, localClass =>
    let pair : Bool × Label := cast (by simp [LocalClasses]) localClass
    if pair.1 then .g pair.2 else .f pair.2

theorem directClassOf_valid {height : ℕ} (localClass : LocalClasses Label height) :
    (directClassOf localClass).valid height := by
  cases height with
  | zero => rfl
  | succ n =>
    simp only [directClassOf]
    split <;> simp [DirectClass.valid]

/-- A class may be read at any attachment along its material parent chain,
including at its origin before any propagation. -/
inductive AttachmentPrefix (ms : List (ModulePlacement Client Label Color Alpha)) :
    ModulePlacement Client Label Color Alpha →
    ModulePlacement Client Label Color Alpha → List (Client × Label × ℕ) → Prop
  | here {start} : AttachmentPrefix ms start start []
  | head {start parent finish rest i} (parentMember : parent ∈ ms)
      (attached : start.2.parent = some (parent.1, i))
      (stepHeight : start.2.height + 1 = parent.2.height)
      (tail : AttachmentPrefix ms parent finish rest) :
      AttachmentPrefix ms start finish ((parent.1, i, parent.2.height) :: rest)

theorem AttachmentChain.toPrefix {ms : List (ModulePlacement Client Label Color Alpha)}
    {start root : ModulePlacement Client Label Color Alpha} {path : List (Client × Label × ℕ)}
    (chain : AttachmentChain ms start root path) : AttachmentPrefix ms start root path := by
  induction chain with
  | root => exact .here
  | step parent attached height _ ih => exact .head parent attached height ih

/-- For a class at an attachment, retain its origin identifier rather than a
path witness. This type is finite even when paths are represented by lists. -/
abbrev AttachedClass (ms : List (ModulePlacement Client Label Color Alpha))
    (root : ModulePlacement Client Label Color Alpha) [Fintype Label] :=
  {cls : ProducedClass ms // ∃ path, AttachmentPrefix ms ms[cls.1] root path}

instance (ms : List (ModulePlacement Client Label Color Alpha))
    (root : ModulePlacement Client Label Color Alpha) [Fintype Label] : Fintype (AttachedClass ms root) :=
  Fintype.ofFinite _

/-- Root and child attachment classes inherit the bound from the finite
list of direct origins. -/
theorem attached_class_count [Fintype Label] [Nonempty Label]
    (ms : List (ModulePlacement Client Label Color Alpha)) (root : ModulePlacement Client Label Color Alpha) :
    Fintype.card (AttachedClass ms root) ≤ 2 * Fintype.card Label * ms.length := by
  exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans (produced_class_count ms)

/-- The number of price edges is the difference in module heights. -/
theorem AttachmentPrefix.length_add {ms : List (ModulePlacement Client Label Color Alpha)}
    {start root : ModulePlacement Client Label Color Alpha} {path : List (Client × Label × ℕ)}
    (chain : AttachmentPrefix ms start root path) : path.length + start.2.height = root.2.height := by
  induction chain with
  | here => simp
  | head _ _ height _ ih =>
    simp only [List.length_cons]
    omega

variable [DecidableEq (Coordinate Client Label Color)]

def chargedOrigin (client : Client) :
    DirectClass Label → OutputOrigin (Coordinate Client Label Color) Color
  | .leaf => .leaf (fun c => (client, .leaf c))
  | .f i => .f (client, .common i false) (fun c => (client, .color i false c))
  | .g i => .g (client, .common i false) (client, .common i true) (fun c => (client, .color i true c))

omit [DecidableEq (Coordinate Client Label Color)] in
theorem chargedOrigin_form (client : Client) (cls : DirectClass Label) (color : Color) :
    (chargedOrigin client cls).form color = directNormal client color cls := by
  cases cls <;> rfl

def chargedPrice (ε : ℕ → ℝ) (step : Client × Label × ℕ) :
    Advance (Coordinate Client Label Color) Color :=
  .price (step.1, .common step.2.1 false) (step.1, .common step.2.1 true) (ε step.2.2)

omit [DecidableEq (Coordinate Client Label Color)] in
theorem chargedPrice_propagate (ε : ℕ → ℝ) (path : List (Client × Label × ℕ))
    (base : Form (Coordinate Client Label Color)) :
    propagate (chargedPrice ε) path base = propagatedNormal ε path base := by
  induction path generalizing base with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨parent, label, height⟩ := head
    exact ih _

variable [Fintype Client] [Fintype Label] [Fintype Color]

/-- Both colors' actual normals share the same price charge at each
attachment. The final constant pays for the actual direct class. -/
theorem attached_pair_support {ms : List (ModulePlacement Client Label Color Alpha)}
    {start root : ModulePlacement Client Label Color Alpha} {path : List (Client × Label × ℕ)}
    (chain : AttachmentPrefix ms start root path) (ε : ℕ → ℝ) (cls : DirectClass Label) (c d : Color) :
    ∃ footprint : Finset (Coordinate Client Label Color),
      support (propagatedNormal ε path (directNormal start.1 c cls) +
        propagatedNormal ε path (directNormal start.1 d cls)) ⊆ footprint ∧
      footprint.card ≤ 2 * (root.2.height - start.2.height) + 4 := by
  let : DecidableEq (Client × Label × ℕ) := Classical.decEq _
  have length_eq : path.length = root.2.height - start.2.height := by
    have h := chain.length_add
    omega
  simpa only [chargedOrigin_form, chargedPrice_propagate, length_eq] using
    paired_output_ancestry (chargedPrice (Color := Color) ε) path (chargedOrigin start.1 cls) c d

end HirschJournal.Scheduler.Layout
