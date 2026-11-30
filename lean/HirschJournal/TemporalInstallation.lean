import HirschJournal.SliceCompiler
import HirschJournal.SignalLocalization
import HirschJournal.ModuleScale

/-!
# The joint ordinary rows through all scheduler heights

A previously compiled height keeps its actual affine rows. At the next
height add the new rows and the new coordinate translation, and compose
the exact supported-slice assertions. The recursive height builder uses
the already chosen lower-height shifts as prescribed in §4.4.
-/

noncomputable section

open Set AffineMap
open scoped BigOperators

namespace HirschJournal.Scheduler.Localization

variable {I Probe : Type} [Fintype I] [Finite Probe]

/-- The installed affine rows and their exact local-model predicate. The
coordinate offset maps the wholly native point to the physical point. -/
structure Installed (I Probe : Type) [Fintype I] (time : Probe → ℝ) where
  Row : Type
  [finite : Fintype Row]
  rows : Row → BlockingRow I
  offset : Probe → I → ℝ
  nativeOn : Probe → Set I → (I → ℝ) → Prop
  exactOn : ∀ p U y,
    nativeOn p U y ↔ ∀ r, (rows r).SupportedOn U →
      0 ≤ (rows r).slack (time p, y + offset p)

attribute [instance] Installed.finite

namespace Installed

variable {time : Probe → ℝ}

def empty (time : Probe → ℝ) : Installed I Probe time where
  Row := Empty
  rows := Empty.elim
  offset _ := 0
  nativeOn _ _ _ := True
  exactOn _ _ _ := ⟨fun _ r => r.elim, fun _ => trivial⟩

variable (previous : Installed I Probe time)

/-- A height recipe: the concrete old rows must be the already installed
ones, with their bounds carried forward unchanged. -/
structure Recipe where
  blocksCount : ℕ
  blocks : Blocks blocksCount
  Row : Type
  [finite : Fintype Row]
  data : HeightRows blocks I previous.Row Row Probe
  sameTime : data.time = time
  sameOld : ∀ r, data.inherited r = previous.rows r
  κ : ℝ
  κ_nonneg : 0 ≤ κ
  lower : Row → Probe → ℝ
  inside : ∀ r p, data.block (data.authoredAt r) = data.block p →
    ∀ y, data.native p y → data.localSupport r (time p) ≤ evaluate (data.weights r) y
  outside : ∀ r p, data.block (data.authoredAt r) ≠ data.block p →
    ∀ y, data.native p y → lower r p ≤ evaluate (data.weights r) y

attribute [instance] Recipe.finite

/-- The positive hinge multiplier chosen by the finite foreign estimates. -/
def Recipe.multiplier (recipe : previous.Recipe) : ℝ :=
  Classical.choose (recipe.data.exact_slices recipe.κ recipe.κ_nonneg recipe.lower
    (fun r p he y hy => by rw [recipe.sameTime]; exact recipe.inside r p he y hy) recipe.outside)

theorem Recipe.multiplier_pos (recipe : previous.Recipe) : 0 < recipe.multiplier :=
  (Classical.choose_spec (recipe.data.exact_slices recipe.κ recipe.κ_nonneg recipe.lower
    (fun r p he y hy => by rw [recipe.sameTime]; exact recipe.inside r p he y hy) recipe.outside)).1

/-- Install one actual height. Descendant rows remain accessible under
their old labels. The exact-slice predicate is the old exact slice
and the newly authored rows on top of the earlier translations. -/
def compile (recipe : previous.Recipe) : Installed I Probe time := by
  let d := recipe.data
  let M := recipe.multiplier
  let offset (p : Probe) (i : I) :=
    previous.offset p i + shift recipe.blocks.knots M recipe.κ (time p) * d.direction i
  let nativeOn (p : Probe) (U : Set I) (y : I → ℝ) :=
    previous.nativeOn p U y ∧
    ∀ r, d.authoredAt r = p → supports (d.weights r) U →
      d.localSupport r (time p) ≤ evaluate (d.weights r) (y + previous.offset p)
  refine {
    Row := previous.Row ⊕ recipe.Row
    rows := d.allRows M recipe.κ
    offset := offset
    nativeOn := nativeOn
    exactOn := ?_ }
  intro p U y
  have hM := Classical.choose_spec (d.exact_slices recipe.κ recipe.κ_nonneg recipe.lower
    (fun r p he y hy => by rw [recipe.sameTime]; exact recipe.inside r p he y hy)
    recipe.outside)
  have hLocal := (hM.2 M le_rfl p U (y + previous.offset p)).1
  change d.nativeOn p U (y + previous.offset p) ↔
    ∀ r, (d.allRows M recipe.κ r).SupportedOn U →
      0 ≤ (d.allRows M recipe.κ r).slack
        (d.time p,d.translated M recipe.κ p (y + previous.offset p)) at hLocal
  have hShift : d.translated M recipe.κ p (y + previous.offset p) = y + offset p := by
    funext i
    change y i + previous.offset p i + shift recipe.blocks.knots M recipe.κ (d.time p) * d.direction i =
      y i + (previous.offset p i + shift recipe.blocks.knots M recipe.κ (time p) * d.direction i)
    rw [show d.time p = time p from congrFun recipe.sameTime p, add_assoc]
  rw [hShift, show d.time p = time p from congrFun recipe.sameTime p] at hLocal
  rw [← hLocal]
  change nativeOn p U y ↔ d.nativeOn p U (y + previous.offset p)
  unfold nativeOn HeightRows.nativeOn
  rw [previous.exactOn]
  have he (r : previous.Row) :
      (previous.rows r).SupportedOn U →
      (0 ≤ (previous.rows r).slack (time p, y + previous.offset p) ↔
        d.oldBound r (d.time p) ≤ evaluate (d.oldWeights r) (y + previous.offset p)) := by
    intro _
    rw [← recipe.sameOld, BlockingRow.slack_eq_sum, sub_nonneg,
      show d.time p = time p from congrFun recipe.sameTime p]
    rfl
  constructor
  · rintro ⟨hOld,hNew⟩
    refine ⟨fun r hr => ?_, fun r hp hr => ?_⟩
    · have hs : (previous.rows r).SupportedOn U := (recipe.sameOld r) ▸ hr
      exact (he r hs).mp (hOld r hs)
    · rw [show d.time p = time p from congrFun recipe.sameTime p]
      exact hNew r hp hr
  · rintro ⟨hOld,hNew⟩
    refine ⟨fun r hr => ?_, fun r hp hr => ?_⟩
    · have hs : supports (d.oldWeights r) U := by
        change (d.inherited r).SupportedOn U
        rw [recipe.sameOld]
        exact hr
      exact (he r hr).mpr (hOld r hs)
    · rw [← show d.time p = time p from congrFun recipe.sameTime p]
      exact hNew r hp hr

/-- The actual shift chosen by this height's finite localization. -/
def installedHeightShift (recipe : previous.Recipe) (p : Probe) : ℝ :=
  shift recipe.blocks.knots recipe.multiplier recipe.κ (time p)

theorem compile_offset (recipe : previous.Recipe) (p : Probe) (i : I) :
    (previous.compile recipe).offset p i =
      previous.offset p i + previous.installedHeightShift recipe p * recipe.data.direction i := rfl

/-- The actual finite hierarchy installation, with no copies of already
installed descendants. The recipe at height t may depend on the entire
result, including all chosen shifts, below height t. -/
def compileHeights (time : Probe → ℝ)
    (recipe : ℕ → (prior : Installed I Probe time) → prior.Recipe) :
    ℕ → Installed I Probe time
  | 0 => empty time
  | h + 1 =>
    let prior := compileHeights time recipe h
    prior.compile (recipe h prior)

/-- Individual coordinate floors give the lower estimates for all
nonnegative row normals during each finite height installation. -/
theorem lower_from_individual_floors {weights point floor : I → ℝ}
    (nonnegative : ∀ i, 0 ≤ weights i) (floors : ∀ i, floor i ≤ point i) :
    evaluate weights floor ≤ evaluate weights point :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (floors i) (nonnegative i)

end Installed

end HirschJournal.Scheduler.Localization
