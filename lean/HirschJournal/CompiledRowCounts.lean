import HirschJournal.OrdinaryRowCounts
import HirschJournal.SignalRowCounts
import HirschJournal.SliceCompiler

/-!
# Aggregating exact scheduler row labels by height (§6)

At each block the installed family is the sum of the actual ordinary
local arms and the coefficient vertices used for signal arms. The native
slice compiler retains each previously installed row once.
-/

noncomputable section

open scoped BigOperators

namespace HirschJournal.Scheduler

/-- One ordinary or signal row from a positive-height module block. -/
abbrev BlockRow {Probe L : Type} [Fintype L] (C K T : Type) (samples : Probe → Finset (L → ℝ)) :=
  OrdinaryArm Probe L C K T ⊕ Signal.SignalArm samples

/-- The exact local row type for one block obeys the two bounds in Table 1
with their common probe count. -/
theorem block_row_count {Probe L C K T : Type} [Fintype Probe] [Fintype L] [Fintype C] [Fintype K]
    [Fintype T] (samples : Probe → Finset (L → ℝ)) {runBound modules ordinary : ℕ}
    (hm : 1 ≤ modules) (childClasses : Fintype.card K ≤ 2 * Fintype.card L * modules)
    (sizes : ∀ p, (samples p).card ≤ (runBound+4)^Fintype.card L)
    (price : 13*Fintype.card L+Fintype.card T ≤ ordinary) :
    Fintype.card (BlockRow C K T samples) ≤ Fintype.card Probe *
      ((((runBound+4)^Fintype.card L+2*Fintype.card L)^Fintype.card L) +
        ordinary*(Fintype.card C*modules+2)^2) := by
  rw [Fintype.card_sum]
  have hsig := Signal.signal_arm_count samples sizes
  have hother := (ordinary_arm_count (Probe := Probe) (C := C) (T := T) hm childClasses).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ price))
  exact (Nat.add_le_add hother hsig).trans_eq (by ring)

/-- The leaf slice has two affine arms and its zero-output floor for
each color. These labels count before identifying coincident arms. -/
theorem leaf_row_count (Color : Type) [Fintype Color] :
    Fintype.card (Color × Option Bool) = 3 * Fintype.card Color := by
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]
  ring

/-- At one module, add the arm counts over its actual block/probe
partition. The number of probes is the cardinal of the dependent sum. -/
theorem module_row_count {Block : Type} [Fintype Block] (Probe Row : Block → Type)
    [∀ b, Fintype (Probe b)] [∀ b, Fintype (Row b)] {localRows P B : ℕ}
    (probes : Fintype.card ((b : Block) × Probe b) ≤ P*B)
    (byProbe : ∀ b, Fintype.card (Row b) ≤ Fintype.card (Probe b)*localRows) :
    Fintype.card ((b : Block) × Row b) ≤ P*B*localRows := by
  rw [Fintype.card_sigma] at probes ⊢
  calc
    _ ≤ ∑ b : Block, Fintype.card (Probe b)*localRows := Finset.sum_le_sum (fun b _ => byProbe b)
    _ = (∑ b : Block, Fintype.card (Probe b))*localRows := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ probes

/-- Add the rows over the actual finite module positions. The use of
a dependent sum preserves labels of different modules. -/
theorem mounted_row_count {Module : Type} [Fintype Module] (Row : Module → Type)
    [∀ m, Fintype (Row m)] {P B count localRows : ℕ}
    (size : Fintype.card Module ≤ count)
    (perModule : ∀ m, Fintype.card (Row m) ≤ P*B*localRows) :
    Fintype.card ((m : Module) × Row m) ≤ P*(B*count*localRows) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Module, P*B*localRows := Finset.sum_le_sum fun m _ => perModule m
    _ = Fintype.card Module*(P*B*localRows) := by simp
    _ ≤ count*(P*B*localRows) := Nat.mul_le_mul_right _ size
    _ = _ := by ac_rfl

end HirschJournal.Scheduler
