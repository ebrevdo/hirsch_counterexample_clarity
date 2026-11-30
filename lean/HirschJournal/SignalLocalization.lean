import HirschJournal.ModuleSignal
import HirschJournal.ModuleLocalization

/-! The physical lower estimate used to localize the signal rows in §4.2. -/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler

variable {L : Type} [Fintype L]

/-- Every nonnegative linear price attains at least the state minimum
throughout the convex upper hull. -/
theorem upperHull_lower {states : Set (L → ℝ)} {cost q : L → ℝ}
    (nonnegative : ∀ i, 0 ≤ cost i) {minimum : ℝ}
    (stateLower : ∀ s ∈ states, minimum ≤ Signal.price cost s)
    (hq : q ∈ Signal.upperHull states) : minimum ≤ Signal.price cost q := by
  obtain ⟨s, hs, r, hr, rfl⟩ := Set.mem_add.mp hq
  have hull : convexHull ℝ states ⊆ (Signal.price cost) ⁻¹' Ici minimum :=
    convexHull_min stateLower ((convex_Ici minimum).linear_preimage (Signal.price cost))
  have hn : 0 ≤ Signal.price cost r := by
    rw [Signal.price_apply]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (nonnegative i) (hr i)
  have hmin : minimum ≤ Signal.price cost s := hull hs
  rw [map_add]
  linarith

/-- For any nonnegative signal normal, the centered normalized signal
enforces the physical lower bound A times the minimum at the current
probe. This is the estimate needed for rows authored at other probes. -/
theorem physical_signal_lower {states : Set (L → ℝ)} {cost W : L → ℝ} {A g minValue : ℝ}
    (hA : 0 < A) (hg : 0 ≤ g) (hW : ∀ i, 0 ≤ W i)
    (nonnegative : ∀ i, 0 ≤ cost i) (hmin : 0 ≤ minValue)
    (stateLower : ∀ s ∈ states, minValue ≤ Signal.price cost s)
    (signal : ModuleData.normalizedSignal A (fun i => W i - g) ∈ Signal.upperHull states) :
    A * minValue ≤ Signal.price cost W := by
  let z (i : L) := W i - g
  let mass := Signal.mass A z
  have hm : A ≤ mass := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => le_max_right _ _)
  have hpos : 0 < mass := hA.trans_le hm
  have hsignal := upperHull_lower nonnegative stateLower signal
  have hnorm : Signal.price cost (ModuleData.normalizedSignal A z) =
      Signal.price cost (Signal.positivePart z) / mass := by
    rw [Signal.price_apply, Signal.price_apply]
    simp only [ModuleData.normalizedSignal, mass, div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]
  change minValue ≤ Signal.price cost (ModuleData.normalizedSignal A z) at hsignal
  rw [hnorm] at hsignal
  have hlo := (le_div_iff₀ hpos).mp hsignal
  have hdom : Signal.price cost (Signal.positivePart z) ≤ Signal.price cost W := by
    rw [Signal.price_apply, Signal.price_apply]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (max_le (sub_le_self (W i) hg) (hW i)) (nonnegative i)
  exact (mul_comm A minValue ▸ mul_le_mul_of_nonneg_left hm hmin).trans (hlo.trans hdom)

end HirschJournal.Scheduler
