import HirschJournal.ModuleDescent

/-!
# Price tests and the local positive descent

This file connects the selected-bundle price witness to the two
vertex contradictions and derives strictness of every test that
reads a sufficiently large parent price.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler.ModuleData

variable {L C D K T S B : Type} [Fintype L] (data : ModuleData L C D K T S B)

/-- A price test uses the physical p and the affine shift of its site. -/
def testPrice (point : Space L C D) (t : T) (i : L) : ℝ :=
  -P i point / data.ε - data.testShift t - data.δ

theorem price_slack {point : Space L C D} (t : T) (hε : data.ε ≠ 0) :
    data.normal (.price t) point - data.bound (.price t) =
      - data.ε * (∑ i, data.testWeight t i * data.testPrice point t i) := by
  simp only [normal, bound, testPrice, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  ring

/-- A test is strict once one positively weighted price is sufficiently
negative and all prices have a common nonnegative upper bound. -/
theorem price_test_strict_of_one_very_low {point : Space L C D} (hε : 0 < data.ε)
    (t : T) (i : L) {upper : ℝ} (hupper : 0 ≤ upper)
    (weight_nonneg : ∀ j, 0 ≤ data.testWeight t j)
    (weight_sum : ∑ j, data.testWeight t j = 1)
    (weight_pos : 0 < data.testWeight t i)
    (bounded : ∀ j, data.testPrice point t j ≤ upper)
    (low : data.testPrice point t i < -upper / data.testWeight t i) :
    data.bound (.price t) < data.normal (.price t) point := by
  classical
  have hilow := (lt_div_iff₀ weight_pos).mp low
  have hsumErase : (∑ j ∈ Finset.univ.erase i, data.testWeight t j) ≤ 1 := by
    have he := Finset.sum_erase_add Finset.univ (data.testWeight t) (Finset.mem_univ i)
    rw [weight_sum] at he
    linarith
  have hothers : (∑ j ∈ Finset.univ.erase i, data.testWeight t j * data.testPrice point t j) ≤ upper := by
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, data.testWeight t j * upper :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bounded j) (weight_nonneg j)
      _ = (∑ j ∈ Finset.univ.erase i, data.testWeight t j) * upper :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ upper := by simpa using mul_le_mul_of_nonneg_right hsumErase hupper
  have htotal : (∑ j, data.testWeight t j * data.testPrice point t j) < 0 := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
    linarith
  rw [← sub_pos, data.price_slack t hε.ne']
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hε) htotal

/-- §4.3, large labels. Once ε is small for the fixed finite test, a row
giving positive weight to a price coordinate above one half is strict. -/
theorem price_test_strict_of_large {point : Space L C D} (hε : 0 < data.ε)
    (t : T) (i : L) {upper : ℝ} (hupper : 0 ≤ upper)
    (weight_nonneg : ∀ j, 0 ≤ data.testWeight t j)
    (weight_sum : ∑ j, data.testWeight t j = 1)
    (weight_pos : 0 < data.testWeight t i)
    (bounded : ∀ j, data.testPrice point t j ≤ upper)
    (hsmall : -(1/2 : ℝ) / data.ε - data.testShift t - data.δ ≤
      -upper / data.testWeight t i)
    (large : (1/2 : ℝ) < P i point) :
    data.bound (.price t) < data.normal (.price t) point := by
  apply data.price_test_strict_of_one_very_low hε t i hupper weight_nonneg weight_sum weight_pos bounded
  have hcomp := div_lt_div_of_pos_right (neg_lt_neg large) hε
  apply lt_of_lt_of_le _ hsmall
  unfold testPrice
  linarith

/-- §4.3, the selected price passes a strictly positive, allowed raise.
The test hypotheses are precisely the conclusion of the selected own
bundle and the foreign-test strictness condition. -/
theorem selected_price_positive_descent {U : Set (Coord L C D)} {point : Space L C D}
    (hf : data.Feasible U point) (hv : data.NoMotion U point)
    (hε : 0 < data.ε) (hLambda : 0 < data.lambda) (hK : 0 < data.K₀)
    (hδ : 0 < data.δ)
    {i : L} (hWret : wCoord i ∈ U) (hPret : pCoord i ∈ U)
    (hGret : gCoord i data.probeColor ∈ U)
    (hsmall : data.z point i ≤ data.mu)
    (hraise : ∀ c, 0 ≤ data.gRaise i c ∧ data.gRaise i c ≤ data.eta)
    (hraiseY : ∀ k c, data.attach k = i → data.yRaise k c ≤ data.eta)
    (hslack : data.gRaise i data.probeColor < G i data.probeColor point)
    (hchild : ∀ k c, data.attach k = i → data.Retained U (.yFloor k c) →
      0 ≤ data.childValue point k c)
    (houtput : ∀ k c v, 0 ≤ v → 0 ≤ data.output k c v)
    (hweights : ∀ test, 0 ≤ data.testWeight test i)
    {siteShift remainder : ℝ} (hshift : data.childShift = siteShift + remainder)
    (hremainder : 0 ≤ remainder ∧ remainder ≤ data.δ / 8)
    (hsiteShift : siteShift + data.δ < data.K₀)
    (hsitePrice : -P i point / data.ε - siteShift - data.δ ≤ 0)
    (hlocking : -P i point / data.ε - siteShift - data.δ < -data.δ / 2 →
      ∀ test, 0 < data.testWeight test i →
      data.bound (.price test) < data.normal (.price test) point) :
    0 < data.theta point i ∧ data.theta point i ≤ data.δ := by
  constructor
  · by_contra! hnonpos
    by_cases hvery : data.theta point i < -2 * data.lambda
    · exact data.not_very_negative hf hv hε hLambda hK hWret hPret hsmall hraise hraiseY
        hslack hchild houtput hweights
        (hlocking (data.site_price_low_of_very_negative hshift hδ hLambda hremainder.2 hvery))
        hsiteShift hsitePrice hvery
    · exact data.not_moderate_nonpositive hf hv hε hLambda hGret (hraise _).1 hslack
        (le_of_not_gt hvery) hnonpos
  · rw [data.theta_from_site_price hshift]
    linarith [hremainder.1]

end HirschJournal.Scheduler.ModuleData
