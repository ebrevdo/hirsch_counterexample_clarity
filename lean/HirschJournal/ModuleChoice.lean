import HirschJournal.ModuleState

/-!
# Selecting a descending label from the state's zero bundle

The finite price-test data serve exactly the own and foreign roles in §4.3.
The inequalities below are those of the module, in physical coordinates.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler.ModuleData

variable {L C D K T S B : Type} [Fintype L] (data : ModuleData L C D K T S B)

/-- A common upper bound for all sampled price readings follows from the
retained ordinary p floors. -/
theorem test_price_upper {U : Set (Coord L C D)} {point : Space L C D}
    (hf : data.Feasible U point) (hε : 0 < data.ε)
    (hW : ∀ i, wCoord i ∈ U) (hP : ∀ i, pCoord i ∈ U)
    (t : T) (i : L) {upper : ℝ} (hshift : data.K₀ - data.testShift t - data.δ ≤ upper) :
    data.testPrice point t i ≤ upper := by
  have hlo : -data.K₀ * data.ε ≤ P i point :=
    hf (.pFloor i) (data.p_floor_retained (hW i) (hP i))
  have hhi : -P i point / data.ε ≤ data.K₀ := by
    apply (div_le_iff₀ hε).mpr
    linarith
  unfold testPrice
  linarith

/-- All price tests reading a large label are strict under the quantitative
smallness bound for the fixed positive weights. -/
theorem incident_large_price_tests_strict
    {U : Set (Coord L C D)} {point : Space L C D}
    (hf : data.Feasible U point) (hε : 0 < data.ε)
    (hW : ∀ i, wCoord i ∈ U) (hP : ∀ i, pCoord i ∈ U)
    (hμ : 3 * data.mu ≤ 1/2)
    (large : ∀ i, ¬data.Small U point i → 1 < data.z point i)
    {upper : ℝ} (hupper : 0 ≤ upper)
    (hshift : ∀ t, data.K₀ - data.testShift t - data.δ ≤ upper)
    (hweights : ∀ t i, 0 ≤ data.testWeight t i)
    (hsum : ∀ t, ∑ i, data.testWeight t i = 1)
    (hsmall : ∀ t i, 0 < data.testWeight t i →
      -(1/2 : ℝ) / data.ε - data.testShift t - data.δ ≤ -upper / data.testWeight t i) :
    ∀ t i, ¬data.Small U point i → 0 < data.testWeight t i →
      data.bound (.price t) < data.normal (.price t) point := by
  intro t i hlarge hweight
  exact data.price_test_strict_of_large hε t i hupper (hweights t) (hsum t) hweight
    (fun j => data.test_price_upper hf hε hW hP t j (hshift t)) (hsmall t i hweight)
    (data.large_price hf (hP i) hμ (large i hlarge))

/-- §4.3, the price witness on a zero bundle gives an allowed positive
raise. An incident test is either an own test of this bundle, a foreign
test with a nonzero state entry, or an own test on a disjoint bundle. -/
theorem selected_state_bundle_descends {Site Bundle : Type}
    {U : Set (Coord L C D)} {point : Space L C D}
    (hf : data.Feasible U point) (hv : data.NoMotion U point)
    (hε : 0 < data.ε) (hLambda : 0 < data.lambda) (hK : 0 < data.K₀)
    (hδ : 0 < data.δ)
    (hW : ∀ i, wCoord i ∈ U) (hP : ∀ i, pCoord i ∈ U)
    (hG : ∀ i, gCoord i data.probeColor ∈ U)
    (hsmall : ∀ i, data.Small U point i → data.z point i ≤ data.mu)
    (hraise : ∀ i c, 0 ≤ data.gRaise i c ∧ data.gRaise i c ≤ data.eta)
    (hraiseY : ∀ k c, data.yRaise k c ≤ data.eta)
    (hGslack : ∀ i, data.gRaise i data.probeColor < G i data.probeColor point)
    (hchild : ∀ k c, data.Retained U (.yFloor k c) → 0 ≤ data.childValue point k c)
    (houtput : ∀ k c v, 0 ≤ v → 0 ≤ data.output k c v)
    (hweights : ∀ test i, 0 ≤ data.testWeight test i)
    (hstrict : ∀ t i, ¬data.Small U point i → 0 < data.testWeight t i →
      data.bound (.price t) < data.normal (.price t) point)
    {siteShift remainder : ℝ} (hshift : data.childShift = siteShift + remainder)
    (hremainder : 0 ≤ remainder ∧ remainder ≤ data.δ / 8)
    (hsiteShift : siteShift + data.δ < data.K₀)
    (state : L → ℝ) (hstate : ∀ i, state i = 0 ↔ data.Small U point i)
    (current : Site) (bundle : Bundle) (testSite : T → Site) (testBundle : T → Bundle)
    (labels : Bundle → Set L)
    (testSupported : ∀ t i, 0 < data.testWeight t i → i ∈ labels (testBundle t))
    (ownDisjoint : ∀ t, testSite t = current → testBundle t ≠ bundle →
      Disjoint (labels (testBundle t)) (labels bundle))
    (zeros : ∀ i ∈ labels bundle, state i = 0)
    (foreign : ∀ t, testSite t ≠ current →
      (∃ i ∈ labels bundle, 0 < data.testWeight t i) →
      ∃ j, 0 < data.testWeight t j ∧ state j ≠ 0)
    (own : ∃ i ∈ labels bundle,
      -P i point / data.ε - siteShift - data.δ ≤ 0 ∧
      (-P i point / data.ε - siteShift - data.δ < -data.δ / 2 →
        ∀ t, testSite t = current → testBundle t = bundle → 0 < data.testWeight t i →
          data.bound (.price t) < data.normal (.price t) point)) :
    ∃ i ∈ labels bundle, data.Small U point i ∧
      0 < data.theta point i ∧ data.theta point i ≤ data.δ := by
  classical
  obtain ⟨i, hi, hprice, hlock⟩ := own
  have hismall := (hstate i).mp (zeros i hi)
  refine ⟨i, hi, hismall, data.selected_price_positive_descent hf hv hε hLambda hK hδ
    (hW i) (hP i) (hG i) (hsmall i hismall) (hraise i)
    (fun k c _ => hraiseY k c) (hGslack i) (fun k c _ => hchild k c) houtput
    (fun t => hweights t i) hshift hremainder hsiteShift hprice ?_⟩
  intro hlow t hw
  by_cases ht : testSite t = current
  · by_cases hb : testBundle t = bundle
    · exact hlock hlow t ht hb hw
    · have hdis := ownDisjoint t ht hb
      exact False.elim ((Set.disjoint_left.mp hdis) (testSupported t i hw) hi)
  · obtain ⟨j, hj, hnonzero⟩ := foreign t ht ⟨i, hi, hw⟩
    exact hstrict t j (fun h => hnonzero ((hstate j).mpr h)) hj

end HirschJournal.Scheduler.ModuleData
