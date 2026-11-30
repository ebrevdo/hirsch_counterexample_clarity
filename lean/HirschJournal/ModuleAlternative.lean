import HirschJournal.ModuleGap

/-!
# The assembled local vertex alternative

For an actual positive-height slice, either a directly produced
probed output attains its floor, or the state's zero bundle yields
a label shared by all children which receives a positive allowed raise.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler.ModuleData

variable {L C D K T S B : Type} [Fintype L]

/-- The smallness of ε needed for the basis displacement, with all
fixed-coordinate subsets and normal bases already accounted for. -/
def BasisScale (data : ModuleData L C D K T S B) {states : Set (L → ℝ)}
    (finite : states.Finite) (nonempty : states.Nonempty)
    (entries : ∀ s ∈ states, ∀ i, s i = 0 ∨ 1 ≤ s i)
    (level : 0 < data.signalLevel) (baseline : 0 ≤ data.baseline) : Prop :=
  data.mu / data.signalLevel < Classical.choose
    (state_matches_label_gap (C := C) (D := D) (K := K) (T := T) (S := S) (B := B)
      finite nonempty entries data.signalLevel data.baseline level baseline)

/-- The nonnegative weighted tests indexed by their site and bundle. The
two selection fields are the own and foreign conclusions of Lemma 5.1. -/
structure PriceScheme (data : ModuleData L C D K T S B)
    (states : Set (L → ℝ)) (Site Bundle : Type) where
  current : Site
  testSite : T → Site
  testBundle : T → Bundle
  bundleSite : Bundle → Site
  labels : Bundle → Set L
  siteShift : ℝ
  remainder : ℝ
  upper : ℝ
  nonnegative : ∀ t i, 0 ≤ data.testWeight t i
  weightSum : ∀ t, ∑ i, data.testWeight t i = 1
  testSupported : ∀ t i, 0 < data.testWeight t i → i ∈ labels (testBundle t)
  ownDisjoint : ∀ b t, bundleSite b = current → testSite t = current → testBundle t ≠ b →
    Disjoint (labels (testBundle t)) (labels b)
  shiftEq : data.childShift = siteShift + remainder
  smallRemainder : 0 ≤ remainder ∧ remainder ≤ data.δ / 8
  siteBound : siteShift + data.δ < data.K₀
  currentTestShift : ∀ t, testSite t = current → data.testShift t = siteShift
  nonnegativeUpper : 0 ≤ upper
  upperBound : ∀ t, data.K₀ - data.testShift t - data.δ ≤ upper
  currentUpper : data.K₀ - siteShift - data.δ ≤ upper
  testScale : ∀ t i, 0 < data.testWeight t i →
    -(1/2 : ℝ) / data.ε - data.testShift t - data.δ ≤ -upper / data.testWeight t i
  stateBundle : ∀ state ∈ states, ∃ b, bundleSite b = current ∧
    (∀ i ∈ labels b, state i = 0) ∧
    ∀ t, testSite t ≠ current → (∃ i ∈ labels b, 0 < data.testWeight t i) →
      ∃ j, 0 < data.testWeight t j ∧ state j ≠ 0
  select : ∀ b (price : L → ℝ), bundleSite b = current → (∀ i, price i ≤ upper) →
    (∀ t, testSite t = current → testBundle t = b →
      ∑ i, data.testWeight t i * price i ≤ 0) →
    ∃ i ∈ labels b, price i ≤ 0 ∧
      (price i < -data.δ / 2 → ∀ t, testSite t = current → testBundle t = b →
        0 < data.testWeight t i → ∑ j, data.testWeight t j * price j < 0)

variable (data : ModuleData L C D K T S B)

/-- A positive-height vertex with all required coordinates either has a
tight direct output of the probe color or yields the selected price
label with a positive raise θ ≤ δ. The retained child rows are the
actual rows of the installed child. -/
theorem local_vertex_alternative {Site Bundle : Type}
    {states : Set (L → ℝ)}
    (finite : states.Finite) (nonempty : states.Nonempty)
    (entries : ∀ s ∈ states, ∀ i, s i = 0 ∨ 1 ≤ s i)
    (signalRows : Set.range data.signalWeight = (Signal.testBody states).extremePoints ℝ)
    (level : 0 < data.signalLevel) (baseline : 0 ≤ data.baseline)
    (eps : 0 < data.ε) (lambda : 0 < data.lambda) (δpos : 0 < data.δ)
    (shift : 0 ≤ data.childShift) (Kpos : 0 < data.K₀)
    (μscale : 3 * data.mu ≤ 1/2) (ηscale : data.eta ≤ 1/2)
    (Gscale : data.ε * data.lambda + data.eta ≤ 1/4)
    (etaMu : data.eta ≤ data.mu)
    (basisScale : BasisScale data finite nonempty entries level baseline)
    (prices : PriceScheme data states Site Bundle)
    {U : Set (Coord L C D)} {point : Space L C D}
    (feasible : data.Feasible U point) (vertex : data.NoMotion U point)
    (keepW : ∀ i, wCoord i ∈ U) (keepP : ∀ i, pCoord i ∈ U)
    (keepF : ∀ i, fCoord i data.probeColor ∈ U)
    (keepG : ∀ i, gCoord i data.probeColor ∈ U)
    (fRaise : ∀ i c, 0 ≤ data.fRaise i c ∧ data.fRaise i c ≤ data.eta)
    (gRaise : ∀ i c, 0 ≤ data.gRaise i c ∧ data.gRaise i c ≤ data.eta)
    (yRaise : ∀ k c, data.yRaise k c ≤ data.eta)
    (childOutput : ∀ k c v, 0 ≤ v → 0 ≤ data.output k c v)
    (childFloor : ∀ k c, ∃ r, data.childNormal r = data.output k c ∧ 0 ≤ data.childBound r + data.outputOffset k c) :
    (∃ i, data.Tight U point (.fFloor i data.probeColor) ∨
      data.Tight U point (.gFloor i data.probeColor)) ∨
      ∃ i, data.Small U point i ∧ 0 < data.theta point i ∧ data.theta point i ≤ data.δ := by
  classical
  by_cases h : ∃ i, data.Tight U point (.fFloor i data.probeColor) ∨
      data.Tight U point (.gFloor i data.probeColor)
  · exact Or.inl h
  right
  have hFret (i : L) : data.Retained U (.fFloor i data.probeColor) := by
    intro d hd
    simp [normal, F, W, hd _ (keepW i), hd _ (keepF i)]
  have hGret (i : L) : data.Retained U (.gFloor i data.probeColor) := by
    intro d hd
    simp [normal, G, P, W, hd _ (keepW i), hd _ (keepP i), hd _ (keepG i)]
  have hF (i : L) : data.fRaise i data.probeColor < F i data.probeColor point := by
    refine lt_of_le_of_ne (feasible _ (hFret i)) fun he => ?_
    exact h ⟨i, Or.inl ⟨hFret i, he.symm⟩⟩
  have hG (i : L) : data.gRaise i data.probeColor < G i data.probeColor point := by
    refine lt_of_le_of_ne (feasible _ (hGret i)) fun he => ?_
    exact h ⟨i, Or.inr ⟨hGret i, he.symm⟩⟩
  have hchild k c (hr : data.Retained U (.yFloor k c)) : 0 ≤ data.childValue point k c := by
    obtain ⟨r, hn, hb⟩ := childFloor k c
    exact data.child_value_nonnegative_of_retained feasible eps (childOutput k c) hr hn hb
  have gap i := data.label_gap feasible vertex etaMu (keepF i) (fRaise i _).1 (hF i)
  have small i := (gap i).1
  have large i := (gap i).2
  have strict := data.incident_large_price_tests_strict feasible eps keepW keepP
    μscale large prices.nonnegativeUpper prices.upperBound prices.nonnegative
    prices.weightSum prices.testScale
  have signNonnegative : states ⊆ Ici 0 := by
    intro s hs i
    rcases entries s hs i with hzero | hlarge
    · exact hzero.ge
    · exact zero_le_one.trans hlarge
  have signalExact (z : L → ℝ) :
      (∀ t, data.signalLevel ≤ ∑ i, data.signalWeight t i * z i) ↔
        normalizedSignal data.signalLevel z ∈ Signal.upperHull states := by
    have he := Signal.signal_vertices_iff finite nonempty entries data.signalLevel level z
    change (∀ c ∈ (Signal.testBody states).extremePoints ℝ,
        data.signalLevel ≤ Signal.price c z) ↔
          normalizedSignal data.signalLevel z ∈ Signal.upperHull states at he
    apply Iff.trans _ he
    rw [← signalRows]
    constructor
    · rintro ht c ⟨t, rfl⟩
      simpa only [Signal.price_apply] using ht t
    · intro ht t
      simpa only [Signal.price_apply] using ht _ ⟨t, rfl⟩
  have qVertex := data.normalized_signal_vertex feasible keepW level large signNonnegative signalExact
    (data.large_motion_zero feasible vertex keepW keepP large hF eps lambda Kpos.le
      baseline shift μscale ηscale Gscale (fun i c => (fRaise i c).2)
      (fun i c => (gRaise i c).2) yRaise hchild childOutput prices.nonnegative strict)
  have wh (i : L) : 0 ≤ W i point :=
    feasible (.wFloor i) (data.retained_single (keepW i) rfl)
  have hμ : 0 ≤ data.mu := by unfold mu; positivity
  obtain ⟨state, hs, zeros⟩ := (Classical.choose_spec
    (state_matches_label_gap (C := C) (D := D) (K := K) (T := T) (S := S) (B := B)
      finite nonempty entries data.signalLevel data.baseline level baseline)).2
    data U point rfl rfl wh hμ basisScale small large qVertex
  obtain ⟨bundle, hcurrent, hzero, foreign⟩ := prices.stateBundle state hs
  let u (i : L) := -P i point / data.ε - prices.siteShift - data.δ
  have hu (i : L) : u i ≤ prices.upper := by
    have hp : -data.K₀ * data.ε ≤ P i point :=
      feasible (.pFloor i) (data.p_floor_retained (keepW i) (keepP i))
    have he : -P i point / data.ε ≤ data.K₀ := (div_le_iff₀ eps).mpr (by linarith)
    dsimp [u]
    linarith [prices.currentUpper]
  have htest (t : T) (ht : prices.testSite t = prices.current) :
      ∑ i, data.testWeight t i * u i ≤ 0 := by
    have hret : data.Retained U (.price t) := by
      intro vector hv
      simp [normal, P, W, hv _ (keepW _), hv _ (keepP _), LinearMap.sum_apply]
    have hfeas := sub_nonneg.mpr (feasible (.price t) hret)
    rw [data.price_slack t eps.ne'] at hfeas
    have hsum : ∑ i, data.testWeight t i * data.testPrice point t i ≤ 0 :=
      nonpos_of_mul_nonneg_right hfeas (neg_lt_zero.mpr eps)
    simpa only [u, testPrice, prices.currentTestShift t ht] using hsum
  obtain ⟨i, hi, hui, locking⟩ := prices.select bundle u hcurrent hu (fun t ht _ => htest t ht)
  obtain ⟨label, _, hismall, hpos, hup⟩ := data.selected_state_bundle_descends
    feasible vertex eps lambda Kpos δpos keepW keepP keepG small gRaise yRaise hG
    hchild childOutput prices.nonnegative strict prices.shiftEq prices.smallRemainder
    prices.siteBound state zeros prices.current bundle prices.testSite prices.testBundle
    prices.labels prices.testSupported (fun t => prices.ownDisjoint bundle t hcurrent) hzero foreign (by
      refine ⟨i, hi, hui, ?_⟩
      intro hlow t ht hb hweight
      have hsum := locking hlow t ht hb hweight
      rw [← sub_pos, data.price_slack t eps.ne']
      apply mul_pos_of_neg_of_neg (neg_lt_zero.mpr eps)
      simpa only [u, testPrice, prices.currentTestShift t ht] using hsum)
  exact ⟨label, hismall, hpos, hup⟩

end HirschJournal.Scheduler.ModuleData
