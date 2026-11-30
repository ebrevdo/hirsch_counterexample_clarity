import HirschJournal.ModulePrice
import HirschJournal.Signal

/-!
# The simultaneous motion on the large labels

Under the §4.3 numerical inequalities, only the signal rows can detect
a two-sided variation of W supported on large labels. This makes the
normalized signal a vertex of its slice with the small labels fixed.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler.ModuleData

variable {L C D K T S B : Type} [Fintype L] (data : ModuleData L C D K T S B)

theorem large_price {U : Set (Coord L C D)} {point : Space L C D}
    (hf : data.Feasible U point) {i : L} (hPret : pCoord i ∈ U)
    (small_scale : 3 * data.mu ≤ 1/2) (large : 1 < data.z point i) :
    (1/2 : ℝ) < P i point := by
  have hp := hf (.pLink i) (data.retained_single hPret rfl)
  change -data.baseline - 3 * data.mu ≤ point (pCoord i) at hp
  change 1 < W i point - data.baseline at large
  change (1/2 : ℝ) < W i point + point (pCoord i)
  linarith

private theorem large_G {U : Set (Coord L C D)} {point : Space L C D}
    (hf : data.Feasible U point) (hε : 0 < data.ε) (hLambda : 0 ≤ data.lambda)
    (hshift : 0 ≤ data.childShift)
    (hsmall : data.ε * data.lambda + data.eta ≤ 1/4)
    {i : L} {c : C} (hg : gCoord i c ∈ U) (hp : (1/2 : ℝ) < P i point) :
    data.eta < G i c point := by
  have hl := hf (.gLink i c) (data.g_link_retained hg)
  change data.ε * data.childShift / 2 + data.ε * data.lambda * (1 - 2 * data.o c) ≤
    point (gCoord i c) at hl
  have h := mul_nonneg hε.le hshift
  have hprod := mul_nonneg hε.le hLambda
  change data.eta < (1/2 : ℝ) * P i point + point (gCoord i c)
  by_cases hc : c = data.probeColor
  · subst c
    rw [data.o_probe] at hl
    linarith
  · rw [data.o_other hc] at hl
    linarith

/-- All nonsignal rows are insensitive at a vertex to the W motion
supported on large labels. If it also annihilates the tight signal rows,
that motion is zero. -/
theorem large_motion_zero {U : Set (Coord L C D)} {point : Space L C D}
    (hf : data.Feasible U point) (hv : data.NoMotion U point)
    (hW : ∀ i, wCoord i ∈ U) (hP : ∀ i, pCoord i ∈ U)
    (hLarge : ∀ i, ¬data.Small U point i → 1 < data.z point i)
    (hFslack : ∀ i, data.fRaise i data.probeColor < F i data.probeColor point)
    (hε : 0 < data.ε) (hLambda : 0 < data.lambda) (hK : 0 ≤ data.K₀)
    (hbase : 0 ≤ data.baseline) (hshift : 0 ≤ data.childShift)
    (hμ : 3 * data.mu ≤ 1/2) (hη : data.eta ≤ 1/2)
    (hGscale : data.ε * data.lambda + data.eta ≤ 1/4)
    (hfRaise : ∀ i c, data.fRaise i c ≤ data.eta)
    (hgRaise : ∀ i c, data.gRaise i c ≤ data.eta)
    (hyRaise : ∀ k c, data.yRaise k c ≤ data.eta)
    (hchild : ∀ k c, data.Retained U (.yFloor k c) → 0 ≤ data.childValue point k c)
    (houtput : ∀ k c v, 0 ≤ v → 0 ≤ data.output k c v)
    (htest : ∀ t i, 0 ≤ data.testWeight t i)
    (htestStrict : ∀ t i, ¬data.Small U point i → 0 < data.testWeight t i →
      data.bound (.price t) < data.normal (.price t) point)
    (direction : L → ℝ)
    (hfix : ∀ i, data.Small U point i → direction i = 0)
    (hSignal : ∀ t, data.Tight U point (.signal t) →
      ∑ i, data.signalWeight t i * direction i = 0) : direction = 0 := by
  classical
  have heta : 0 < data.eta := by unfold eta; positivity
  have hp i hi := data.large_price hf (hP i) hμ (hLarge i hi)
  have hF {i : L} (hi : ¬data.Small U point i) {c : C}
      (hc : c ≠ data.probeColor) (hret : fCoord i c ∈ U) :
      data.eta < F i c point := by
    have he := data.f_link_other_lower hf hret hc
    linarith [hLarge i hi]
  have hG {i : L} (hi : ¬data.Small U point i) {c : C} (hret : gCoord i c ∈ U) :
      data.eta < G i c point :=
    data.large_G hf hε hLambda.le hshift hGscale hret (hp i hi)
  have hY {k : K} (hk : ¬data.Small U point (data.attach k)) (c : C)
      (hret : data.Retained U (.yFloor k c)) : data.eta < data.Y point k c := by
    have hlo := mul_nonneg hε.le (hchild k c hret)
    have hsh := mul_nonneg hε.le hshift
    rw [data.Y_eq, mul_add]
    linarith [hη, hp _ hk]
  have hout : ∀ j ∉ U, (wMotion direction : Space L C D) j = 0 := by
    rintro (i | j) hj
    · exact False.elim (hj (hW i))
    · rfl
  have hunit : (wMotion direction : Space L C D) = 0 := by
    apply hv _ hout
    intro r htight
    rw [data.w_motion_normal]
    cases r <;> try rfl
    case wFloor i =>
      by_cases hi : data.Small U point i
      · exact hfix _ hi
      · have he : W i point = 0 := htight.2
        have hz := hLarge i hi
        unfold z at hz
        linarith
    case pFloor i =>
      by_cases hi : data.Small U point i
      · exact hfix _ hi
      · have he : P i point = -data.K₀ * data.ε := htight.2
        linarith [hp i hi, mul_nonneg hK hε.le]
    case fFloor i c =>
      by_cases hi : data.Small U point i
      · exact hfix _ hi
      · have he : F i c point = data.fRaise i c := htight.2
        by_cases hc : c = data.probeColor
        · subst c
          exact False.elim ((hFslack i).ne' he)
        · have hr : fCoord i c ∈ U := by
            apply data.retained_of_unit htight.1
            rw [data.f_unit_normal]
            simp [indicator]
          linarith [hF hi hc hr, hfRaise i c]
    case gFloor i c =>
      by_cases hi : data.Small U point i
      · change direction i / 2 = 0
        rw [hfix i hi, zero_div]
      · have he : G i c point = data.gRaise i c := htight.2
        have hr : gCoord i c ∈ U := by
          apply data.retained_of_unit htight.1
          rw [data.g_unit_normal]
          simp [indicator]
        linarith [hG hi hr, hgRaise i c]
    case yFloor k c =>
      by_cases hi : data.Small U point (data.attach k)
      · exact hfix _ hi
      · have he : data.propagated k c point = data.yRaise k c - data.yOffset k c := htight.2
        have hl := hY hi c htight.1
        unfold Y at hl
        linarith [hyRaise k c]
    case fPair i pair =>
      by_cases hi : data.Small U point i
      · change 2 * direction i = 0
        rw [hfix i hi, mul_zero]
      · have hπ : ¬(pair.val.1 = data.probeColor ∨ pair.val.2 = data.probeColor) :=
          fun h => hi ⟨pair, h, htight⟩
        have hr := data.f_pair_retained_colors pair htight.1
        have he : F i pair.val.1 point + F i pair.val.2 point = data.eta := htight.2
        linarith [hF hi (fun h => hπ (Or.inl h)) hr.1, hF hi (fun h => hπ (Or.inr h)) hr.2]
    case gPair i pair =>
      by_cases hi : data.Small U point i
      · exact hfix _ hi
      · have hr := data.g_pair_retained_colors pair htight.1
        have he : G i pair.val.1 point + G i pair.val.2 point = data.eta := htight.2
        linarith [hG hi hr.1, hG hi hr.2]
    case yPair k pair =>
      by_cases hi : data.Small U point (data.attach k)
      · change 2 * direction (data.attach k) = 0
        rw [hfix _ hi, mul_zero]
      · have he : data.propagated k pair.val.1 point + data.propagated k pair.val.2 point =
            data.eta - data.yOffset k pair.val.1 - data.yOffset k pair.val.2 := htight.2
        have hr := data.y_pair_retained_floors pair hε.le (houtput k) htight.1
        have h1 := hY hi pair.val.1 hr.1
        have h2 := hY hi pair.val.2 hr.2
        unfold Y at h1 h2
        linarith
    case price t =>
      change ∑ i, data.testWeight t i * direction i = 0
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : data.Small U point i
      · rw [hfix i hi, mul_zero]
      · have hw : data.testWeight t i = 0 := by
          by_contra h
          exact (htestStrict t i hi (lt_of_le_of_ne (htest t i) (Ne.symm h))).ne htight.2.symm
        rw [hw, zero_mul]
    case signal t =>
      exact hSignal t htight
  funext i
  exact congrFun hunit (wCoord i : Coord L C D)

/-- The signal row's slack in the centered W coordinates. -/
theorem signal_row_slack (point : Space L C D) (t : S) :
    data.normal (.signal t) point - data.bound (.signal t) =
      (∑ i, data.signalWeight t i * data.z point i) - data.signalLevel := by
  simp only [normal, bound, z, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib]
  have he : (∑ i, data.signalWeight t i * data.baseline) =
      data.baseline * ∑ i, data.signalWeight t i := by
    rw [Finset.mul_sum]
    simp [mul_comm]
  rw [he]
  ring

/-- The normalized signal (z^+/(A+\sum_i z^-_i)). -/
def normalizedSignal (level : ℝ) (z : L → ℝ) : L → ℝ :=
  fun i => Signal.positivePart z i / Signal.mass level z

/-- §4.3, the state selected by the vertex. A two-sided segment of the
normalized signal slice lifts to a W direction supported on the large
labels and annihilating every tight signal row. If the module's
large-label motion criterion forces that direction to vanish, the
normalized signal is a vertex of the slice. -/
theorem normalized_signal_vertex
    {U : Set (Coord L C D)} {point : Space L C D}
    (hf : data.Feasible U point) (hW : ∀ i, wCoord i ∈ U)
    (hLevel : 0 < data.signalLevel)
    (large : ∀ i, ¬data.Small U point i → 1 < data.z point i)
    {states : Set (L → ℝ)} (nonnegative : states ⊆ Ici 0)
    (signalExact : ∀ z : L → ℝ,
      (∀ t, data.signalLevel ≤ ∑ i, data.signalWeight t i * z i) ↔
        normalizedSignal data.signalLevel z ∈ Signal.upperHull states)
    (noLargeMotion : ∀ direction : L → ℝ,
      (∀ i, data.Small U point i → direction i = 0) →
      (∀ t, data.Tight U point (.signal t) →
        ∑ i, data.signalWeight t i * direction i = 0) →
      direction = 0) :
    let q := normalizedSignal data.signalLevel (data.z point)
    q ∈ ({p ∈ Signal.upperHull states | ∀ i, data.Small U point i → p i = q i}).extremePoints ℝ := by
  classical
  let z := data.z point
  let q := normalizedSignal data.signalLevel z
  let mass := Signal.mass data.signalLevel z
  have hmass : 0 < mass := by
    unfold mass Signal.mass
    exact add_pos_of_pos_of_nonneg hLevel (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  have hretain (t : S) : data.Retained U (.signal t) := by
    intro v hv
    have he : ∀ i, W i v = 0 := fun i => hv _ (hW i)
    simp [normal, LinearMap.sum_apply, he]
  have hq : q ∈ Signal.upperHull states := by
    apply (signalExact z).mp
    intro t
    have h := sub_nonneg.mpr (hf (.signal t) (hretain t))
    rw [data.signal_row_slack] at h
    exact sub_nonneg.mp h
  refine ⟨⟨hq, fun _ _ => rfl⟩, ?_⟩
  intro first hfirst last hlast hin
  obtain ⟨a,b,ha,hb,hab,hcomb⟩ := hin
  have hupper (x : L → ℝ) (hx : x ∈ Signal.upperHull states) : 0 ≤ x := by
    obtain ⟨s,hs,r,hr,rfl⟩ := Set.mem_add.mp hx
    exact add_nonneg (convexHull_min nonnegative (convex_Ici _) hs) hr
  let lift (x : L → ℝ) (i : L) :=
    if data.Small U point i then z i else mass * x i
  have stableMass (x : L → ℝ) (hx : 0 ≤ x) :
      Signal.mass data.signalLevel (lift x) = mass := by
    unfold Signal.mass mass
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hs : data.Small U point i
    · simp [Signal.negativePart, lift, hs]
    · have hz : 0 ≤ z i := by exact (zero_lt_one.trans (large i hs)).le
      have hm : 0 ≤ mass * x i := mul_nonneg hmass.le (hx i)
      simp [Signal.negativePart, lift, hs, max_eq_right (neg_nonpos.mpr hm), max_eq_right (neg_nonpos.mpr hz)]
  have hread (x : L → ℝ) (hx : 0 ≤ x) (hfix : ∀ i, data.Small U point i → x i = q i) :
      normalizedSignal data.signalLevel (lift x) = x := by
    funext i
    unfold normalizedSignal
    rw [stableMass x hx]
    by_cases hs : data.Small U point i
    · rw [hfix i hs]
      simp [lift, hs, Signal.positivePart]
      rfl
    · have hm : 0 ≤ mass * x i := mul_nonneg hmass.le (hx i)
      simp [Signal.positivePart, lift, hs, max_eq_left hm, hmass.ne']
  have firstFeasible : ∀ t, data.signalLevel ≤ ∑ i, data.signalWeight t i * lift first i := by
    apply (signalExact (lift first)).mpr
    rw [hread first (hupper _ hfirst.1) hfirst.2]
    exact hfirst.1
  have lastFeasible : ∀ t, data.signalLevel ≤ ∑ i, data.signalWeight t i * lift last i := by
    apply (signalExact (lift last)).mpr
    rw [hread last (hupper _ hlast.1) hlast.2]
    exact hlast.1
  change a • first + b • last = q at hcomb
  have hpoint (i : L) : a * lift first i + b * lift last i = z i := by
    by_cases hi : data.Small U point i
    · simp only [lift, hi, ite_true]
      rw [← add_mul, hab, one_mul]
    · have hz : 0 ≤ z i := (zero_lt_one.trans (large i hi)).le
      have hs : a * first i + b * last i = z i / mass := by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q, normalizedSignal,
          Signal.positivePart, max_eq_left hz] using congrFun hcomb i
      simp only [lift, hi, ite_false]
      calc
        _ = mass * (a * first i + b * last i) := by ring
        _ = z i := by rw [hs, mul_div_cancel₀ _ hmass.ne']
  let direction := fun i => lift first i - lift last i
  have hzero : direction = 0 := by
    apply noLargeMotion direction
    · intro i hi
      simp [direction, lift, hi]
    · intro t htight
      have hs := sub_eq_zero.mpr htight.2
      rw [data.signal_row_slack] at hs
      have hsig := sub_eq_zero.mp hs
      have hcombo :
          a * (∑ i, data.signalWeight t i * lift first i) +
            b * (∑ i, data.signalWeight t i * lift last i) = data.signalLevel := by
        rw [← hsig, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        change a * (data.signalWeight t i * lift first i) + b * (data.signalWeight t i * lift last i) =
          data.signalWeight t i * z i
        rw [← hpoint i]
        ring
      have hF := mul_nonneg ha.le (sub_nonneg.mpr (firstFeasible t))
      have hL := mul_nonneg hb.le (sub_nonneg.mpr (lastFeasible t))
      have hbal := congrArg (fun r : ℝ => r * data.signalLevel) hab
      have hf : a * ((∑ i, data.signalWeight t i * lift first i) - data.signalLevel) = 0 := by
        linarith
      have hl : b * ((∑ i, data.signalWeight t i * lift last i) - data.signalLevel) = 0 := by
        linarith
      have hf' := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left ha.ne')
      have hl' := sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_left hb.ne')
      simp_rw [direction, mul_sub]
      rw [Finset.sum_sub_distrib, hf', hl', sub_self]
  have heq : first = last := by
    funext i
    by_cases hi : data.Small U point i
    · exact (hfirst.2 i hi).trans (hlast.2 i hi).symm
    · have hz := congrFun hzero i
      change lift first i - lift last i = 0 at hz
      simp only [lift, hi, ite_false] at hz
      exact mul_left_cancel₀ hmass.ne' (sub_eq_zero.mp hz)
  rw [← heq, ← add_smul, hab, one_smul] at hcomb
  exact hcomb

end HirschJournal.Scheduler.ModuleData
