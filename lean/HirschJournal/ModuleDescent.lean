import HirschJournal.ModuleVertex
import HirschJournal.ModuleSupport

/-!
# The selected label passes a positive raise

The two nonpositive cases of §4.3 use the G-link motion and the p-W
motion, respectively. Every tight retained row is checked against the
actual module's normal formulas.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.ModuleData

variable {L C D K T S B : Type} [Fintype L] (data : ModuleData L C D K T S B)

omit [Fintype L] in
theorem Y_scaled {point : Space L C D} {k : K} {c : C} (hε : data.ε ≠ 0) :
    data.Y point k c = data.ε *
      (data.childValue point k c - data.theta point (data.attach k)) := by
  simp only [Y, yOffset, propagated, childValue, theta, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, smul_eq_mul]
  field_simp
  ring

private theorem g_other_gt_eta {U : Set (Coord L C D)} {point : Space L C D}
    (hf : data.Feasible U point) (hε : 0 < data.ε) (hLambda : 0 < data.lambda)
    {i : L} {c : C} (hret : gCoord i c ∈ U) (hc : c ≠ data.probeColor)
    (hθ : data.theta point i ≤ 0) : data.eta < G i c point := by
  have hl := data.G_link_lower hf hε.ne' hret
  rw [data.o_other hc] at hl
  have hprod : data.ε * data.lambda ≤ data.ε *
      (-data.theta point i / 2 + data.lambda * (1 - 2 * 0)) :=
    mul_le_mul_of_nonneg_left (by linarith) hε.le
  unfold eta
  linarith [mul_pos hε hLambda, hprod.trans hl]

/-- §4.3, first case. At a small nonpositive child raise, the probed G
cannot keep its floor slack. -/
theorem not_moderate_nonpositive {U : Set (Coord L C D)} {point : Space L C D}
    (hf : data.Feasible U point) (hv : data.NoMotion U point)
    (hε : 0 < data.ε) (hLambda : 0 < data.lambda)
    {i : L} (hret : gCoord i data.probeColor ∈ U)
    (hraise : 0 ≤ data.gRaise i data.probeColor)
    (hslack : data.gRaise i data.probeColor < G i data.probeColor point)
    (hmoderate : -2 * data.lambda ≤ data.theta point i)
    (hnonpositive : data.theta point i ≤ 0) : False := by
  have hpos := hraise.trans_lt hslack
  rcases data.g_unit_tight hv hret with hlink | hfloor | ⟨pair, hc, hp⟩
  · have he := data.G_sub_link (point := point) (i := i) (c := data.probeColor) hε.ne'
    rw [hlink.2, sub_self, data.o_probe] at he
    have hnonpos : data.ε * (-data.theta point i / 2 + data.lambda * (1 - 2 * 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε.le (by linarith)
    linarith
  · exact hslack.ne' hfloor.2
  · have hh : G i pair.val.1 point + G i pair.val.2 point = data.eta := hp.2
    have hs := data.g_pair_retained_colors pair hp.1
    rcases hc with h | h
    · have hother : pair.val.2 ≠ data.probeColor := fun h' => pair.property (h.trans h'.symm)
      have hg := data.g_other_gt_eta hf hε hLambda hs.2 hother hnonpositive
      rw [h] at hh
      linarith
    · have hother : pair.val.1 ≠ data.probeColor := fun h' => pair.property (h'.trans h.symm)
      have hg := data.g_other_gt_eta hf hε hLambda hs.1 hother hnonpositive
      rw [h] at hh
      linarith

omit [Fintype L] in
/-- Rewriting the selected site price gives the child raise in the paper. -/
theorem theta_from_site_price {point : Space L C D} {i : L} {siteShift remainder : ℝ}
    (hshift : data.childShift = siteShift + remainder) :
    data.theta point i = data.δ + (-P i point / data.ε - siteShift - data.δ) - remainder := by
  unfold theta
  rw [hshift]
  ring

omit [Fintype L] in
/-- In the second case, the selected label's price is below the locking
threshold of its own site's tests. -/
theorem site_price_low_of_very_negative {point : Space L C D} {i : L}
    {siteShift remainder : ℝ} (hshift : data.childShift = siteShift + remainder)
    (hδ : 0 < data.δ) (hLambda : 0 < data.lambda) (hsmall : remainder ≤ data.δ / 8)
    (hvery : data.theta point i < -2 * data.lambda) :
    -P i point / data.ε - siteShift - data.δ < -data.δ / 2 := by
  rw [data.theta_from_site_price hshift] at hvery
  linarith

/-- §4.3, second case. When θ is very negative, none of the rows that can
see the p-W motion are tight, contradicting the vertex condition. -/
theorem not_very_negative {U : Set (Coord L C D)} {point : Space L C D}
    (hf : data.Feasible U point) (hv : data.NoMotion U point)
    (hε : 0 < data.ε) (hLambda : 0 < data.lambda) (hK : 0 < data.K₀)
    {i : L} (hWret : wCoord i ∈ U) (hPret : pCoord i ∈ U)
    (hsmall : data.z point i ≤ data.mu)
    (hraise : ∀ c, 0 ≤ data.gRaise i c ∧ data.gRaise i c ≤ data.eta)
    (hraiseY : ∀ k c, data.attach k = i → data.yRaise k c ≤ data.eta)
    (hslack : data.gRaise i data.probeColor < G i data.probeColor point)
    (hchild : ∀ k c, data.attach k = i → data.Retained U (.yFloor k c) →
      0 ≤ data.childValue point k c)
    (houtput : ∀ k c v, 0 ≤ v → 0 ≤ data.output k c v)
    (hweights : ∀ test, 0 ≤ data.testWeight test i)
    (hprice : ∀ test, 0 < data.testWeight test i →
      data.bound (.price test) < data.normal (.price test) point)
    {siteShift : ℝ} (hshift : siteShift + data.δ < data.K₀)
    (hsitePrice : -P i point / data.ε - siteShift - data.δ ≤ 0)
    (hvery : data.theta point i < -2 * data.lambda) : False := by
  classical
  have hnonpos : data.theta point i ≤ 0 := by linarith
  have heta : 0 < data.eta := by unfold eta; positivity
  have hpLower : -data.K₀ * data.ε ≤ P i point :=
    hf (.pFloor i) (data.p_floor_retained hWret hPret)
  have hpFloor : ¬ data.Tight U point (.pFloor i) := by
    intro h
    have he : P i point = -data.K₀ * data.ε := h.2
    rw [he, show -(-data.K₀ * data.ε) / data.ε = data.K₀ by field_simp] at hsitePrice
    linarith
  have hpLink : ¬ data.Tight U point (.pLink i) := by
    intro h
    have he : P i point = data.z point i - 3 * data.mu := by
      have he := h.2
      simp only [normal, bound, LinearMap.proj_apply] at he
      simp [P, z, he]
      ring
    have hm : -2 * data.mu < -data.K₀ * data.ε := by
      unfold mu
      nlinarith [mul_pos hK hε]
    linarith
  have hg {c : C} (hcRet : gCoord i c ∈ U) (hc : c ≠ data.probeColor) :
      data.eta < G i c point :=
    data.g_other_gt_eta hf hε hLambda hcRet hc hnonpos
  have hgZero {c : C} (hcRet : gCoord i c ∈ U) : 0 ≤ G i c point := by
    by_cases hc : c = data.probeColor
    · subst c
      exact ((hraise _).1.trans_lt hslack).le
    · exact (heta.trans (hg hcRet hc)).le
  have hy {k : K} {c : C} (hk : data.attach k = i)
      (hret : data.Retained U (.yFloor k c)) : data.eta < data.Y point k c := by
    rw [data.Y_scaled hε.ne', hk]
    have hlt : data.lambda / 4 < data.childValue point k c - data.theta point i := by
      linarith [hchild k c hk hret]
    unfold eta
    rw [show data.ε * data.lambda / 4 = data.ε * (data.lambda / 4) by ring]
    exact mul_lt_mul_of_pos_left hlt hε
  apply unit_ne_zero (pCoord i)
  apply hv _ (unit_supported hPret)
  intro r htight
  rw [data.p_unit_normal]
  cases r <;> try rfl
  case pFloor j =>
    by_cases he : j = i
    · subst j
      exact False.elim (hpFloor htight)
    · exact indicator_ne he
  case pLink j =>
    by_cases he : j = i
    · subst j
      exact False.elim (hpLink htight)
    · exact indicator_ne he
  case gFloor j c =>
    by_cases he : j = i
    · subst j
      have hx : G i c point = data.gRaise i c := htight.2
      by_cases hc : c = data.probeColor
      · subst c
        exact False.elim (hslack.ne' hx)
      · have hret : gCoord i c ∈ U := by
          apply data.retained_of_unit htight.1
          rw [data.g_unit_normal]
          simp [indicator]
        exact False.elim (((hraise c).2.trans_lt (hg hret hc)).ne' hx)
    · change indicator j i / 2 = 0
      rw [indicator_ne he, zero_div]
  case gPair j pair =>
    by_cases he : j = i
    · subst j
      have hx : G i pair.val.1 point + G i pair.val.2 point = data.eta := htight.2
      have hs := data.g_pair_retained_colors pair htight.1
      by_cases hc : pair.val.1 = data.probeColor
      · have hc' : pair.val.2 ≠ data.probeColor := fun h => pair.property (hc.trans h.symm)
        linarith [hgZero hs.1, hg hs.2 hc']
      · linarith [hg hs.1 hc, hgZero hs.2]
    · exact indicator_ne he
  case yFloor k c =>
    by_cases hk : data.attach k = i
    · have h : data.propagated k c point = data.yRaise k c - data.yOffset k c := htight.2
      have he : data.Y point k c = data.yRaise k c := by unfold Y; linarith
      exact False.elim (((hraiseY k c hk).trans_lt (hy hk htight.1)).ne' he)
    · exact indicator_ne hk
  case yPair k pair =>
    by_cases hk : data.attach k = i
    · have he : data.propagated k pair.val.1 point + data.propagated k pair.val.2 point =
          data.eta - data.yOffset k pair.val.1 - data.yOffset k pair.val.2 := htight.2
      have hr := data.y_pair_retained_floors pair hε.le (houtput k) htight.1
      have hlo := hy hk hr.1
      have hhi := hy hk hr.2
      unfold Y at hlo hhi
      linarith
    · change 2 * indicator (data.attach k) i = 0
      rw [indicator_ne hk, mul_zero]
  case price test =>
    change data.testWeight test i = 0
    by_contra h
    exact ((hprice test (lt_of_le_of_ne (hweights test) (Ne.symm h))).ne) htight.2.symm

end HirschJournal.Scheduler.ModuleData
