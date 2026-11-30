import HirschJournal.ModuleNumerics

/-! Uniform scalar choices for the actual local inequalities of §4. -/

noncomputable section

open Set

namespace HirschJournal.Scheduler

/-- The elementary smallness bounds used by the vertex proof can be
satisfied together once the baseline, the fixed test weights, and the
basis radius have been chosen. -/
theorem choose_module_scale {Tests Labels : Type} [Finite Tests] [Finite Labels]
    {K lambda A radius : ℝ} (Kpos : 0 < K) (lam : 0 < lambda)
    (level : 0 < A) (basis : 0 < radius)
    (weight : Tests → Labels → ℝ) (shift : Tests → ℝ) (upper δ : ℝ) :
    ∃ eps₀ > 0, ∀ eps, 0 < eps → eps ≤ eps₀ →
      3 * ((K + 1) * eps) ≤ 1/2 ∧
      eps * lambda / 4 ≤ 1/2 ∧
      eps * lambda + eps * lambda / 4 ≤ 1/4 ∧
      ((K + 1) * eps) / A < radius ∧
      (∀ t i, 0 < weight t i →
        -(1/2 : ℝ) / eps - shift t - δ ≤ -upper / weight t i) := by
  obtain ⟨εPrice, εPricePos, εPriceOK⟩ := Numerics.choose_test_scale weight shift upper δ
  let μMax := 1 / (6 * (K + 1))
  let ηMax := 1 / (5 * lambda)
  let basisMax := A * radius / (2 * (K + 1))
  have μMaxPos : 0 < μMax := by unfold μMax; positivity
  have ηMaxPos : 0 < ηMax := by unfold ηMax; positivity
  have basisMaxPos : 0 < basisMax := by unfold basisMax; positivity
  let bound := min μMax (min ηMax (min basisMax εPrice))
  have hB : 0 < bound := lt_min μMaxPos (lt_min ηMaxPos (lt_min basisMaxPos εPricePos))
  refine ⟨bound, hB, fun eps hep hbound => ?_⟩
  have hm := hbound.trans (min_le_left μMax _)
  have hη := hbound.trans ((min_le_right μMax _).trans (min_le_left ηMax _))
  have hb := hbound.trans ((min_le_right μMax _).trans
    ((min_le_right ηMax _).trans (min_le_left basisMax _)))
  have ht := hbound.trans ((min_le_right μMax _).trans
    ((min_le_right ηMax _).trans (min_le_right basisMax _)))
  have hm' := (le_div_iff₀ (show 0 < 6 * (K + 1) by positivity)).mp hm
  have hη' := (le_div_iff₀ (show 0 < 5 * lambda by positivity)).mp hη
  have hb' := (le_div_iff₀ (show 0 < 2 * (K + 1) by positivity)).mp hb
  refine ⟨by linarith, by linarith, by linarith, ?_, εPriceOK eps hep ht⟩
  apply (div_lt_iff₀ level).mpr
  linarith [mul_pos level basis]

/-- A family of finite probe requirements admits one common positive
scale, even when the types of the individual tests vary by probe. -/
theorem uniform_small_scale {Probe : Type} [Finite Probe] (P : Probe → ℝ → Prop)
    (perProbe : ∀ p, ∃ b > 0, ∀ ε, 0 < ε → ε ≤ b → P p ε) :
    ∃ ε > 0, ∀ p, P p ε := by
  classical
  choose bound positive good using perProbe
  by_cases h : (Set.univ : Set Probe).Nonempty
  · obtain ⟨p, _, hmin⟩ := Set.exists_min_image Set.univ bound (Set.toFinite _) h
    exact ⟨bound p, positive p, fun q => good q (bound p) (positive p)
      (hmin q (Set.mem_univ _))⟩
  · exact ⟨1, zero_lt_one, fun p => False.elim (h ⟨p,Set.mem_univ _⟩)⟩

end HirschJournal.Scheduler
