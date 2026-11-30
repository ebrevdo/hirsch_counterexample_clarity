import HirschJournal.ModuleLocalization

/-!
# Choosing the finite scalars in §4.1 and §4.4

The curvature of the previous height is positive but small. Its
continuations define the affine price shifts at every site. At the
next height one can choose the concave baseline, perturbation, and
uniform price-test cutoff independently of the later positive scale.
-/

noncomputable section

open Set Filter

namespace HirschJournal.Scheduler.Localization

/-- Finiteness permits one concave quadratic baseline which is
strictly positive and has enough curvature for every perturbed F link. -/
theorem exists_baseline {P : Type} [Finite P] (time : P → ℝ) (distinct : Function.Injective time)
    (slab : ∀ p, time p ∈ Icc (0 : ℝ) 1) :
    ∃ g₀ curvature : ℝ, 0 < curvature ∧ (∀ p, 0 < g₀ - curvature * time p ^ 2) ∧
      ∀ p q, p ≠ q → 1 ≤ curvature * (time q - time p)^2 := by
  obtain ⟨a,ha,hgap⟩ := choose_curvature time distinct 1
  refine ⟨a + 1,a,ha,?_,hgap⟩
  intro p
  have h : time p ^ 2 ≤ 1 := by nlinarith [(slab p).1, (slab p).2, mul_nonneg (slab p).1 (sub_nonneg.mpr (slab p).2)]
  have he := mul_le_mul_of_nonneg_left h ha.le
  linarith

/-- One pair of cutoffs works for the finite family of all tests and
probes, before choosing the small common positive scale. -/
theorem exists_price_cutoffs {P T : Type} [Finite P] [Finite T]
    (time : P → ℝ) (siteShift : T → ℝ →ᵃ[ℝ] ℝ) (δ lam : ℝ) :
    ∃ K₀ > 0, lam / 4 ≤ K₀+1 ∧
      (∀ p t, siteShift t (time p) + δ < K₀) ∧
      ∃ upper ≥ 0, ∀ p t, K₀ - siteShift t (time p) - δ ≤ upper := by
  have first : ∀ᶠ K : ℝ in atTop, ∀ p t, siteShift t (time p) + δ < K := by
    apply Filter.eventually_all.mpr
    intro p
    exact Filter.eventually_all.mpr fun t => eventually_gt_atTop (siteShift t (time p) + δ)
  obtain ⟨K,hK⟩ := eventually_atTop.mp first
  let K₀ := max (max K 1) (lam/4)
  have h1 : 1 ≤ K₀ := (le_max_right K 1).trans (le_max_left _ _)
  have h2 : lam / 4 ≤ K₀ := le_max_right _ _
  refine ⟨K₀, zero_lt_one.trans_le h1, by linarith, hK K₀ ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  have last : ∀ᶠ u : ℝ in atTop, ∀ p t, K₀ - siteShift t (time p) - δ ≤ u := by
    apply Filter.eventually_all.mpr
    intro p
    exact Filter.eventually_all.mpr fun t => eventually_ge_atTop (K₀ - siteShift t (time p) - δ)
  obtain ⟨u,hu⟩ := eventually_atTop.mp last
  exact ⟨max u 0,le_max_right _ _,hu _ (le_max_left _ _)⟩

/-- The small preceding quadratic satisfies the child's allowance on
the full normalized slab and still has strictly positive curvature. -/
theorem child_quadratic_tol (eta : ℝ) (positive : 0 < eta) {x : ℝ} (inside : x ∈ Icc (0 : ℝ) 1) :
    0 < eta / 128 ∧ 0 ≤ (eta / 128) * x ^ 2 ∧ (eta / 128) * x ^ 2 ≤ (eta/16)/8 := by
  have h : x ^ 2 ≤ 1 := by nlinarith [inside.1, inside.2, mul_nonneg inside.1 (sub_nonneg.mpr inside.2)]
  refine ⟨by positivity, by positivity, ?_⟩
  have hb := mul_le_mul_of_nonneg_left h (show 0 ≤ eta / 128 by positivity)
  linarith

/-- The child shift is a nonnegative continuation at every probe of
its block plus the common small nonnegative quadratic residual. -/
theorem shift_on_own_block {n : ℕ} (blocks : Blocks n) (site : Fin n) {x M κ : ℝ}
    (here : x ∈ Icc (blocks.lower site) (blocks.upper site)) (nonnegM : 0 ≤ M) (nonnegκ : 0 ≤ κ) :
    shift blocks.knots M κ x = M * continuation blocks.knots (blocks.lower site) x + κ * x ^ 2 ∧
      0 ≤ M * continuation blocks.knots (blocks.lower site) x + κ * x ^ 2 := by
  have e := continuation_eq (blocks.same_side ⟨le_rfl,blocks.valid site⟩ here)
  rw [e]
  refine ⟨rfl, add_nonneg (mul_nonneg nonnegM ?_) (mul_nonneg nonnegκ (sq_nonneg _))⟩
  exact Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- A single slope separates every color pair in every actual leaf
episode. This uses only the finite injective list of probes in an episode. -/
theorem exists_uniform_leaf_slope {P C : Type} [Finite P] [Finite C] (positions : P → C → ℝ)
    (distinct : ∀ p, Function.Injective (positions p)) :
    ∃ slope > 0, ∀ p c d, c ≠ d → 3 < slope * |positions p c - positions p d| := by
  have eventual : ∀ᶠ slope : ℝ in atTop, ∀ p c d, c ≠ d →
      3 < slope * |positions p c - positions p d| := by
    apply Filter.eventually_all.mpr
    intro p
    apply Filter.eventually_all.mpr
    intro c
    apply Filter.eventually_all.mpr
    intro d
    by_cases h : c = d
    · exact Filter.Eventually.of_forall fun _ different => False.elim (different h)
    · have pos : 0 < |positions p c - positions p d| :=
        abs_pos.mpr (sub_ne_zero.mpr fun e => h (distinct p e))
      filter_upwards [eventually_gt_atTop (3 / |positions p c - positions p d|)] with x hx _
      exact (div_lt_iff₀ pos).mp hx
  obtain ⟨slope,h⟩ := eventually_atTop.mp eventual
  exact ⟨max 1 slope,zero_lt_one.trans_le (le_max_left _ _),h _ (le_max_right _ _)⟩

end HirschJournal.Scheduler.Localization
