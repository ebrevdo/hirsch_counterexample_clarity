import HirschJournal.AboveTangents
import HirschJournal.PacketDirections

/-!
# A common scale for every row and every tangent (§3)

The row coefficients, cap, probe bands, and window count are known before
choosing the polygon scale. The bounds below depend on these earlier choices.
Even an arbitrarily small positive coefficient of a particular input row is
covered by the minimum over its finite support.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.FixedPolygon

/-- Uniform positive scale for finitely many strict linear upper bounds.
The conclusion persists if the scale is decreased again. -/
theorem shrink_products {J : Type} [Fintype J] (weight room : J → ℝ)
    (positive : ∀ j, 0 < room j) :
    ∃ δ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ δ → ∀ j, ε * |weight j| < room j := by
  classical
  let radius j := room j / (|weight j|+1)
  let values := insert 1 (Finset.univ.image radius)
  have inhabited : values.Nonempty := Finset.insert_nonempty ..
  let δ := values.min' inhabited
  have good : 0 < δ := by
    change 0 < values.min' inhabited
    rcases Finset.mem_insert.mp (values.min'_mem inhabited) with one | v
    · rw [one]; norm_num
    · obtain ⟨j,_,eq⟩ := Finset.mem_image.mp v
      rw [← eq]
      exact div_pos (positive j) (by positivity)
  refine ⟨δ,good,?_⟩
  intro ε eps small j
  have le := values.min'_le (radius j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have e := (le_div_iff₀ (by positivity : 0 < |weight j|+1)).mp (small.trans le)
  linarith

/-- The uncorrected evaluation times run through a compact interval for each
window. This gives one bound C covering both input systems and every window. -/
theorem bound_row_values {J : Type} [Fintype J] (row : J → ℝ →ᵃ[ℝ] ℝ) (Q : ℕ) (cap : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r j, j ≤ 3*Q → ∀ w, |w| ≤ cap →
      |row r (1/2 + 4*(w-(j:ℝ)))| ≤ C := by
  let f (k : J × Fin (3*Q+1)) (w : ℝ) := |row k.1 (1/2 + 4*(w-(k.2.val:ℝ)))|
  have continuous (k : J × Fin (3*Q+1)) : Continuous (f k) :=
    ((row k.1).continuous_of_finiteDimensional.comp
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))).abs
  choose bound bounded using fun k => (isCompact_Icc (a := -cap) (b := cap)).bddAbove_image (continuous k).continuousOn
  obtain ⟨M,hM⟩ := Finite.bddAbove_range bound
  refine ⟨max 1 M,le_max_left ..,?_⟩
  intro r j hj w hw
  let k : J × Fin (3*Q+1) := (r,⟨j,by omega⟩)
  exact ((bounded k (mem_image_of_mem _ (abs_le.mp hw))).trans (hM (mem_range_self k))).trans (le_max_right ..)

/-- The finite coefficient bound used to convert a weighted target excess
into an excess of the actual chosen client. -/
theorem bound_reciprocals {I R : Type} [Fintype I] [Fintype R] (rows : R → BlockingRow I) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ r i, 0 < (rows r).coefficients i → ((rows r).coefficients i)⁻¹ ≤ B := by
  obtain ⟨B,upper⟩ := Finite.bddAbove_range (fun k : R × I => ((rows k.1).coefficients k.2)⁻¹)
  exact ⟨max 1 B,le_max_left ..,fun r i _ => (upper (mem_range_self (r,i))).trans (le_max_right ..)⟩

/-- §3. Separate the selected tangent and straddle the unit slab at one scale
for both inputs. The last inequality reserves the tolerance for every red row
appearing in a tight expansion. The red amplitude is bounded before this call. -/
theorem choose_window_scale {J : Type} [Fintype J] (slopes : J → ℝ) (Q : ℕ) (qpos : 0 < Q)
    (C redBudget η : ℝ) (positive : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ δ →
      ε ≤ 1 ∧ (∀ j, |4*ε*slopes j| ≤ 1/8) ∧ 2*ε*C < 1/8 ∧
      (23/20 : ℝ) * (2*ε*C) < 1/(80*(Q:ℝ)) ∧ ε*redBudget < η := by
  let weight : J ⊕ Fin 4 → ℝ := Sum.elim (fun j => 4*slopes j) ![1,2*C,(23/20)*(2*C),redBudget]
  let room : J ⊕ Fin 4 → ℝ := Sum.elim (fun _ => 1/8) ![1,1/8,1/(80*(Q:ℝ)),η]
  obtain ⟨δ,δpos,small⟩ := shrink_products weight room (by
    rintro (j|k)
    · norm_num [room]
    · fin_cases k <;> simp [room] <;> positivity)
  refine ⟨δ,δpos,?_⟩
  intro ε eps hε
  have step (i : J ⊕ Fin 4) : ε*weight i < room i :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) eps.le).trans_lt (small ε eps hε i)
  refine ⟨?_,?_,?_,?_,?_⟩
  · have := step (.inr 0)
    simpa [weight,room] using this.le
  · intro j
    have eq : 4*ε*slopes j = ε*(4*slopes j) := by ring
    rw [eq,abs_mul,abs_of_pos eps]
    exact (small ε eps hε (.inl j)).le
  · have b := step (.inr 1)
    change ε*(2*C) < 1/8 at b
    linarith
  · have b := step (.inr 2)
    change ε*((23/20)*(2*C)) < _ at b
    change _ < 1/(80*(Q:ℝ)) at b
    linarith
  · exact step (.inr 3)

end HirschJournal.FixedPolygon
