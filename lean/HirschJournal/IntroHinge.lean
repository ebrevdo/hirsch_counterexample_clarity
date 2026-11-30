import HirschJournal.OneChord

/-! The elementary corner from the introduction to §1. -/

open AffineMap

namespace HirschJournal

/-- If a chord above the graph of `max 0 (x-a)` touches the corner at
an interior parameter, both endpoints are the corner. -/
theorem hinge_contact {a x₀ y₀ x₁ y₁ t : ℝ}
    (left : max 0 (x₀-a) ≤ y₀) (right : max 0 (x₁-a) ≤ y₁)
    (ht : 0 < t) (ht' : t < 1) (time : lineMap x₀ x₁ t = a)
    (touch : lineMap y₀ y₁ t = 0) : x₀ = a ∧ y₀ = 0 ∧ x₁ = a ∧ y₁ = 0 := by
  have flat := endpoint_slacks_eq_zero_of_interior ((le_max_left ..).trans left)
    ((le_max_left ..).trans right) ht ht' touch
  have rising : lineMap (y₀-(x₀-a)) (y₁-(x₁-a)) t = 0 := by
    rw [lineMap_apply_ring] at touch time ⊢
    linarith only [show (1-t)*(y₀-(x₀-a))+t*(y₁-(x₁-a)) =
      ((1-t)*y₀+t*y₁)-((1-t)*x₀+t*x₁)+a by ring,touch,time]
  have active := endpoint_slacks_eq_zero_of_interior (sub_nonneg.mpr ((le_max_right ..).trans left))
    (sub_nonneg.mpr ((le_max_right ..).trans right)) ht ht' rising
  exact ⟨by linarith [flat.1,active.1],flat.1,by linarith [flat.2,active.2],flat.2⟩

end HirschJournal
