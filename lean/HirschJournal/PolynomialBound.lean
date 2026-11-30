import HirschJournal.Counterexample
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# The polynomial Hirsch conjecture (§1, consequence of Theorem 1.1)

For a polynomial of degree `c`, sum the absolute values of its coefficients.
At every facet count up to `N²`, its value is at most that sum times `N^(2c)`.
Choose the scale after fixing the sum.
-/

noncomputable section

namespace HirschJournal

open Set
open scoped BigOperators

/-- §1. No real polynomial in the number of geometric facets bounds the
edge distance between vertices of all bounded convex polytopes. -/
theorem exceeds_polynomial_facet_bound (p : Polynomial ℝ) :
    ∃ (I : Type) (_ : Fintype I) (body : Set (Point I)),
      IsCompact body ∧ Convex ℝ body ∧ (body.extremePoints ℝ).Finite ∧
      convexHull ℝ (body.extremePoints ℝ) = body ∧
      (HirschNative.Halfspaces.geometricFacets body).Finite ∧
      ∃ u v : body.extremePoints ℝ, (HirschNative.edgeGraph body).Reachable u v ∧
        p.eval ((HirschNative.Halfspaces.geometricFacets body).ncard : ℝ) <
          ((HirschNative.edgeGraph body).dist u v : ℝ) := by
  let c := p.natDegree
  let coeffSum := ∑ i ∈ Finset.range (c+1), |p.coeff i|
  obtain ⟨m,hm⟩ := exists_nat_gt coeffSum
  obtain ⟨N,big,I,inst,body,compact,convex,vertices,hull,facets,size,u,v,reach,dist⟩ :=
    polynomial_hirsch_counterexample (2*c+1) (by omega) (max 1 m)
  let f := (HirschNative.Halfspaces.geometricFacets body).ncard
  have one : 1 ≤ N := (le_max_left _ _).trans big
  have hn : (1:ℝ) ≤ N := by exact_mod_cast one
  have mass : coeffSum < (N : ℝ) := hm.trans_le (by exact_mod_cast (le_max_right _ _).trans big)
  have top : (f:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast size
  have bound : p.eval (f:ℝ) ≤ coeffSum * (N:ℝ)^(2*c) := by
    rw [Polynomial.eval_eq_sum_range,pow_mul]
    unfold coeffSum
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≤ c := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact mul_le_mul (le_abs_self _) ((pow_le_pow_left₀ (by positivity) top i).trans
      (pow_le_pow_right₀ (one_le_pow₀ hn) hi')) (by positivity) (abs_nonneg _)
  refine ⟨I,inst,body,compact,convex,vertices,hull,facets,u,v,reach,?_⟩
  calc
    p.eval (f:ℝ) ≤ coeffSum*(N:ℝ)^(2*c) := bound
    _ < (N:ℝ)^(2*c+1) := by
      rw [pow_succ, mul_comm]; exact mul_lt_mul_of_pos_left mass (pow_pos (lt_of_lt_of_le zero_lt_one hn) _)
    _ ≤ (N:ℝ)^(2*c+1+1) := pow_le_pow_right₀ hn (by omega)
    _ ≤ _ := by exact_mod_cast dist

end HirschJournal
