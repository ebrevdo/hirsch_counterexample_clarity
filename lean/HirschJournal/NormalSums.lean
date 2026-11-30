import HirschJournal.RedNormal

/-!
# Summing the supported row normals in a probe slice (§3)

A linear combination can be restricted to retained coordinates before its
terms are collected. When a positive coefficient refers to a supported red
row, its label can be inserted into the finite list of retained probe rows.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Coordinate

variable {I J K : Type} [Fintype K]

theorem normal_combination (e : I ↪ J) (U : Set J) [Fintype U] [Fintype (e ⁻¹' U)]
    (out : BlockingRow J) (a : K → ℝ) (row : K → BlockingRow I)
    (coeff : ∀ i, out.coefficients (e i) = ∑ k, a k * (row k).coefficients i) :
    (out.normalOn U).comp (extend (retained e U)) =
      ∑ k, a k • (row k).normalOn (e ⁻¹' U) := by
  rw [retained_normal]
  ext v
  simp only [BlockingRow.normalOn, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,coeff,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem normal_single (e : I ↪ J) (U : Set J) [Fintype U] [Fintype (e ⁻¹' U)]
    (out : BlockingRow J) (row : BlockingRow I) (coeff : ∀ i, out.coefficients (e i) = row.coefficients i) :
    (out.normalOn U).comp (extend (retained e U)) = row.normalOn (e ⁻¹' U) := by
  rw [retained_normal]
  simp only [BlockingRow.normalOn,coeff]

/-- Only the terms with positive weight contribute. -/
theorem positive_smul_sum {M : Type} [AddCommMonoid M] [Module ℝ M] (weight : K → ℝ)
    (ge : ∀ k, 0 ≤ weight k) (f : K → M) :
    (∑ k : {k // 0 < weight k}, weight k.val • f k.val) = ∑ k, weight k • f k := by
  classical
  let s := Finset.univ.filter (fun k => 0 < weight k)
  refine (Finset.sum_subtype s (fun k => by simp [s]) (fun k => weight k • f k)).symm.trans ?_
  exact Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => by
    have zero := le_antisymm (le_of_not_gt (fun h => hk (by simpa [s] using h))) (ge k)
    simp [zero])

/-- When labels are inserted into a larger row list, zero extension gives
their weights in that list and preserves the evaluated linear combination. -/
theorem extended_smul_sum {R X : Type} [Fintype R] [AddCommGroup X] [Module ℝ X] (idx : K ↪ R)
    (a : K → ℝ) (normal : R → X →ₗ[ℝ] ℝ) :
    (∑ r, extend idx a r • normal r) = ∑ k, a k • normal (idx k) := by
  ext v
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  simpa only [mul_comm] using sum_extend idx (fun r => normal r v) a

end HirschJournal.Coordinate
