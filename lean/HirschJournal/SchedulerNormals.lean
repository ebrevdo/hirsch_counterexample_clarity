import HirschJournal.ModuleShift
import HirschJournal.SliceCompiler

/-!
# Physical coefficients for the compiled rows

This connects the local linear maps to the nonnegative coefficient
vectors used by the affine installer and the transverse System.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler

variable {I : Type} [Fintype I]

def coefficient (normal : (I → ℝ) →ₗ[ℝ] ℝ) (i : I) : ℝ :=
  normal (Pi.basisFun ℝ I i)

theorem evaluate_coefficient (normal : (I → ℝ) →ₗ[ℝ] ℝ) (y : I → ℝ) :
    Localization.evaluate (coefficient normal) y = normal y := by
  conv_rhs => rw [← (Pi.basisFun ℝ I).sum_repr y]
  simp only [Localization.evaluate, coefficient, map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem coefficient_nonnegative (normal : (I → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ y, 0 ≤ y → 0 ≤ normal y) (i : I) : 0 ≤ coefficient normal i := by
  classical
  apply h
  intro j
  simp [Pi.basisFun_apply, Pi.single_apply]
  split <;> norm_num

theorem coefficient_used_of_pos (normal : (I → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ y, 0 ≤ y → 0 ≤ normal y)
    {v : I → ℝ} (hv : 0 < normal v) : ∃ i, 0 < coefficient normal i := by
  by_contra! hzero
  have hz i := le_antisymm (hzero i) (coefficient_nonnegative normal h i)
  rw [← evaluate_coefficient] at hv
  simp [Localization.evaluate, hz] at hv

namespace ModuleData

variable {L C D K T S B : Type} [Fintype L]
variable (data : ModuleData L C D K T S B)

/-- Every actual row normal is nonnegative in the physical coordinates. -/
theorem normal_nonnegative
    (eps : 0 ≤ data.ε) (test : ∀ t i, 0 ≤ data.testWeight t i)
    (signal : ∀ t i, 0 ≤ data.signalWeight t i)
    (outputs : ∀ k c y, 0 ≤ y → 0 ≤ data.output k c y)
    (children : ∀ r y, 0 ≤ y → 0 ≤ data.childNormal r y)
    (r : Row L C K T S B) (v : Space L C D) (hv : 0 ≤ v) :
    0 ≤ data.normal r v := by
  have hw i : 0 ≤ W i v := hv (wCoord i)
  have hp i : 0 ≤ P i v := add_nonneg (hw i) (hv (pCoord i))
  have hf i c : 0 ≤ F i c v := add_nonneg (hw i) (hv (fCoord i c))
  have hg i c : 0 ≤ G i c v := add_nonneg (mul_nonneg (by norm_num) (hp i)) (hv (gCoord i c))
  have hch : 0 ≤ childProjection v := fun j => hv (childCoord j)
  have hy k c : 0 ≤ data.propagated k c v :=
    add_nonneg (hp (data.attach k)) (mul_nonneg eps (outputs k c _ hch))
  cases r with
  | wFloor i => exact hw i
  | pFloor i => exact hp i
  | pLink i => exact hv (pCoord i)
  | fLink i c => exact hv (fCoord i c)
  | gLink i c => exact hv (gCoord i c)
  | fFloor i c => exact hf i c
  | gFloor i c => exact hg i c
  | yFloor k c => exact hy k c
  | fPair i p => exact add_nonneg (hf i p.val.1) (hf i p.val.2)
  | gPair i p => exact add_nonneg (hg i p.val.1) (hg i p.val.2)
  | yPair k p => exact add_nonneg (hy k p.val.1) (hy k p.val.2)
  | price t =>
    simp only [normal, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (test t i) (hp i)
  | signal t =>
    simp only [normal, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (signal t i) (hw i)
  | child r => exact children r _ hch

/-- The exact supporting-coordinate test agrees with the coefficient
predicate used by the longitudinal system. -/
theorem retained_iff_coefficients [Fintype C] [Fintype D]
    {U : Set (Coord L C D)} (r : Row L C K T S B)
    (hn : ∀ v, 0 ≤ v → 0 ≤ data.normal r v) :
    data.Retained U r ↔ Localization.supports (coefficient (data.normal r)) U := by
  classical
  constructor
  · intro h i hi
    by_contra hnot
    have hz : ∀ j ∈ U, Pi.basisFun ℝ (Coord L C D) i j = 0 := by
      intro j hj
      have hij : i ≠ j := fun he => hnot (he.symm ▸ hj)
      simp [Pi.basisFun_apply, hij]
    exact hi.ne' (h _ hz)
  · intro h v hv
    have he := Localization.evaluate_congr_on_support
      (coefficient_nonnegative _ hn) h (q := 0) hv
    simpa only [evaluate_coefficient, map_zero] using he

end ModuleData

end HirschJournal.Scheduler
