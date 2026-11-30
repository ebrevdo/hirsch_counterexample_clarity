import HirschJournal.FixedPolygon
import HirschJournal.ResourcePassage

/-!
# Normal equations of a resource packet

The selected resource expansion varies only through its red target
representatives when the retained scheduler coordinates move. Positive
weights also force those representatives to be supported on the retained
outer coordinate set.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.FixedPolygon

/-- The linear part of a finite sum of affine maps is the sum of their linear parts. -/
theorem affine_sum_linear {A J : Type*} [AddCommGroup A] [Module ℝ A]
    (f : J → A →ᵃ[ℝ] ℝ) (s : Finset J) :
    (∑ j ∈ s, f j).linear = ∑ j ∈ s, (f j).linear := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AffineMap.add_linear, ih]

/-- §3, support of expansions. A positive summand of a nonnegative
weighted row survives whenever the expanded row survives restriction. -/
theorem supported_positive_summand {J S : Type*} [Fintype J]
    (outer : BlockingRow S) (summand : J → S → ℝ) (weight : J → ℝ)
    (hnonneg : ∀ j s, 0 ≤ summand j s) (hweight : ∀ j, 0 ≤ weight j)
    (hcoeff : ∀ s, outer.coefficients s = ∑ j, weight j * summand j s)
    (V : Set S) (hsupport : outer.SupportedOn V)
    {j : J} (hj : 0 < weight j) :
    ∀ s, 0 < summand j s → s ∈ V := by
  intro s hs
  have hle : weight j * summand j s ≤ ∑ k, weight k * summand k s :=
    Finset.single_le_sum (f := fun k => weight k * summand k s)
      (fun k _ => mul_nonneg (hweight k) (hnonneg k s)) (Finset.mem_univ j)
  exact hsupport s (by rw [hcoeff]; exact (mul_pos hj hs).trans_le hle)

/-- §3, resource normal equation. Holding the idle clocks fixed makes
the derivative of the expansion the weighted sum of the chosen red
normals divided by the resource scale. -/
theorem resource_packet_direction {I R A X : Type*} [Fintype I]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup X] [Module ℝ X]
    (Q j : ℕ) (ε : ℝ) (row : BlockingRow I)
    {E : I ⊕ Fin 3 → Type*} (affineEntry : ∀ k, E k → A →ᵃ[ℝ] ℝ)
    (choice : ∀ k, E k) (embed : X →ₗ[ℝ] A) (normal : R → X →ₗ[ℝ] ℝ)
    (chosen : I → R)
    (hclockA : (affineEntry (.inr 0) (choice (.inr 0))).linear.comp embed = 0)
    (hclockC : (affineEntry (.inr 1) (choice (.inr 1))).linear.comp embed = 0)
    (hred : ∀ i, (affineEntry (.inl i) (choice (.inl i))).linear.comp embed =
      ε⁻¹ • normal (chosen i)) :
    (Target.resource.packetExpansion Q j ε row affineEntry choice).linear.comp embed =
      ε⁻¹ • ∑ i, row.coefficients i • normal (chosen i) := by
  rw [Target.packetExpansion, weightedExpansion, AffineMap.add_linear, AffineMap.const_linear,
    zero_add, affine_sum_linear]
  simp only [AffineMap.smul_linear]
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Fintype.sum_sum_type, Fin.sum_univ_three]
  have hzeroA : (affineEntry (.inr 0) (choice (.inr 0))).linear (embed v) = 0 :=
    congrFun (congrArg DFunLike.coe hclockA) v
  have hzeroC : (affineEntry (.inr 1) (choice (.inr 1))).linear (embed v) = 0 :=
    congrFun (congrArg DFunLike.coe hclockC) v
  have hvalue i : (affineEntry (.inl i) (choice (.inl i))).linear (embed v) =
      ε⁻¹ * normal (chosen i) v := congrFun (congrArg DFunLike.coe (hred i)) v
  simp only [Target.packetWeights, Sum.elim_inl, Sum.elim_inr,
    hzeroA, hzeroC, Minima.component_two, Target.idleWeights, mul_zero, zero_mul, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hvalue]
  ring

/-- §3, red slack lower estimate. A lower bound on the tangent and upper
bounds on the idle clock sum bound the resource minimum from below.
Every red representative has scaled slack at least that minimum. -/
theorem red_slack_lower (Q j : ℕ) (minima : Minima)
    {ε low clockCap redSlack : ℝ} (hε : 0 < ε)
    (htangent : low ≤ tangent Q j minima.horizontal)
    (habove : tangent Q j minima.horizontal ≤ minima.vertical)
    (hclock : minima.a + minima.c ≤ clockCap)
    (hred : minima.resource ≤ redSlack / ε) :
    ε * (low - clockCap) ≤ redSlack := by
  have hmin : low - clockCap ≤ minima.resource := by
    unfold Minima.vertical at habove
    linarith
  have h := (le_div_iff₀ hε).mp (hmin.trans hred)
  simpa [mul_comm] using h

/-- §3, a used red representative. Once the normalized expansion
is tight, a bound on its displacement and the chosen representative's
excess over the resource minimum gives an absolute red-slack bound.
A resource idle minimum has excess zero. A resource target entry uses
the weighted-excess estimate of the corresponding input row. -/
theorem Target.used_red_slack_bound (target : Target) {Q j : ℕ}
    (hj : 0 < j) (hindex : j ≤ 3 * Q) (minima : Minima)
    {ε low high clockCap maxShift maxExcess redSlack excess : ℝ} (hε : 0 < ε)
    (htangentLower : low ≤ tangent Q j minima.horizontal)
    (htangentUpper : tangent Q j minima.horizontal ≤ high)
    (habove : tangent Q j minima.horizontal ≤ minima.vertical)
    (hclockLower : 0 ≤ minima.a + minima.c)
    (hclockUpper : minima.a + minima.c ≤ clockCap)
    (hshift : target.displacement Q j minima ≤ maxShift)
    (hexcess : 0 ≤ excess) (hexcessBound : excess ≤ maxExcess)
    (hused : redSlack / ε = minima.resource + excess) :
    |redSlack| ≤ ε * max (clockCap - low)
      (high + (1 - target.sign * slope Q j) * maxShift + maxExcess) := by
  let denominator := 1 - target.sign * slope Q j
  have hd : 0 < denominator := target.denominator_pos hj hindex
  have hbalance : target.displacement Q j minima * denominator =
      minima.vertical - tangent Q j minima.horizontal := div_mul_cancel₀ _ hd.ne'
  have hprod := mul_le_mul_of_nonneg_right hshift hd.le
  have hu : minima.resource ≤ high + denominator * maxShift := by
    unfold Minima.vertical at hbalance
    rw [mul_comm denominator maxShift]
    linarith
  have hlower := red_slack_lower Q j minima hε htangentLower habove hclockUpper
    (show minima.resource ≤ redSlack / ε by rw [hused]; exact le_add_of_nonneg_right hexcess)
  have hupper : redSlack ≤ ε * (high + denominator * maxShift + maxExcess) := by
    rw [mul_comm ε]
    apply (div_le_iff₀ hε).mp
    rw [hused]
    exact add_le_add hu hexcessBound
  apply abs_le.mpr
  constructor
  · have h := mul_le_mul_of_nonneg_left
      (le_max_left (clockCap - low) (high + denominator * maxShift + maxExcess)) hε.le
    linarith
  · exact hupper.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le)

end HirschJournal.FixedPolygon
