import HirschJournal.OneChord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# The fixed tangent polygon

This file formalizes the numerical and affine parts of §3, “Reading an
earlier system from a tangent” and “Which rows can be tight?”, in
`a-self-contained-polynomial-hirsch-counterexample-journal.tex`.
The input lists and the scheduler's certificates are supplied separately.
-/

noncomputable section

open scoped BigOperators

namespace HirschJournal.FixedPolygon

variable {allowance : ℕ}

/-- The tangent to (w \mapsto w^2/(40Q)) at the integer (j). -/
def tangent (Q j : ℕ) (w : ℝ) : ℝ :=
  (2 * (j : ℝ) * w - (j : ℝ)^2) / (40 * (Q : ℝ))

/-- The tangent window (I_j=[j-1/4,j+1/4]). -/
def window (j : ℕ) : Set ℝ := Set.Icc ((j : ℝ) - 1/4) ((j : ℝ) + 1/4)

/-- §3, tangent window gap. The scaled height is the parabola height
minus the square of the distance to the tangency point. -/
theorem tangent_parabola (Q j : ℕ) (hQ : 0 < Q) (w : ℝ) :
    (40 * (Q : ℝ)) * tangent Q j w = w^2 - (w - j)^2 := by
  unfold tangent
  have hden : (40 * (Q : ℝ)) ≠ 0 := by positivity
  field_simp
  ring

/-- §3, the tangent comparison before rescaling the parabola. A point in the
near window is at distance at most `1/4` from one tangency and at least `3/4`
from the other. The squared distances differ by at least `1/2`. -/
theorem tangent_separation {w center other : ℝ} (near : |w - center| ≤ 1/4)
    (apart : 1 ≤ |center - other|) :
    1/2 ≤ (2 * center * w - center^2) - (2 * other * w - other^2) := by
  have far : (3/4 : ℝ) ≤ |w - other| := by
    have triangle := abs_sub_le center w other
    rw [abs_sub_comm center w] at triangle
    linarith
  have low := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3/4) far 2
  have high := pow_le_pow_left₀ (abs_nonneg _) near 2
  rw [sq_abs] at low high
  nlinarith

/-- §3, tangent window gap. The tangent indexed by the chosen window
exceeds every different integer tangent by at least (1/(80Q)). -/
theorem tangent_gap_on_window {Q j k : ℕ} (hQ : 0 < Q) (hjk : j ≠ k)
    {w : ℝ} (hw : w ∈ window j) :
    1 / (80 * (Q : ℝ)) ≤ tangent Q j w - tangent Q k w := by
  have hden : 0 < (40 * (Q : ℝ)) := by positivity
  have hnear : |w - (j : ℝ)| ≤ 1/4 := abs_le.mpr
    ⟨by linarith only [hw.1], by linarith only [hw.2]⟩
  have hsep : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
    rcases lt_or_gt_of_ne hjk with hj | hk
    · have h : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
      rw [abs_of_nonneg (by linarith)]
      linarith
  have gap := tangent_separation hnear hsep
  unfold tangent
  rw [← sub_div, le_div_iff₀ hden]
  have hscale : 1 / (80 * (Q : ℝ)) * (40 * (Q : ℝ)) = 1/2 := by
    field_simp
    ring
  linarith only [gap, hscale]

/-- In particular the windows for different integer tangencies are disjoint. -/
theorem windows_disjoint {Q j k : ℕ} (hQ : 0 < Q) (hjk : j ≠ k) :
    Disjoint (window j) (window k) := by
  refine Set.disjoint_left.mpr fun _ hj hk => ?_
  have hpos : 0 < 1 / (80 * (Q : ℝ)) := by positivity
  linarith [tangent_gap_on_window hQ hjk hj, tangent_gap_on_window hQ hjk.symm hk]

/-- The derivative (L'_j). -/
def slope (Q j : ℕ) : ℝ := 2 * (j : ℝ) / (40 * (Q : ℝ))

/-- The negative of the tangent's constant coefficient. -/
def interceptMagnitude (Q j : ℕ) : ℝ := (j : ℝ)^2 / (40 * (Q : ℝ))

theorem tangent_eq_slope_sub (Q j : ℕ) (w : ℝ) :
    tangent Q j w = slope Q j * w - interceptMagnitude Q j := by
  unfold tangent slope interceptMagnitude
  rw [sub_div, div_mul_eq_mul_div]

/-- The (3Q) packet slopes are positive and at most (3/20). -/
theorem slope_bounds {Q j : ℕ} (hj : 0 < j) (hindex : j ≤ 3 * Q) :
    0 < slope Q j ∧ slope Q j ≤ 3/20 := by
  have hQ : 0 < Q := by omega
  have hden : 0 < (40 * (Q : ℝ)) := by positivity
  have hcast : (j : ℝ) ≤ 3 * (Q : ℝ) := by exact_mod_cast hindex
  refine ⟨by unfold slope; positivity, ?_⟩
  unfold slope
  rw [div_le_iff₀ hden]
  linarith

/-- The target list in a packet. -/
inductive Target
  | clockA
  | clockC
  | resource

/-- The three minima before the reading. -/
structure Minima where
  a : ℝ
  c : ℝ
  resource : ℝ

def Minima.horizontal (minima : Minima) : ℝ := minima.a - minima.c

def Minima.vertical (minima : Minima) : ℝ := minima.a + minima.c + minima.resource

def Target.sign : Target → ℝ
  | .clockA => 1
  | .clockC => -1
  | .resource => 0

def Target.value (target : Target) (minima : Minima) : ℝ :=
  match target with
  | .clockA => minima.a
  | .clockC => minima.c
  | .resource => minima.resource

/-- Lower only the selected minimum by the projection displacement. -/
def Target.lower (target : Target) (minima : Minima) (u : ℝ) : Minima :=
  match target with
  | .clockA => ⟨minima.a - u, minima.c, minima.resource⟩
  | .clockC => ⟨minima.a, minima.c - u, minima.resource⟩
  | .resource => ⟨minima.a, minima.c, minima.resource - u⟩

theorem Target.lower_value (target : Target) (minima : Minima) (u : ℝ) :
    target.value (target.lower minima u) = target.value minima - u := by
  cases target <;> rfl

theorem Target.lower_horizontal (target : Target) (minima : Minima) (u : ℝ) :
    (target.lower minima u).horizontal = minima.horizontal - target.sign * u := by
  cases target <;> simp [Target.lower, Minima.horizontal, Target.sign] <;> ring

theorem Target.lower_vertical (target : Target) (minima : Minima) (u : ℝ) :
    (target.lower minima u).vertical = minima.vertical - u := by
  cases target <;> simp [Target.lower, Minima.vertical] <;> ring

def Target.displacement (target : Target) (Q j : ℕ) (minima : Minima) : ℝ :=
  (minima.vertical - tangent Q j minima.horizontal) / (1 - target.sign * slope Q j)

theorem Target.denominator_pos (target : Target) {Q j : ℕ}
    (hj : 0 < j) (hindex : j ≤ 3 * Q) : 0 < 1 - target.sign * slope Q j := by
  have hslope := slope_bounds hj hindex
  cases target <;> simp only [Target.sign] <;> linarith

/-- §3, tangent reading. Subtracting the stated displacement from the
target places the resulting two-dimensional point on the tangent. -/
theorem Target.lower_on_tangent (target : Target) {Q j : ℕ} (hj : 0 < j)
    (hindex : j ≤ 3 * Q) (minima : Minima) :
    let lowered := target.lower minima (target.displacement Q j minima)
    lowered.vertical = tangent Q j lowered.horizontal := by
  dsimp only
  rw [Target.lower_vertical, Target.lower_horizontal, tangent_eq_slope_sub]
  have hbalance : target.displacement Q j minima * (1 - target.sign * slope Q j) =
      minima.vertical - tangent Q j minima.horizontal := by
    unfold Target.displacement
    exact div_mul_cancel₀ _ (target.denominator_pos hj hindex).ne'
  rw [tangent_eq_slope_sub] at hbalance
  linear_combination -hbalance

/-- The plane equation before the choice of which minimum to eliminate. -/
theorem on_tangent_iff_plane (Q j : ℕ) (minima : Minima) :
    minima.vertical = tangent Q j minima.horizontal ↔
      (1 - slope Q j) * minima.a + (1 + slope Q j) * minima.c + minima.resource =
        -interceptMagnitude Q j := by
  rw [tangent_eq_slope_sub]
  unfold Minima.vertical Minima.horizontal
  constructor <;> intro h <;> linear_combination h

/-- The target minimum on the tangent as an affine expression of the
other two list minima. -/
def Target.idleTarget (target : Target) (Q j : ℕ) (minima : Minima) : ℝ :=
  let s := slope Q j
  let c := interceptMagnitude Q j
  match target with
  | .clockA => (-(1 + s) * minima.c - minima.resource - c) / (1 - s)
  | .clockC => (-(1 - s) * minima.a - minima.resource - c) / (1 + s)
  | .resource => -(1 - s) * minima.a - (1 + s) * minima.c - c

/-- §3, tangent reading. Target coordinates do not enter the target value
on the tangent. -/
theorem Target.lowered_value_eq_idleTarget (target : Target) {Q j : ℕ}
    (hj : 0 < j) (hindex : j ≤ 3 * Q) (minima : Minima) :
    target.value (target.lower minima (target.displacement Q j minima)) =
      target.idleTarget Q j minima := by
  have hplane := (on_tangent_iff_plane Q j _).mp (target.lower_on_tangent hj hindex minima)
  have hm : 0 < 1 - slope Q j := by linarith [(slope_bounds hj hindex).2]
  have hp : 0 < 1 + slope Q j := by linarith [(slope_bounds hj hindex).1]
  cases target
  · simp only [Target.value, Target.lower, Target.idleTarget] at hplane ⊢
    apply (eq_div_iff hm.ne').mpr
    linear_combination hplane
  · simp only [Target.value, Target.lower, Target.idleTarget] at hplane ⊢
    apply (eq_div_iff hp.ne').mpr
    linear_combination hplane
  · simp only [Target.value, Target.lower, Target.idleTarget] at hplane ⊢
    linear_combination hplane

/-- The two idle minima also determine the horizontal coordinate on the tangent. -/
theorem Target.lowered_horizontal_eq_idle (target : Target) {Q j : ℕ}
    (hj : 0 < j) (hindex : j ≤ 3 * Q) (minima : Minima) :
    (target.lower minima (target.displacement Q j minima)).horizontal =
      match target with
      | .clockA => target.idleTarget Q j minima - minima.c
      | .clockC => minima.a - target.idleTarget Q j minima
      | .resource => minima.a - minima.c := by
  have hvalue := target.lowered_value_eq_idleTarget hj hindex minima
  cases target <;> simp only [Target.value, Target.lower, Minima.horizontal] at hvalue ⊢
  · rw [hvalue]
  · rw [hvalue]

/-- The input time and fixed-time coordinates in the tangent packet reading. -/
def Target.read {ι : Type*} (target : Target) (Q j : ℕ) (minima : Minima)
    (entry : ι → ℝ) (ε : ℝ) : Point ι :=
  let lowered := target.lower minima (target.displacement Q j minima)
  (1/2 + 4 * (lowered.horizontal - (j : ℝ)), fun i => (entry i - target.value lowered) / ε)

/-- §3, equation (polygon-row). For a normalized input row, multiplying its
reading slack by the scale replaces the normalized target coordinates by
the actual entries and subtracts one copy of the projected target minimum. -/
theorem Target.read_scaled_slack {ι : Type*} [Fintype ι]
    (target : Target) (Q j : ℕ) (minima : Minima) (entry : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (row : BlockingRow ι) (hnorm : ∑ i, row.coefficients i = 1) :
    let image := target.read Q j minima entry ε
    let lowered := target.lower minima (target.displacement Q j minima)
    ε * row.slack image =
      (∑ i, row.coefficients i * entry i) - target.value lowered - ε * row.bound image.1 := by
  dsimp only
  rw [row.slack_eq_sum, mul_sub, Finset.mul_sum]
  simp only [Target.read]
  have hterm (i : ι) :
      ε * (row.coefficients i *
          ((entry i - target.value (target.lower minima (target.displacement Q j minima))) / ε)) =
        row.coefficients i *
          (entry i - target.value (target.lower minima (target.displacement Q j minima))) := by
    field_simp
  simp_rw [hterm, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hnorm, one_mul]

/-- The unshifted reading time (	heta=1/2+4(w-j)). -/
def rawTime (j : ℕ) (minima : Minima) : ℝ :=
  1/2 + 4 * (minima.horizontal - (j : ℝ))

/-- The corrected time is (	au=	heta-4sigma u). -/
theorem Target.read_time {ι : Type*} (target : Target) (Q j : ℕ)
    (minima : Minima) (entry : ι → ℝ) (ε : ℝ) :
    (target.read Q j minima entry ε).1 =
      rawTime j minima - 4 * target.sign * target.displacement Q j minima := by
  dsimp [Target.read, rawTime]
  rw [Target.lower_horizontal]
  ring

/-- If the original point is above the tangent, the projection subtracts a
nonnegative displacement from the target. -/
theorem Target.displacement_nonneg (target : Target) {Q j : ℕ}
    (hj : 0 < j) (hindex : j ≤ 3 * Q) (minima : Minima)
    (habove : tangent Q j minima.horizontal ≤ minima.vertical) :
    0 ≤ target.displacement Q j minima :=
  div_nonneg (sub_nonneg.mpr habove) (target.denominator_pos hj hindex).le

/-- §3, “Which rows can be tight?” A tight normalized input row splits
the scaled bound into a displacement term and the weighted excess of the
target entries over their minimum. -/
theorem Target.tight_row_identity {ι : Type*} [Fintype ι]
    (target : Target) (Q j : ℕ) (minima : Minima) (entry : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) (row : BlockingRow ι) (hnorm : ∑ i, row.coefficients i = 1)
    (htight : row.slack (target.read Q j minima entry ε) = 0) :
    (1 + 4 * ε * target.sign * row.bound.linear 1) * target.displacement Q j minima +
      (∑ i, row.coefficients i * (entry i - target.value minima)) =
        ε * row.bound (rawTime j minima) := by
  have hscaled := target.read_scaled_slack Q j minima entry hε row hnorm
  dsimp only at hscaled
  rw [htight, mul_zero, Target.lower_value, target.read_time] at hscaled
  have hbound :
      row.bound (rawTime j minima - 4 * target.sign * target.displacement Q j minima) =
        row.bound (rawTime j minima) -
          (4 * target.sign * target.displacement Q j minima) * row.bound.linear 1 := by
    have h := row.bound.linear_apply_vsub (rawTime j minima)
      (rawTime j minima - 4 * target.sign * target.displacement Q j minima)
    rw [vsub_eq_sub, vsub_eq_sub, sub_sub_cancel] at h
    rw [show 4 * target.sign * target.displacement Q j minima =
      (4 * target.sign * target.displacement Q j minima) • (1 : ℝ) by simp, map_smul,
        smul_eq_mul] at h
    simp only [smul_eq_mul, mul_one] at h
    linarith
  rw [hbound] at hscaled
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hnorm, one_mul]
  linear_combination -hscaled

/-- §3, “Which rows can be tight?” If the displacement coefficient is at
least (1/2), a tight row bounds the displacement by (2ε|\ell(	heta)|)
and each weighted coordinate excess by (ε|\ell(	heta)|). -/
theorem Target.tight_row_estimates {ι : Type*} [Fintype ι]
    (target : Target) (Q j : ℕ) (minima : Minima) (entry : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) (row : BlockingRow ι) (hnorm : ∑ i, row.coefficients i = 1)
    (htight : row.slack (target.read Q j minima entry ε) = 0)
    (hu : 0 ≤ target.displacement Q j minima) (hmin : ∀ i, target.value minima ≤ entry i)
    (hfactor : (1/2 : ℝ) ≤ 1 + 4 * ε * target.sign * row.bound.linear 1) :
    target.displacement Q j minima ≤ 2 * ε * |row.bound (rawTime j minima)| ∧
      ∀ i, row.coefficients i * (entry i - target.value minima) ≤
        ε * |row.bound (rawTime j minima)| := by
  have hidentity := target.tight_row_identity Q j minima entry hε row hnorm htight
  have hterm i := mul_nonneg (row.nonneg_coefficients i) (sub_nonneg.mpr (hmin i))
  have hsum : 0 ≤ ∑ i, row.coefficients i * (entry i - target.value minima) :=
    Finset.sum_nonneg fun i _ => hterm i
  have hprod := mul_le_mul_of_nonneg_right hfactor hu
  have habs := mul_le_mul_of_nonneg_left (le_abs_self (row.bound (rawTime j minima))) hε.le
  constructor
  · linarith
  · intro i
    have hle : row.coefficients i * (entry i - target.value minima) ≤
        ∑ i, row.coefficients i * (entry i - target.value minima) :=
      Finset.single_le_sum (f := fun i => row.coefficients i * (entry i - target.value minima))
        (fun i _ => hterm i) (Finset.mem_univ i)
    linarith

/-- A uniform displacement error below (1/8) makes the two reading
times at the endpoints of a selected window straddle ([0,1]). -/
theorem Target.reading_times_straddle {ι : Type*} (target : Target) (Q j : ℕ)
    (left right : Minima) (leftEntry rightEntry : ι → ℝ) (ε : ℝ)
    (hleft : left.horizontal = (j : ℝ) - 1/4)
    (hright : right.horizontal = (j : ℝ) + 1/4)
    (herrorLeft : |target.displacement Q j left| < 1/8)
    (herrorRight : |target.displacement Q j right| < 1/8) :
    (target.read Q j left leftEntry ε).1 < 0 ∧ 1 < (target.read Q j right rightEntry ε).1 := by
  have hleftBounds := abs_lt.mp herrorLeft
  have hrightBounds := abs_lt.mp herrorRight
  rw [target.read_time, target.read_time]
  simp only [rawTime, hleft, hright]
  cases target <;> simp only [Target.sign] at * <;> constructor <;> linarith

/-- The constant term in the reading time before adding four times the
projected horizontal coordinate. -/
def timeOffset (j : ℕ) : ℝ := 1/2 - 4 * (j : ℝ)

/-- The three coefficients of the list minima in an expanded row slack.
The selected target's minimum has coefficient zero. Its individual
entries retain the coefficients of the input row. -/
def Target.idleWeights (target : Target) (Q j : ℕ) (f : ℝ) : Minima :=
  let s := slope Q j
  match target with
  | .clockA => ⟨0, (1 + s + 2 * f) / (1 - s), (1 + f) / (1 - s)⟩
  | .clockC => ⟨(1 - s - 2 * f) / (1 + s), 0, (1 - f) / (1 + s)⟩
  | .resource => ⟨1 - s - f, 1 + s + f, 0⟩

/-- The constant term after eliminating the target minimum in the row
condition. Here `f` is four times the product of the scale and row slope. -/
def Target.idleOffset (target : Target) (Q j : ℕ) (f : ℝ) : ℝ :=
  (1 + target.sign * f) * interceptMagnitude Q j / (1 - target.sign * slope Q j)

/-- §3, positivity of the idle coefficients. The explicit smallness
condition `|f| ≤ 1/8` makes the two coefficients of the idle lists
strictly positive in all three targets. -/
theorem Target.idleWeights_pos (target : Target) {Q j : ℕ} (hj : 0 < j)
    (hindex : j ≤ 3 * Q) {f : ℝ} (hf : |f| ≤ 1/8) :
    let w := target.idleWeights Q j f
    match target with
    | .clockA => 0 < w.c ∧ 0 < w.resource
    | .clockC => 0 < w.a ∧ 0 < w.resource
    | .resource => 0 < w.a ∧ 0 < w.c := by
  have hs := slope_bounds hj hindex
  have hf' := abs_le.mp hf
  have hm : 0 < 1 - slope Q j := by linarith [hs.2]
  have hp : 0 < 1 + slope Q j := by linarith [hs.1]
  cases target <;> simp only [Target.idleWeights]
  · exact ⟨div_pos (by linarith [hs.1, hf'.1]) hm, div_pos (by linarith [hf'.1]) hm⟩
  · exact ⟨div_pos (by linarith [hs.2, hf'.2]) hp, div_pos (by linarith [hf'.2]) hp⟩
  · exact ⟨by linarith [hs.2, hf'.2], by linarith [hs.1, hf'.1]⟩

private theorem linear_real_apply (f : ℝ →ₗ[ℝ] ℝ) (x : ℝ) : f x = x * f 1 := by
  calc
    f x = f (x • (1 : ℝ)) := by simp [smul_eq_mul]
    _ = x * f 1 := by rw [map_smul, smul_eq_mul]

private theorem affine_real_apply_add (f : ℝ →ᵃ[ℝ] ℝ) (x y : ℝ) :
    f (x + y) = f x + y * f.linear 1 := by
  have h := f.map_vadd x y
  rw [vadd_eq_add, linear_real_apply, vadd_eq_add] at h
  simpa [add_comm] using h

/-- §3, equation (polygon-row) in expanded form. The scaled slack is a
weighted sum of individual target entries and the two idle minima plus
an affine offset. Together with `idleWeights_pos`, this supplies the
nonnegative weights needed for independent minimization of representatives. -/
theorem Target.read_scaled_slack_idle {ι : Type*} [Fintype ι]
    (target : Target) {Q j : ℕ} (hj : 0 < j) (hindex : j ≤ 3 * Q)
    (minima : Minima) (entry : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (row : BlockingRow ι) (hnorm : ∑ i, row.coefficients i = 1) :
    let f := 4 * ε * row.bound.linear 1
    let weight := target.idleWeights Q j f
    ε * row.slack (target.read Q j minima entry ε) =
      (∑ i, row.coefficients i * entry i) +
        weight.a * minima.a + weight.c * minima.c + weight.resource * minima.resource +
        target.idleOffset Q j f - ε * row.bound (timeOffset j) := by
  dsimp only
  rw [target.read_scaled_slack Q j minima entry hε row hnorm,
    target.lowered_value_eq_idleTarget hj hindex minima]
  have ht :
      (target.read Q j minima entry ε).1 =
        timeOffset j + 4 * (target.lower minima (target.displacement Q j minima)).horizontal := by
    unfold Target.read timeOffset
    ring
  rw [ht, affine_real_apply_add, target.lowered_horizontal_eq_idle hj hindex minima]
  have hm : (1 - slope Q j) ≠ 0 := by linarith [(slope_bounds hj hindex).2]
  have hp : (1 + slope Q j) ≠ 0 := by linarith [(slope_bounds hj hindex).1]
  cases target <;> simp only [Target.idleTarget, Target.idleWeights, Target.idleOffset, Target.sign,
    neg_one_mul, one_mul, sub_neg_eq_add]
  · field_simp
    ring
  · field_simp
    ring
  · ring

/-- §3, “Which rows can be tight?” For the fixed color, an input row of an
unselected tangent cannot be tight inside the chosen window when the scale
is small compared with the tangent gap. The uniform bound (C) on the
unselected row's value is supplied at the uncorrected reading time. -/
theorem Target.other_window_not_tight {ι : Type*} [Fintype ι] (target : Target)
    {Q j k : ℕ} (hQ : 0 < Q) (hjk : j ≠ k) (hk : 0 < k) (hkmax : k ≤ 3 * Q)
    (minima : Minima) (hw : minima.horizontal ∈ window j)
    (habove : tangent Q j minima.horizontal ≤ minima.vertical)
    (entry : ι → ℝ) (hmin : ∀ i, target.value minima ≤ entry i)
    {ε C : ℝ} (hε : 0 < ε) (row : BlockingRow ι) (hnorm : ∑ i, row.coefficients i = 1)
    (hbound : |row.bound (rawTime k minima)| ≤ C)
    (hscale : (23/20 : ℝ) * (2 * ε * C) < 1 / (80 * (Q : ℝ)))
    (hfactor : (1/2 : ℝ) ≤ 1 + 4 * ε * target.sign * row.bound.linear 1) :
    row.slack (target.read Q k minima entry ε) ≠ 0 := by
  intro htight
  have hgap := tangent_gap_on_window hQ hjk hw
  have hpos : 0 < 1 / (80 * (Q : ℝ)) := by positivity
  have hvertical : tangent Q k minima.horizontal ≤ minima.vertical := by linarith
  have hu := target.displacement_nonneg hk hkmax minima hvertical
  have huBound := (target.tight_row_estimates Q k minima entry hε row hnorm htight hu hmin hfactor).1
  have hd := target.denominator_pos hk hkmax
  have hcoef : 1 - target.sign * slope Q k ≤ 23/20 := by
    have hr := slope_bounds hk hkmax
    cases target <;> simp only [Target.sign] <;> linarith
  have hmul : target.displacement Q k minima * (1 - target.sign * slope Q k) =
      minima.vertical - tangent Q k minima.horizontal := by
    unfold Target.displacement
    exact div_mul_cancel₀ _ hd.ne'
  have hdisp : target.displacement Q k minima ≤ 2 * ε * C :=
    huBound.trans (mul_le_mul_of_nonneg_left hbound (by positivity))
  have hprod := (mul_le_mul_of_nonneg_left hcoef hu).trans
    (mul_le_mul_of_nonneg_right hdisp (by norm_num : (0 : ℝ) ≤ 23/20))
  linarith

/-- The three list minima in the order clock A, clock C, resource. -/
def Minima.component (minima : Minima) (i : Fin 3) : ℝ :=
  Fin.cases minima.a (Fin.cases minima.c (fun _ => minima.resource)) i

@[simp] theorem Minima.component_zero (minima : Minima) : minima.component 0 = minima.a := rfl
@[simp] theorem Minima.component_one (minima : Minima) : minima.component 1 = minima.c := rfl
@[simp] theorem Minima.component_two (minima : Minima) : minima.component 2 = minima.resource := rfl

private theorem Target.idleWeights_component_nonneg (target : Target) {Q j : ℕ} (hj : 0 < j)
    (hindex : j ≤ 3 * Q) {f : ℝ} (hf : |f| ≤ 1/8) (i : Fin 3) :
    0 ≤ (target.idleWeights Q j f).component i := by
  have hpos := target.idleWeights_pos hj hindex hf
  cases target <;> fin_cases i <;> simp [Target.idleWeights] at hpos ⊢ <;>
    first | exact hpos.1.le | exact hpos.2.le

/-- One affine choice per target entry and one per idle minimum. The
coefficient on the selected target's list minimum is zero. A nested
resource minimum can use a list whose choices are pairs of a client
and a representative. -/
def Target.packetWeights {ι : Type*} (target : Target) (Q j : ℕ) (ε : ℝ)
    (row : BlockingRow ι) : ι ⊕ Fin 3 → ℝ :=
  Sum.elim row.coefficients (target.idleWeights Q j (4 * ε * row.bound.linear 1)).component

/-- The affine map of one imposed polygon-row expansion, labeled by its
independent representative choices. -/
def Target.packetExpansion {ι A : Type*} [Fintype ι] [AddCommGroup A] [Module ℝ A]
    (target : Target) (Q j : ℕ) (ε : ℝ) (row : BlockingRow ι)
    {E : ι ⊕ Fin 3 → Type*} (affineEntry : ∀ i, E i → A →ᵃ[ℝ] ℝ)
    (chooseEntry : ∀ i, E i) : A →ᵃ[ℝ] ℝ :=
  weightedExpansion (target.packetWeights Q j ε row) affineEntry
    (AffineMap.const ℝ A (target.idleOffset Q j (4 * ε * row.bound.linear 1) -
      ε * row.bound (timeOffset j))) chooseEntry

/-- §3. All coefficients of an installed packet are nonnegative for the chosen scale. -/
theorem Target.packetWeights_nonneg {ι : Type*} (target : Target)
    {Q j : ℕ} (hj : 0 < j) (hindex : j ≤ 3 * Q) (ε : ℝ) (row : BlockingRow ι)
    (hsmall : |4 * ε * row.bound.linear 1| ≤ 1/8) (i : ι ⊕ Fin 3) :
    0 ≤ target.packetWeights Q j ε row i := by
  cases i with
  | inl j => exact row.nonneg_coefficients j
  | inr i => exact target.idleWeights_component_nonneg hj hindex hsmall i

private theorem Target.packet_scaled_slack {ι : Type*} [Fintype ι]
    (target : Target) {Q j : ℕ} (hj : 0 < j) (hindex : j ≤ 3 * Q)
    (minima : Minima) (targetEntry : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (row : BlockingRow ι) (hnorm : ∑ i, row.coefficients i = 1) :
    ε * row.slack (target.read Q j minima targetEntry ε) =
      (target.idleOffset Q j (4 * ε * row.bound.linear 1) - ε * row.bound (timeOffset j)) +
        ∑ i, target.packetWeights Q j ε row i * Sum.elim targetEntry minima.component i := by
  rw [target.read_scaled_slack_idle hj hindex minima targetEntry hε row hnorm,
    Fintype.sum_sum_type, Fin.sum_univ_three]
  simp [Target.packetWeights]
  ring

/-- §3, equation (polygon-row). For actual packet coordinates and affine
representatives, the scaled slack at the reading is exactly the minimum
slack of the imposed affine expansions. Each supplied minimum must be
attained by a representative. -/
theorem Target.packet_expansion_least {ι A : Type*} [Fintype ι] [AddCommGroup A] [Module ℝ A]
    (target : Target) {Q j : ℕ} (hj : 0 < j) (hindex : j ≤ 3 * Q)
    (p : A) (minima : Minima) (targetEntry : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (row : BlockingRow ι) (hnorm : ∑ i, row.coefficients i = 1)
    (hsmall : |4 * ε * row.bound.linear 1| ≤ 1/8)
    {E : ι ⊕ Fin 3 → Type*} (affineEntry : ∀ i, E i → A →ᵃ[ℝ] ℝ)
    (hmin : ∀ i, IsLeast (Set.range fun e : E i => affineEntry i e p)
      (Sum.elim targetEntry minima.component i)) :
    IsLeast (Set.range fun chooseEntry => target.packetExpansion Q j ε row affineEntry chooseEntry p)
      (ε * row.slack (target.read Q j minima targetEntry ε)) := by
  unfold Target.packetExpansion
  rw [target.packet_scaled_slack hj hindex minima targetEntry hε row hnorm]
  exact weightedExpansion_least (target.packetWeights Q j ε row)
    (target.packetWeights_nonneg hj hindex ε row hsmall) affineEntry
    (AffineMap.const ℝ A (target.idleOffset Q j (4 * ε * row.bound.linear 1) -
      ε * row.bound (timeOffset j))) p (Sum.elim targetEntry minima.component) hmin

/-- §3, equation (polygon-row). At a feasible reading, a tight expansion
forces the input row to be tight and every positively weighted choice to
attain its respective minimum. -/
theorem Target.tight_packet_expansion {ι A : Type*} [Fintype ι] [AddCommGroup A] [Module ℝ A]
    (target : Target) {Q j : ℕ} (hj : 0 < j) (hindex : j ≤ 3 * Q)
    (p : A) (minima : Minima) (targetEntry : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (row : BlockingRow ι) (hnorm : ∑ i, row.coefficients i = 1)
    (hsmall : |4 * ε * row.bound.linear 1| ≤ 1/8)
    {E : ι ⊕ Fin 3 → Type*} (affineEntry : ∀ i, E i → A →ᵃ[ℝ] ℝ)
    (hmin : ∀ i, IsLeast (Set.range fun e : E i => affineEntry i e p)
      (Sum.elim targetEntry minima.component i))
    (hfeas : 0 ≤ row.slack (target.read Q j minima targetEntry ε))
    (choice : ∀ i, E i)
    (htight : target.packetExpansion Q j ε row affineEntry choice p = 0) :
    row.slack (target.read Q j minima targetEntry ε) = 0 ∧
      ∀ i, 0 < target.packetWeights Q j ε row i →
        affineEntry i (choice i) p = Sum.elim targetEntry minima.component i := by
  let weight := target.packetWeights Q j ε row
  let entryExcess i := affineEntry i (choice i) p - Sum.elim targetEntry minima.component i
  have hdecomp :
      target.packetExpansion Q j ε row affineEntry choice p =
        ε * row.slack (target.read Q j minima targetEntry ε) + ∑ i, weight i * entryExcess i := by
    rw [target.packet_scaled_slack hj hindex minima targetEntry hε row hnorm]
    unfold Target.packetExpansion
    rw [weightedExpansion_apply]
    simp only [AffineMap.const_apply, weight, entryExcess, mul_sub, Finset.sum_sub_distrib]
    ring
  have hnonneg i : 0 ≤ weight i * entryExcess i :=
    mul_nonneg (target.packetWeights_nonneg hj hindex ε row hsmall i)
      (sub_nonneg.mpr ((hmin i).2 ⟨choice i, rfl⟩))
  have hsum : 0 ≤ ∑ i, weight i * entryExcess i := Finset.sum_nonneg fun i _ => hnonneg i
  have hscaled : 0 ≤ ε * row.slack (target.read Q j minima targetEntry ε) := mul_nonneg hε.le hfeas
  rw [htight] at hdecomp
  have hzero : ε * row.slack (target.read Q j minima targetEntry ε) = 0 := by linarith
  refine ⟨(mul_eq_zero.mp hzero).resolve_left hε.ne', fun i hi => ?_⟩
  have hterm : weight i * entryExcess i ≤ ∑ k, weight k * entryExcess k :=
    Finset.single_le_sum (f := fun i => weight i * entryExcess i)
      (fun i _ => hnonneg i) (Finset.mem_univ i)
  have htermZero : weight i * entryExcess i = 0 := by linarith [hnonneg i]
  exact sub_eq_zero.mp ((mul_eq_zero.mp htermZero).resolve_left hi.ne')

/-- §3, “One inner piece per outer piece.” A certifying set at the reading
of the outer midpoint certifies the chord of the two endpoint readings
of a fixed polygon packet. All rows expanded from that packet must be
feasible at the endpoints. The affine entries and their attained minima
are supplied on the outer segment. -/
theorem Target.certifies_packet_chord {ι Γ : Type u} {R A : Type*} {h : ℕ}
    [Fintype ι] [AddCommGroup A] [Module ℝ A] (target : Target)
    {Q j : ℕ} (hj : 0 < j) (hindex : j ≤ 3 * Q)
    {roots : List (Request ι Γ h)} {rows : R → BlockingRow ι}
    (U : Set ι) [Fintype U] {p q : A} (minima : A → Minima) (targetEntry : A → ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hnorm : ∀ r, ∑ i, (rows r).coefficients i = 1)
    (hsmall : ∀ r, |4 * ε * (rows r).bound.linear 1| ≤ 1/8)
    {E : R → ι ⊕ Fin 3 → Type*} (affineEntry : ∀ r i, E r i → A →ᵃ[ℝ] ℝ)
    (hmin : ∀ r (s : ℝ), s ∈ Set.Icc 0 1 → ∀ i,
      IsLeast (Set.range fun e : E r i => affineEntry r i e (AffineMap.lineMap p q s))
        (Sum.elim (targetEntry (AffineMap.lineMap p q s))
          (minima (AffineMap.lineMap p q s)).component i))
    (houter : ∀ r choice, 0 ≤ target.packetExpansion Q j ε (rows r) (affineEntry r) choice p ∧
      0 ≤ target.packetExpansion Q j ε (rows r) (affineEntry r) choice q)
    (hmid : CertifiesAt allowance roots rows U
      (target.read Q j (minima (AffineMap.lineMap p q (1/2 : ℝ)))
        (targetEntry (AffineMap.lineMap p q (1/2 : ℝ))) ε))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    CertifiesAt allowance roots rows U
      (AffineMap.lineMap (target.read Q j (minima p) (targetEntry p) ε)
        (target.read Q j (minima q) (targetEntry q) ε) t) := by
  let read (a : A) := target.read Q j (minima a) (targetEntry a) ε
  let expansions r := Set.range (target.packetExpansion Q j ε (rows r) (affineEntry r))
  apply certifies_chord_of_least_slack U read hε expansions _ _ hmid ht
  · intro r s hs
    change IsLeast (_ '' Set.range (target.packetExpansion Q j ε (rows r) (affineEntry r))) _
    rw [← Set.range_comp']
    exact target.packet_expansion_least hj hindex (AffineMap.lineMap p q s) _ _ hε
      (rows r) (hnorm r) (hsmall r) (affineEntry r) (hmin r s hs)
  · rintro r _ ⟨choice, rfl⟩
    exact houter r choice

/-- §3, “Extracting the passages.” The wider interval that contains the
three consecutive windows used in the passage indexed by `i`. -/
def triple (i : ℕ) : Set ℝ :=
  Set.Icc (3 * (i : ℝ) + 3/4) (3 * (i : ℝ) + 13/4)

theorem window_subset_triple (i : ℕ) (position : Fin 3) :
    window (3 * i + position.val + 1) ⊆ triple i := by
  intro w hw
  have hbottom : 0 ≤ (position.val : ℝ) := by positivity
  have htop : (position.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ position.isLt
  obtain ⟨hl, hr⟩ := hw
  push_cast at hl hr
  exact ⟨by linarith, by linarith⟩

/-- §3, “Extracting the passages.” Distinct triples are ordered with a
strict gap, so passage trimming can charge disjoint parameter interiors. -/
theorem triple_far_lt_near {i k : ℕ} (hik : i < k) :
    3 * (i : ℝ) + 13/4 < 3 * (k : ℝ) + 3/4 := by
  have h : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hik
  linarith

/-- §3, “Extracting the passages.” The physical time range of one triple
either fits in a single phase or contains a complete early or late overlap.
Passing across a prescribed interval inside that overlap then supports
the physical-input branch of the crossing choice. -/
theorem phase_or_overlap (probe width lo hi : ℝ) :
    Set.Icc lo hi ⊆ Set.Iic (probe - width) ∨
      Set.Icc lo hi ⊆ Set.Ici (probe + width) ∨
      Set.Icc lo hi ⊆ Set.Icc (probe - 3 * width) (probe + 3 * width) ∨
      Set.Icc (probe - 3 * width) (probe - width) ⊆ Set.Icc lo hi ∨
      Set.Icc (probe + width) (probe + 3 * width) ⊆ Set.Icc lo hi := by
  by_cases hearly : hi ≤ probe - width
  · exact Or.inl fun _ hx => hx.2.trans hearly
  by_cases hlate : probe + width ≤ lo
  · exact Or.inr (Or.inl fun _ hx => hlate.trans hx.1)
  by_cases hlow : lo ≤ probe - 3 * width
  · exact Or.inr (Or.inr (Or.inr (Or.inl fun _ hx =>
      ⟨hlow.trans hx.1, hx.2.trans (le_of_not_ge hearly)⟩)))
  by_cases hhigh : hi ≤ probe + 3 * width
  · exact Or.inr (Or.inr (Or.inl fun _ hx => ⟨(le_of_not_ge hlow).trans hx.1, hx.2.trans hhigh⟩))
  exact Or.inr (Or.inr (Or.inr (Or.inr fun _ hx =>
    ⟨(le_of_not_ge hlate).trans hx.1, hx.2.trans (le_of_not_ge hhigh)⟩)))

end HirschJournal.FixedPolygon
