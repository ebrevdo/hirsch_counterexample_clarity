import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic

/-!
# Appendix A.1–A.4. Integer powers for the gate parameters

Taking the common base to be a large power of two lets all cutoffs,
including the screening thresholds, use integer exponents. This gives
explicit estimates uniform in the index of a merger round.
-/

noncomputable section

namespace HirschJournal.GateParameters

variable (C : ℕ)

def cutSize := 4*C

def divisor := 3^(2*cutSize C)

/-- Number of rounds. It is a fixed multiple of `C`. -/
def rounds := C * (12 * (divisor C + 1))

def widthExponent := 3*C*rounds C*divisor C

def qExponent := 3*rounds C*rounds C*divisor C

def thinningExponent := 3*rounds C*divisor C

def targetExponent (i : ℕ) := (rounds C * rounds C - 3*C*i)*divisor C

def mergedExponent (i : ℕ) := targetExponent C (i-1) - widthExponent C

def currentExponent (i : ℕ) := qExponent C + thinningExponent C*(i-1)

def screenExponent (i j : ℕ) :=
  (rounds C * rounds C - 3*C*(i-1) - 3*C*rounds C) * 3^(2*cutSize C-j)

/-- Budgets at the successive rounds, with the initial one-site budget 4. -/
def budget : ℕ → ℕ
  | 0 => 4
  | i+1 => budget i + 3 + 2*cutSize C*(budget i+6) + 13

def width (B : ℕ) := B ^ widthExponent C

def q (B : ℕ) := B ^ qExponent C

def turnBound (B : ℕ) := (budget C (rounds C - 1) + 9) * q C B ^ C

def target {C : ℕ} (z : ℝ) (i : ℕ) := z ^ targetExponent C i

def merged {C : ℕ} (z : ℝ) (i : ℕ) := z ^ mergedExponent C i

def current {C : ℕ} (z : ℝ) (i : ℕ) := z ^ currentExponent C i

def thinning {C : ℕ} (z : ℝ) := z ^ thinningExponent C

def alpha {C : ℕ} (z : ℝ) (i j : ℕ) := z ^ screenExponent C i j

private theorem divisor_pos : 0 < divisor C := by unfold divisor; positivity

private theorem rounds_pos (positive : 0 < C) : 0 < rounds C := by unfold rounds; positivity

/-- `q^C = a^h` with `q` and `a` integral powers of the same base. -/
theorem sites (B : ℕ) : q C B ^ C = width C B ^ rounds C := by
  simp only [q,width,← pow_mul,qExponent,widthExponent]
  congr 1
  ring

private theorem strong_rounds (positive : 0 < C) (i : ℕ) (round : i ≤ rounds C) :
    2 * widthExponent C + 1 ≤ rounds C * rounds C - 3*C*i - 3*C*rounds C := by
  let H := rounds C
  let D := divisor C
  have hp : 0 < H := rounds_pos C positive
  have his : 3*C*i ≤ 3*C*H := Nat.mul_le_mul_left _ round
  have hmul : H*H = 4*(3*C*H*D)+4*(3*C*H) := by
    nth_rewrite 1 [show H = 12*C*(D+1) by simp only [H,D,rounds]; ring]
    ring
  change 2*(3*C*H*D)+1 ≤ H*H - 3*C*i - 3*C*H
  rw [hmul]
  have help : 1 ≤ 3*C*H := Nat.succ_le_of_lt (by positivity)
  omega

/-- Every screen is small enough to absorb a factor `a²`, with at least
one integer power of slack. -/
theorem screening_slack (positive : 0 < C) {i : ℕ} (round : i ≤ rounds C) :
    2 * widthExponent C + 1 ≤ screenExponent C i (2*cutSize C) := by
  simp only [screenExponent,Nat.sub_self,pow_zero,mul_one]
  exact strong_rounds C positive (i-1) ((Nat.sub_le ..).trans round)

/-- The exponent choice gives the exact cube relation between successive
thresholds. -/
theorem screening_cube (z : ℝ) {i j : ℕ} (below : j < 2*cutSize C) :
    alpha (C:=C) z i j = (alpha (C:=C) z i (j+1))^3 := by
  unfold alpha screenExponent
  rw [← pow_mul]
  congr 1
  have shift : 2*cutSize C-j = (2*cutSize C-(j+1))+1 := by omega
  rw [shift,pow_succ,← mul_assoc]

/-- `U=a*t_(i−1)`, keeping `U` a single power of the reciprocal base. -/
theorem merged_times_width (positive : 0 < C) {i : ℕ} (round : i ≤ rounds C) :
    mergedExponent C i + widthExponent C = targetExponent C (i-1) := by
  unfold mergedExponent
  apply Nat.sub_add_cancel
  have h := strong_rounds C positive (i-1) ((Nat.sub_le ..).trans round)
  let H := rounds C
  let D := divisor C
  change 3*C*H*D ≤ (H*H-3*C*(i-1))*D
  exact Nat.mul_le_mul_right D (by change 2*widthExponent C+1 ≤ H*H-3*C*(i-1)-3*C*H at h; omega)

/-- Adjacent target probabilities differ by a strictly positive number
of powers of the common reciprocal base. -/
theorem target_step (positive : 0 < C) {i : ℕ} (iPos : 0 < i) (round : i ≤ rounds C) :
    targetExponent C (i-1) = targetExponent C i + 3*C*divisor C := by
  have h := strong_rounds C positive i round
  unfold targetExponent
  rw [← Nat.add_mul]
  congr 1
  have e : 3*C*i = 3*C*(i-1) + 3*C := by
    nth_rewrite 1 [show i = (i-1)+1 by omega]
    rw [Nat.mul_add,Nat.mul_one]
  rw [e]
  omega

/-- `ζ^K=a⁻⁴` with the chosen `K`. -/
theorem thinning_four : thinningExponent C * cutSize C = 4 * widthExponent C := by
  unfold thinningExponent cutSize widthExponent
  ring

private theorem width_exp_pos (positive : 0 < C) : 0 < widthExponent C := by
  unfold widthExponent
  have hr := rounds_pos C positive
  have hd := divisor_pos C
  positivity

/-- Thinning the `K` selected ranks absorbs the full factor between a
merged block and the next target, with an additional power of slack. -/
theorem thinning_slack (positive : 0 < C) {i : ℕ} (iPos : 0 < i) (round : i ≤ rounds C) :
    targetExponent C i + 1 ≤ mergedExponent C i + thinningExponent C*cutSize C := by
  have a := merged_times_width C positive round
  have b := target_step C positive iPos round
  have c := width_exp_pos C positive
  rw [thinning_four]
  omega

/-- The one private rank at a spine site, even after summing across all
children, supplies a power of slack relative to the coverage target. -/
theorem rank_slack (positive : 0 < C) (i : ℕ) :
    targetExponent C i + widthExponent C + 1 ≤ currentExponent C i := by
  let H := rounds C
  let D := divisor C
  have h := strong_rounds C positive 0 (Nat.zero_le _)
  have hp := divisor_pos C
  have hr := rounds_pos C positive
  have step : 3*C*H ≤ H*H := by
    change 2*widthExponent C+1 ≤ H*H-3*C*0-3*C*H at h
    omega
  have prod : 3*C*H*D ≤ H*H*D := Nat.mul_le_mul_right D step
  have up : (H*H - 3*C*i)*D ≤ H*H*D := Nat.mul_le_mul_right D (Nat.sub_le ..)
  have one : 1 ≤ H*H*D := Nat.succ_le_of_lt (by positivity)
  change (H*H-3*C*i)*D + 3*C*H*D + 1 ≤ 3*H*H*D + 3*H*D*(i-1)
  calc
    _ ≤ H*H*D+H*H*D+H*H*D := Nat.add_le_add (Nat.add_le_add up prod) one
    _ = 3*H*H*D := by ring
    _ ≤ _ := Nat.le_add_right ..

/-- The final two cutoff pins and a single permission have the joint
probability used in Appendix A.4. Each rank cutoff is at least `q⁻²`. -/
theorem final_cutoff_exponent {i : ℕ} (round : i ≤ rounds C + 1) :
    currentExponent C i ≤ 2*qExponent C := by
  have h : i-1 ≤ rounds C := by omega
  have m := Nat.mul_le_mul_left (thinningExponent C) h
  unfold currentExponent thinningExponent qExponent at *
  calc
    _ ≤ 3 * rounds C * rounds C * divisor C + 3 * rounds C * divisor C * rounds C := Nat.add_le_add_left m _
    _ = _ := by ring

/-- One additional integer power absorbs any fixed multiplicative constant
by taking the reciprocal base small enough. -/
theorem power_slack {z : ℝ} (pos : 0 ≤ z) (atMostOne : z ≤ 1) {a b : ℕ} (slack : a+1 ≤ b) :
    z ^ b ≤ z * z ^ a := by
  rw [mul_comm,← pow_succ]
  exact pow_le_pow_of_le_one pos atMostOne slack

/-- The current screen starts at `α₀=U`. -/
theorem screen_zero (i : ℕ) : screenExponent C i 0 = mergedExponent C i := by
  unfold screenExponent mergedExponent targetExponent widthExponent
  rw [Nat.sub_zero, Nat.sub_mul]
  rfl

/-- Larger prescribed sets have weaker thresholds. -/
theorem alpha_monotone {z : ℝ} (pos : 0 ≤ z) (atMostOne : z ≤ 1) (i : ℕ) :
    Monotone (alpha (C:=C) z i) := by
  intro first last le
  unfold alpha screenExponent
  apply pow_le_pow_of_le_one pos atMostOne
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left le _))

/-- A shrinking stage absorbs a fixed factor times its preceding target. -/
theorem old_target_slack (positive : 0 < C) {z : ℝ} (pos : 0 ≤ z) (atMostOne : z ≤ 1)
    {i : ℕ} (nonzero : 0 < i) (round : i ≤ rounds C) :
    target (C:=C) z (i-1) ≤ z * target (C:=C) z i := by
  have hd := divisor_pos C
  have power : 1 ≤ 3*C*divisor C := Nat.succ_le_of_lt (by positivity)
  have actual := target_step C positive nonzero round
  exact power_slack pos atMostOne (by omega : targetExponent C i+1 ≤ targetExponent C (i-1))

/-- The initial permission and every old-coverage bound tend to zero. -/
theorem merged_small (positive : 0 < C) {z : ℝ} (pos : 0 ≤ z) (atMostOne : z ≤ 1)
    {i : ℕ} (round : i ≤ rounds C) : merged (C:=C) z i ≤ z := by
  have exponent := screening_slack C positive round
  simp only [screenExponent,Nat.sub_self,pow_zero,mul_one] at exponent
  have posExp : 1 ≤ mergedExponent C i := by
    unfold mergedExponent targetExponent widthExponent
    have hD := divisor_pos C
    apply Nat.succ_le_of_lt
    apply Nat.sub_pos_of_lt
    exact Nat.mul_lt_mul_of_pos_right (by omega : 3*C*rounds C < rounds C*rounds C-3*C*(i-1)) hD
  simpa only [merged,pow_one] using (pow_le_pow_of_le_one pos atMostOne posExp)

/-- The quantitative final density comparison in A.5 for a sufficiently
large reciprocal base. The hypothesis on `z` is independent of the graph. -/
theorem mark_density (positive : 0 < C) {z σ : ℝ} (pos : 0 ≤ z) (atMostOne : z ≤ 1)
    (small : z ≤ σ/8) :
    (z^qExponent C)^5 ≤ σ*(z^qExponent C)^4 * target (C:=C) z 0/8 := by
  have hH := rounds_pos C positive
  have hD := divisor_pos C
  have cut : targetExponent C 0 + 1 ≤ qExponent C := by
    unfold targetExponent qExponent
    simp only [Nat.mul_zero,Nat.sub_zero]
    have hp : 1 ≤ rounds C*rounds C*divisor C := Nat.succ_le_of_lt (by positivity)
    have eq : 3*rounds C*rounds C*divisor C = 3*(rounds C*rounds C*divisor C) := by ring
    rw [eq]
    omega
  have hq : z^qExponent C ≤ (σ/8) * target (C:=C) z 0 :=
    (power_slack pos atMostOne cut).trans (mul_le_mul_of_nonneg_right small (pow_nonneg pos _))
  have h := mul_le_mul_of_nonneg_left hq (pow_nonneg (pow_nonneg pos (qExponent C)) 4)
  calc
    _ = (z^qExponent C)^4 * z^qExponent C := by rw [pow_succ]
    _ ≤ _ := h.trans_eq (by ring)

theorem permission_exponent (positive : 0 < C) : 2*widthExponent C+1 ≤ targetExponent C 0 := by
  have h := strong_rounds C positive 0 (Nat.zero_le _)
  have hr := rounds_pos C positive
  have hd := divisor_pos C
  have hscale : rounds C*rounds C ≤ rounds C*rounds C*divisor C :=
    (Nat.mul_one _).symm.trans_le (Nat.mul_le_mul_left _ hd)
  unfold targetExponent
  simpa only [Nat.mul_zero,Nat.sub_zero] using h.trans ((Nat.sub_le ..).trans ((Nat.sub_le ..).trans hscale))

theorem alpha_small_rate (positive : 0 < C) {z : ℝ} (pos : 0 ≤ z) (atMostOne : z ≤ 1)
    {i : ℕ} (round : i ≤ rounds C) :
    alpha (C:=C) z i (2*cutSize C) ≤ z*(z^widthExponent C)^2 := by
  have s := power_slack pos atMostOne (screening_slack C positive round)
  rw [mul_comm 2 (widthExponent C),pow_mul] at s
  exact s

theorem permission_small_rate (positive : 0 < C) {z : ℝ} (pos : 0 ≤ z) (atMostOne : z ≤ 1) :
    target (C:=C) z 0 ≤ z*(z^widthExponent C)^2 := by
  have s := power_slack pos atMostOne (permission_exponent C positive)
  rw [mul_comm 2 (widthExponent C),pow_mul] at s
  exact s

theorem rank_small_rate (positive : 0 < C) {z : ℝ} (pos : 0 ≤ z) (atMostOne : z ≤ 1) (i : ℕ) :
    current (C:=C) z i ≤ z * target (C:=C) z i * z^widthExponent C := by
  have s := power_slack pos atMostOne (rank_slack C positive i)
  rw [pow_add,← mul_assoc] at s
  exact s

theorem thinned_small_rate (positive : 0 < C) {z : ℝ} (pos : 0 ≤ z) (atMostOne : z ≤ 1)
    {i : ℕ} (iPos : 0 < i) (round : i ≤ rounds C) :
    merged (C:=C) z i * thinning (C:=C) z ^ cutSize C ≤ z * target (C:=C) z i := by
  unfold merged thinning target
  rw [← pow_mul,← pow_add]
  exact power_slack pos atMostOne (thinning_slack C positive iPos round)

theorem target_below_width (positive : 0 < C) {z : ℝ} (pos : 0 ≤ z) (atMostOne : z ≤ 1)
    {i : ℕ} (round : i ≤ rounds C) : target (C:=C) z i ≤ z^widthExponent C := by
  have strong := strong_rounds C positive i round
  unfold target widthExponent targetExponent
  apply pow_le_pow_of_le_one pos atMostOne
  exact Nat.mul_le_mul_right _ (by omega : 3*C*rounds C ≤ rounds C*rounds C-3*C*i)

theorem merged_factor (positive : 0 < C) (z : ℝ) {i : ℕ} (round : i ≤ rounds C) :
    merged (C:=C) z i * z^widthExponent C = target (C:=C) z (i-1) := by
  unfold merged target
  rw [← pow_add,merged_times_width C positive round]

end HirschJournal.GateParameters
