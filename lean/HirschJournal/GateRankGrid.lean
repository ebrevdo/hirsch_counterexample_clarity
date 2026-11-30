import HirschJournal.GateParameters
import HirschJournal.Pins

/-!
# Appendix A.2 and A.5. The actual finite rank table

One draw records the interval between successive geometric cutoffs.
There is a single permission probability. All rank bins and both
permission outcomes have positive mass for the chosen parameters.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace HirschJournal.GateParameters

open HirschJournal.AppendixA2

variable (C : ℕ) {z : ℝ}

def cutoff (z : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then 1 else if r ≤ rounds C then current (C:=C) z r else 0

@[simp] theorem cutoff_zero : cutoff C z 0 = 1 := by simp [cutoff]

@[simp] theorem cutoff_end : cutoff C z (rounds C+1) = 0 := by simp [cutoff]

theorem cutoff_inside {r : ℕ} (nonzero : 0 < r) (before : r ≤ rounds C) :
    cutoff C z r = current (C:=C) z r := by simp [cutoff,nonzero.ne',before]

private theorem current_increases : Monotone (currentExponent C) := by
  intro i j le
  unfold currentExponent
  gcongr

/-- The same finite rank grid can be used at every round of marking. -/
def rankGrid (z : ℝ) (pos : 0 ≤ z) (atMostOne : z ≤ 1) : RankGrid (rounds C) where
  below := cutoff C z
  decreasing := by
    intro i j le
    by_cases hj : j ≤ rounds C
    · by_cases hi : i = 0
      · subst i
        by_cases hzero : j = 0
        · subst j; exact le_rfl
        rw [cutoff_zero,cutoff_inside C (Nat.pos_of_ne_zero hzero) hj]
        exact pow_le_one₀ pos atMostOne
      · rw [cutoff_inside C (Nat.pos_of_ne_zero hi) (le.trans hj),
          cutoff_inside C ((Nat.pos_of_ne_zero hi).trans_le le) hj]
        exact pow_le_pow_of_le_one pos atMostOne (current_increases C le)
    · have h0 : j ≠ 0 := fun eq => hj (eq ▸ Nat.zero_le _)
      have zero : cutoff C z j = 0 := by simp [cutoff,h0,hj]
      rw [zero]
      unfold cutoff current
      split
      · norm_num
      · split
        · positivity
        · rfl
  start := cutoff_zero C
  finish := cutoff_end C

theorem cutoff_pos (pos : 0 < z) {r : ℕ} (before : r ≤ rounds C) : 0 < cutoff C z r := by
  by_cases h : r = 0
  · subst r; rw [cutoff_zero]; norm_num
  · rw [cutoff_inside C (Nat.pos_of_ne_zero h) before]
    exact pow_pos pos _

private theorem power_exp_pos (positive : 0 < C) : 0 < qExponent C := by
  have h : 0 < rounds C := by unfold rounds; positivity
  have f : 0 < divisor C := by unfold divisor; positivity
  unfold qExponent
  positivity

private theorem thinning_exp_pos (positive : 0 < C) : 0 < thinningExponent C := by
  have h : 0 < rounds C := by unfold rounds; positivity
  have f : 0 < divisor C := by unfold divisor; positivity
  unfold thinningExponent
  positivity

/-- Every possible comparison pattern of one rank has positive mass. -/
theorem rank_bin_positive (positive : 0 < C) (pos : 0 < z) (atMostOne : z < 1)
    (bin : Fin (rounds C+1)) : 0 < (rankGrid C z pos.le atMostOne.le).rankMass bin := by
  have le : bin.val ≤ rounds C := Nat.lt_succ_iff.mp bin.isLt
  change 0 < cutoff C z bin.val - cutoff C z (bin.val+1)
  apply sub_pos.mpr
  by_cases hfinal : bin.val = rounds C
  · rw [hfinal,cutoff_end]
    exact cutoff_pos C pos le_rfl
  have later : bin.val+1 ≤ rounds C := Nat.succ_le_iff.mpr (lt_of_le_of_ne le hfinal)
  rw [cutoff_inside C (Nat.succ_pos _) later]
  by_cases hzero : bin.val = 0
  · rw [hzero,cutoff_zero]
    exact pow_lt_one₀ pos.le atMostOne (ne_of_gt ((power_exp_pos C positive).trans_le (Nat.le_add_right ..)))
  · rw [cutoff_inside C (Nat.pos_of_ne_zero hzero) le]
    apply pow_lt_pow_right_of_lt_one₀ pos atMostOne
    apply Nat.add_lt_add_left
    apply Nat.mul_lt_mul_of_pos_left _ (thinning_exp_pos C positive)
    omega

/-- Tightening one round multiplies the cutoff by the same `ζ` as in
Appendix A.2. -/
theorem cutoff_ratio (pos : 0 < z) {r : ℕ} (nonzero : 0 < r) (bound : r+1 ≤ rounds C) :
    cutoff C z (r+1) / cutoff C z r = thinning (C:=C) z := by
  rw [cutoff_inside C (Nat.succ_pos _) bound,cutoff_inside C nonzero ((Nat.le_succ _).trans bound)]
  have e : currentExponent C (r+1) = currentExponent C r + thinningExponent C := by
    unfold currentExponent
    rw [show r+1-1 = r by omega]
    calc
      _ = qExponent C + thinningExponent C * ((r-1)+1) := congrArg (fun s => qExponent C + thinningExponent C*s) (by omega)
      _ = _ := by rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc]
  unfold current thinning
  rw [e,pow_add,mul_comm, mul_div_cancel_right₀ _ (pow_pos pos _).ne']

end HirschJournal.GateParameters
