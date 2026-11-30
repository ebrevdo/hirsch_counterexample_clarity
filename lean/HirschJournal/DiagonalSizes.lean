import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Positivity

/-!
# Choosing a single family of polytopes (Corollary B.2)

For each fixed exponent, a suitable object exists for all large facet counts.
Choose the exponent as a function of the facet count before asking for any
particular objective gap. The geometric estimates for fixed exponents are
hypotheses of this diagonal argument.
-/

namespace HirschJournal.PrescribedSizes

open Filter

/-- Corollary B.2, the estimates for a fixed index. The dimension is the floor
of the real root. Its square-root scale simultaneously controls rounding, the
objective-gap cutoff and the allowable face dimension. -/
theorem fixed_index_bounds (b : ℕ) (hb : 2 ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (s : ℕ → ℕ) (subpoly : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (s n : ℝ) ≤ (n : ℝ)^ε)
    (threshold : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let d := ⌊(n : ℝ)^(1/(b:ℝ))⌋₊
      let E := n-d
      let gap := (n : ℝ)^(-1+1/(b:ℝ))
      threshold ≤ d ∧ d ≤ E ∧ d + E = n ∧ (d : ℝ) ≤ (n : ℝ)^(1/(b:ℝ)) ∧
        s n ≤ ⌊(d : ℝ)^δ⌋₊ ∧ 8 * Real.sqrt d / E ≤ gap ∧ 1 ≤ E * gap ∧
        n^b ≤ d^(2*b^2) := by
  let e : ℝ := 1/b
  have bpos : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have be : e * b = 1 := by exact div_mul_cancel₀ 1 bpos.ne'
  have he : 0 < e := one_div_pos.mpr bpos
  have hsmall : e*2 ≤ 1 := by
    have h : (2:ℝ) ≤ b := by exact_mod_cast hb
    exact (mul_le_mul_of_nonneg_left h he.le).trans_eq be
  have grow := (tendsto_rpow_atTop (half_pos he)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, grow.eventually_ge_atTop (max 16 (threshold:ℝ)),
    subpoly ((e/2)*δ) (mul_pos (half_pos he) hδ)] with n hn hz hs
  let x := (n:ℝ)^e
  let z := (n:ℝ)^(e/2)
  let d := ⌊x⌋₊
  let E := n-d
  let gap := (n:ℝ)^(-1+e)
  change threshold ≤ d ∧ d ≤ E ∧ d + E = n ∧ (d:ℝ) ≤ x ∧
    s n ≤ ⌊(d:ℝ)^δ⌋₊ ∧ 8*Real.sqrt d / E ≤ gap ∧ 1 ≤ E*gap ∧ n^b ≤ d^(2*b^2)
  change max 16 (threshold:ℝ) ≤ z at hz
  have zlarge : 16 ≤ z := (le_max_left ..).trans hz
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := zero_lt_one.trans_le one
  have zsq : z^2 = x := by
    change ((n:ℝ)^(e/2))^2 = (n:ℝ)^e
    rw [← Real.rpow_two, ← Real.rpow_mul pos.le]
    congr 1; ring
  have xsq : x^2 ≤ (n:ℝ) := by
    change ((n:ℝ)^e)^2 ≤ n
    rw [← Real.rpow_two, ← Real.rpow_mul pos.le]
    simpa using Real.rpow_le_rpow_of_exponent_le one hsmall
  have d_upper : (d:ℝ) ≤ x := Nat.floor_le (Real.rpow_nonneg pos.le _)
  have d_lower : z ≤ (d:ℝ) := by
    have floor_gap : x < (d:ℝ)+1 := Nat.lt_floor_add_one x
    nlinarith [mul_nonneg (show 0 ≤ z-16 by linarith) (show 0 ≤ z by linarith)]
  have dn : d+d ≤ n := by
    have h : (d:ℝ)+(d:ℝ) ≤ n := by
      nlinarith [mul_nonneg (show 0 ≤ x-2 by linarith) (show 0 ≤ x by linarith)]
    exact_mod_cast h
  have hE : (E:ℝ) = (n:ℝ)-d := Nat.cast_sub (by omega : d ≤ n)
  have Epos : (0:ℝ) < E := by linarith [show (d:ℝ)+(d:ℝ) ≤ n by exact_mod_cast dn]
  have gap_pos : 0 < gap := Real.rpow_pos_of_pos pos _
  have ngap : (n:ℝ)*gap = x := by
    change (n:ℝ)*(n:ℝ)^(-1+e) = (n:ℝ)^e
    nth_rw 1 [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add pos]
    congr 1; ring
  have twice : x ≤ 2*(E:ℝ)*gap := by
    rw [← ngap]
    apply mul_le_mul_of_nonneg_right _ gap_pos.le
    linarith [show (d:ℝ)+(d:ℝ) ≤ n by exact_mod_cast dn]
  have sqrt_bound : Real.sqrt d ≤ z :=
    Real.sqrt_le_iff.mpr ⟨by linarith, d_upper.trans_eq zsq.symm⟩
  have ztimes : 16*z ≤ x := by nlinarith [mul_nonneg (show 0 ≤ z-16 by linarith) (show 0 ≤ z by linarith)]
  refine ⟨?_, by dsimp [E]; omega, by dsimp [E]; omega, d_upper, ?_,
    (div_le_iff₀ Epos).mpr (by nlinarith), by nlinarith, ?_⟩
  · exact_mod_cast ((le_max_right ..).trans hz).trans d_lower
  · apply Nat.le_floor
    rw [Real.rpow_mul pos.le] at hs
    exact hs.trans (Real.rpow_le_rpow (show 0 ≤ z by linarith) d_lower hδ.le)
  · have power : z^(2*b^2) = (n:ℝ)^b := by
      change ((n:ℝ)^(e/2))^(2*b^2) = (n:ℝ)^b
      rw [← Real.rpow_natCast, ← Real.rpow_mul pos.le, ← Real.rpow_natCast]
      congr 1
      push_cast
      calc e / 2 * (2 * (b:ℝ)^2) = (e*b)*b := by ring
           _ = b := by rw [be, one_mul]
    have step := pow_le_pow_left₀ (show 0 ≤ z by linarith) d_lower (2*b^2)
    rw [power] at step
    exact_mod_cast step

/-- Corollary B.2, choice of the family. At facet count `n` use the largest
index at most `n` whose threshold has already been reached. Starting the
indices at two ensures the gap exponent is strictly between zero and one. -/
theorem diagonal_witness {W : ℕ → Type*} [∀ n, Nonempty (W n)]
    (good : ∀ n, ℕ → W n → Prop)
    (fixed : ∀ b ≥ 2, ∀ᶠ n : ℕ in atTop, ∃ w, good n b w) :
    ∃ (b : ℕ → ℕ) (w : ∀ n, W n), Tendsto b atTop atTop ∧
      ∀ᶠ n in atTop, 2 ≤ b n ∧ good n (b n) (w n) := by
  classical
  have ht (i : ℕ) : ∃ t, ∀ n ≥ t, ∃ w, good n (i+2) w :=
    eventually_atTop.mp (fixed (i+2) (by omega))
  choose t enough using ht
  let i (n : ℕ) := Nat.findGreatest (fun j => t j ≤ n) n
  have large : Tendsto (fun n => i n + 2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop (max j (t j))] with n hn
    have hj : j ≤ i n := Nat.le_findGreatest ((le_max_left ..).trans hn)
      ((le_max_right ..).trans hn)
    omega
  have chosen (n : ℕ) (hn : t 0 ≤ n) : ∃ w, good n (i n + 2) w :=
    enough (i n) n (Nat.findGreatest_spec (P := fun j => t j ≤ n) (Nat.zero_le n) hn)
  let w (n : ℕ) : W n := if h : t 0 ≤ n then (chosen n h).choose else Classical.choice inferInstance
  refine ⟨fun n => i n + 2, w, large, ?_⟩
  filter_upwards [eventually_ge_atTop (t 0)] with n hn
  exact ⟨by omega, by simpa [w, hn] using (chosen n hn).choose_spec⟩

/-- Corollary B.2, the final estimates. For an exponent tending to infinity,
the three bounds hold at once for any prescribed positive dimension exponent,
objective-gap exponent below one, and polynomial lower-bound exponent. -/
theorem diagonal_exponents {b : ℕ → ℕ} (grow : Tendsto b atTop atTop)
    {ε α : ℝ} (he : 0 < ε) (ha : α < 1) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1/(b n : ℝ)) ≤ (n : ℝ) ^ ε ∧
      (n : ℝ) ^ (-1 + 1/(b n : ℝ)) ≤ (n : ℝ) ^ (-α) ∧
      n^c ≤ n^(b n) := by
  obtain ⟨q, hq⟩ := exists_nat_gt (max (1/ε) (1/(1-α)))
  filter_upwards [eventually_ge_atTop 1, grow.eventually_ge_atTop (max q c)] with n hn hb
  have hreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have qle : (q : ℝ) ≤ b n := by exact_mod_cast (le_max_left q c).trans hb
  have h₁ := ((le_max_left _ _).trans_lt hq).trans_le qle
  have h₂ := ((le_max_right _ _).trans_lt hq).trans_le qle
  have hpos : (0:ℝ) < b n := (one_div_pos.mpr he).trans h₁
  have hdim : 1/(b n : ℝ) ≤ ε := by
    apply (div_le_iff₀ hpos).2
    simpa [mul_comm] using ((div_lt_iff₀ he).1 h₁).le
  have hgap : 1/(b n : ℝ) ≤ 1-α := by
    apply (div_le_iff₀ hpos).2
    simpa [mul_comm] using ((div_lt_iff₀ (sub_pos.mpr ha)).1 h₂).le
  exact ⟨Real.rpow_le_rpow_of_exponent_le hreal hdim,
    Real.rpow_le_rpow_of_exponent_le hreal (by linarith),
    Nat.pow_le_pow_right hn ((le_max_right q c).trans hb)⟩

end HirschJournal.PrescribedSizes
