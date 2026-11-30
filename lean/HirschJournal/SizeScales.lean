import HirschJournal.FoldedCells
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Choosing the dimension and the facet excess (Theorem B.1)

The permitted sizes form a geometric progression. Choosing its last term
whose fourth power fits in the size budget controls both endpoint rounding
and the number of copies of the original row system.
-/

namespace HirschJournal.SizeScales

open Filter

/-- The data needed for the fold, the product padding, and the final distance
bound. The depth can exceed any threshold required by the preceding stages. -/
structure Choice (L R k d E minDepth : ℕ) (t ρ : ℝ) where
  e : ℕ
  m : ℕ
  depth : minDepth ≤ e
  positive : 0 < m
  copies : m = E / (2*((L^e)^R)^2)
  fits : ((L^e)^R)^4 ≤ min d E
  largest : min d E < (L^R*(L^e)^R)^4
  dimension : (L^e)^R + 3 ≤ d
  halfBudget : m*((L^e)^R)^2 + 3 ≤ E/2 + 3
  room : m*((L^e)^R)^2 + 5 ≤ E
  allowance : ((⌊((min d E : ℕ):ℝ)^(ρ/8)⌋₊+1 : ℕ):ℝ) ≤ (((L^e)^R : ℕ):ℝ)^ρ
  cost : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    8 * Real.sqrt ((min d E : ℕ):ℝ) / E ≤ |x-y| →
    (E:ℝ) * ((min d E : ℕ):ℝ)^t * |x-y| ≤
      (((⌊(m:ℝ)*max x y⌋₊ - ⌈(m:ℝ)*min x y⌉₊) * ((L^e)^R)^(k+1) : ℕ):ℝ)

/-- On a geometric size grid, proximity to the fourth root supplies both
the allowance for face moves and the power retained after folding. -/
private theorem powers {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) {k : ℕ}
    (hk : 4*t+2 < (k:ℝ)) (C : ℕ) :
    ∀ᶠ N : ℕ in atTop, 4 ≤ N ∧ ∀ v : ℕ, v ≤ (C*N)^4 →
      ((⌊(v:ℝ)^(ρ/8)⌋₊+1:ℕ):ℝ) ≤ (N:ℝ)^ρ ∧
      12*(v:ℝ)^t ≤ ((N^(k-1):ℕ):ℝ) := by
  have grow := (tendsto_rpow_atTop (half_pos hρ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4, grow.eventually_ge_atTop ((C:ℝ)^(ρ/2)+1),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (12*(C:ℝ)^(4*t))] with N hN hu hc
  refine ⟨hN, ?_⟩
  intro v hv
  have npos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have none : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow (y : ℝ) (hy : 0 ≤ y) :
      (v:ℝ)^y ≤ (C:ℝ)^(4*y)*(N:ℝ)^(4*y) := by
    have up : (v:ℝ) ≤ ((C:ℝ)*N)^4 := by exact_mod_cast hv
    calc
      _ ≤ (((C:ℝ)*N)^4)^y := Real.rpow_le_rpow (by positivity) up hy
      _ = ((C:ℝ)*N)^(4*y) := (Real.rpow_natCast_mul (by positivity) 4 y).symm
      _ = _ := Real.mul_rpow (by positivity) (by positivity)
  constructor
  · change (C:ℝ)^(ρ/2)+1 ≤ (N:ℝ)^(ρ/2) at hu
    have growOne : 1 ≤ (N:ℝ)^(ρ/2) := Real.one_le_rpow none (by positivity)
    have bound := hpow (ρ/8) (by positivity)
    rw [show 4*(ρ/8) = ρ/2 by ring] at bound
    have hfloor := Nat.floor_le (show 0 ≤ (v:ℝ)^(ρ/8) by positivity)
    have prod := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (N:ℝ)^(ρ/2))
    calc
      _ ≤ (N:ℝ)^(ρ/2)*(N:ℝ)^(ρ/2) := by push_cast; linarith
      _ = (N:ℝ)^ρ := by rw [← Real.rpow_add npos]; congr 1; ring
  · have kpos : 1 ≤ k := by
      by_contra! h
      have : k = 0 := by omega
      simp [this] at hk
      linarith
    have expo : 4*t+1 ≤ ((k-1:ℕ):ℝ) := by rw [Nat.cast_sub kpos]; push_cast; linarith
    have nlarge : 12*(C:ℝ)^(4*t) ≤ N := hc
    calc
      _ ≤ 12*((C:ℝ)^(4*t)*(N:ℝ)^(4*t)) := by gcongr; exact hpow t ht.le
      _ = (12*(C:ℝ)^(4*t))*(N:ℝ)^(4*t) := by ring
      _ ≤ (N:ℝ)*(N:ℝ)^(4*t) := by gcongr
      _ = (N:ℝ)^(4*t+1) := by rw [Real.rpow_add npos, Real.rpow_one, mul_comm]
      _ ≤ (N:ℝ)^((k-1:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le none expo
      _ = _ := by simp

/-- Once a time gap spans two cells, the cost per whole cell pays the
stated objective-gap bound, including the loss at both endpoints. -/
private theorem gap_cost {v E N m k : ℕ} {t x y : ℝ} (hN : 0 < N) (hE : 0 < E)
    (hk : 1 ≤ k) (fits : N^4 ≤ v) (copies : E ≤ 4*N^2*m)
    (power : 12*(v:ℝ)^t ≤ ((N^(k-1):ℕ):ℝ)) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hgap : 8 * Real.sqrt v / E ≤ |x-y|) :
    (E:ℝ)*(v:ℝ)^t*|x-y| ≤
      (((⌊(m:ℝ)*max x y⌋₊ - ⌈(m:ℝ)*min x y⌉₊) * N^(k+1) : ℕ):ℝ) := by
  let Δ := |x-y|
  have hp : (0:ℝ) < E := by exact_mod_cast hE
  have np : (0:ℝ) < N := by exact_mod_cast hN
  have lower : (N:ℝ)^2 ≤ Real.sqrt v := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact_mod_cast fits
  have upto : (E:ℝ) ≤ 4*(N:ℝ)^2*m := by exact_mod_cast copies
  have large : 8*(N:ℝ)^2 ≤ (4*(N:ℝ)^2*m)*Δ := calc
    _ ≤ 8*Real.sqrt v := by gcongr
    _ ≤ Δ*E := (div_le_iff₀ hp).mp hgap
    _ ≤ _ := by rw [mul_comm Δ]; gcongr
  have span : 2 ≤ (m:ℝ)*Δ := by
    apply le_of_mul_le_mul_left (a := 4*(N:ℝ)^2) _ (by positivity)
    linarith only [large]
  have diff : (m:ℝ)*max x y - (m:ℝ)*min x y = m*Δ := by
    rw [← mul_sub, max_sub_min_eq_abs, abs_sub_comm y x]
  have cells := FoldedCells.third_of_gap (mul_nonneg (Nat.cast_nonneg m) (le_min hx hy))
    (show 2 ≤ (m:ℝ)*max x y - (m:ℝ)*min x y by rwa [diff])
  rw [diff] at cells
  have split : N^2*N^(k-1) = N^(k+1) := by rw [← pow_add]; congr 1; omega
  have vpower : (v:ℝ)^t ≤ ((N^(k-1):ℕ):ℝ)/12 := by linarith
  calc
    _ ≤ (4*(N:ℝ)^2*m)*(((N^(k-1):ℕ):ℝ)/12)*Δ := by
      change (E:ℝ)*(v:ℝ)^t*Δ ≤ _
      gcongr
    _ = (m*Δ/3)*((N^2*N^(k-1):ℕ):ℝ) := by push_cast; ring
    _ ≤ _ := by rw [split, Nat.cast_mul]; gcongr

/-- Theorem B.1, the simultaneous choice of depth and number of folded
copies at any prescribed dimension and facet excess above a fixed threshold. -/
theorem choices {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) {k L R : ℕ}
    (hk : 4*t+2 < (k:ℝ)) (hL : 2 ≤ L) (hR : 0 < R) (minDepth : ℕ) :
    ∃ threshold : ℕ, ∀ d E : ℕ, threshold ≤ min d E →
      Nonempty (Choice L R k d E minDepth t ρ) := by
  let C := L^R
  have hC : 1 < C := one_lt_pow₀ (by omega) hR.ne'
  have hB : 1 < C^4 := one_lt_pow₀ hC (by decide)
  obtain ⟨cut, regular⟩ := eventually_atTop.mp (powers ht hρ hk C)
  refine ⟨(C^4)^(max minDepth cut), ?_⟩
  intro d E hv
  let v := min d E
  let e := Nat.log (C^4) v
  let N := C^e
  let m := E/(2*N^2)
  have vp : 0 < v := (pow_pos (pow_pos (by omega : 0 < C) _) _).trans_le hv
  have depth : max minDepth cut ≤ e := Nat.le_log_of_pow_le hB hv
  have near : e ≤ N := (Nat.lt_pow_self hC).le
  have ⟨hN, estimates⟩ := regular N ((le_max_right ..).trans (depth.trans near))
  have rewriteGrid (j : ℕ) : (C^4)^j = (C^j)^4 := by
    rw [← pow_mul C 4 j, ← pow_mul C j 4, Nat.mul_comm 4 j]
  have fits : N^4 ≤ v := (rewriteGrid e) ▸ Nat.pow_log_le_self (C^4) vp.ne'
  have largest : v < (C*N)^4 := by
    calc
      v < (C^4)^(e+1) := Nat.lt_pow_succ_log_self hB v
      _ = (C^(e+1))^4 := rewriteGrid _
      _ = (C*N)^4 := by rw [pow_succ' C e]
  obtain ⟨allowance, power⟩ := estimates v largest.le
  have Ngrid : N = (L^e)^R := by
    change (L^R)^e = (L^e)^R
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have small : 4*N^2 ≤ v := by
    have : 4 ≤ N^2 := by nlinarith
    calc
      4*N^2 ≤ N^2*N^2 := Nat.mul_le_mul_right _ this
      _ = N^4 := by ring
      _ ≤ v := fits
  have dim : N+3 ≤ d := by
    have : N+3 ≤ 4*N^2 := by nlinarith
    exact this.trans (small.trans (min_le_left ..))
  have budget := small.trans (show v ≤ E from min_le_right ..)
  have denpos : 0 < 2*N^2 := by positivity
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le denpos).mpr (by omega)
  have upper : 2*(m*N^2) ≤ E := by
    calc
      2*(m*N^2) = m*(2*N^2) := by ring
      _ ≤ E := Nat.div_mul_le_self E (2*N^2)
  have lower : E ≤ 4*N^2*m := by
    have divmod := Nat.div_add_mod E (2*N^2)
    have remainder := Nat.mod_lt E denpos
    have paid : 2*N^2 ≤ (2*N^2)*m := Nat.le_mul_of_pos_right _ hm
    change (2*N^2)*m + E%(2*N^2) = E at divmod
    calc
      E ≤ (2*N^2)*m + (2*N^2)*m := by omega
      _ = _ := by ring
  have kpos : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at hk
    linarith
  have enough : 10 ≤ E := by nlinarith [budget]
  refine ⟨⟨e, m, (le_max_left ..).trans depth, hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← Ngrid]
  · rwa [← Ngrid]
  · rwa [← Ngrid]
  · rwa [← Ngrid]
  · rw [← Ngrid]; omega
  · rw [← Ngrid]; omega
  · rwa [← Ngrid]
  · intro x y hx hy gap
    rw [← Ngrid]
    exact gap_cost (by omega) (by omega) kpos fits lower power hx hy gap

end HirschJournal.SizeScales
