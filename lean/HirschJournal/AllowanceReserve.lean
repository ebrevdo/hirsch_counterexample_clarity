import HirschJournal.AllowanceBudget
import HirschJournal.StageShape

/-!
# Uniform parameters for growing face dimensions (Appendix B)

The common budget grows polynomially with the number of initial trees. Fix
the accuracy and the allowable growth exponent before choosing the site
alphabet. The same row, coordinate and list reserves then hold simultaneously
for all sufficiently large scales and all allowances at that scale.
-/

noncomputable section

open Filter

namespace HirschJournal.StageBudget

private theorem capped_rows_general {R h V k U Q : ℕ} (hQ : 3 ≤ Q)
    (reserve : (U+1)*(1+R*U)^k < Q) :
    (stage R h V k ⟨0,1⟩).rows (Q^R*Q) Q U + 3 ≤ Q^(R+k+2) := by
  let P := Q^R*Q
  have pos : 1 ≤ Q := by omega
  have pbig : 3 ≤ P := hQ.trans (Nat.le_mul_of_pos_left Q (Nat.pow_pos pos))
  have rows := shape_rows_le_stageRows R h V P Q U k ⟨0,1⟩
  have iterated := iteratedStageRows_le_budget pos (stageRows R P Q U) le_rfl
    (stageRows_recurrence pos) k
  calc
    _ ≤ stageRows R P Q U k + P := Nat.add_le_add rows pbig
    _ ≤ P*Q^k*(U+1)*(1+R*U)^k := iterated
    _ = (P*Q^k)*((U+1)*(1+R*U)^k) := by ac_rfl
    _ ≤ (P*Q^k)*Q := Nat.mul_le_mul_left _ reserve.le
    _ = Q^(R+k+2) := by dsimp [P]; rw [pow_add Q (R+k),pow_add]; ring

/-- Appendix B, choice of the numerical exponents. The contribution of
the alphabet and that of the growing initial forest each fit in half of a
fixed margin. -/
theorem choose_allowance_rates (k R : ℕ) (hR : 0 < R) {ξ : ℝ} (hd : 0 < ξ) :
    ∃ r : ℕ, 2 ≤ r ∧ ∃ ρ : ℝ, 0 < ρ ∧
      let a := ((2^(k*R)*(6+k*R) : ℕ):ℝ)
      let θ := R * ρ * a + ((R+1:ℕ):ℝ) * (4*(exponentSlope (k*R):ℝ)/r)
      ((k:ℝ)+1)*θ < 1 ∧ θ < R*ξ := by
  let a := ((2^(k*R)*(6+k*R) : ℕ):ℝ)
  let c := ((R+1:ℕ):ℝ)*(4*(exponentSlope (k*R):ℝ))
  let B := min (1/((k:ℝ)+2)) ((R:ℝ)*ξ)
  have kr : (0:ℝ) < (k:ℝ)+2 := by positivity
  have rp : (0:ℝ) < R := by exact_mod_cast hR
  have bp : 0 < B := lt_min (one_div_pos.mpr kr) (mul_pos rp hd)
  have ap : 0 < a := by dsimp [a]; positivity
  obtain ⟨r,hr⟩ := exists_nat_gt (max 2 (2*c/B))
  have htwo : 2 ≤ r := by exact_mod_cast (le_max_left ..).trans hr.le
  have rpos : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let ρ := B/(4*R*a)
  have rhoPos : 0 < ρ := div_pos bp (by positivity)
  refine ⟨r,htwo,ρ,rhoPos,?_⟩
  dsimp only
  change ((k:ℝ)+1)*((R:ℝ)*ρ*a+((R+1:ℕ):ℝ)*(4*(exponentSlope (k*R):ℝ)/r)) < 1 ∧ _
  have first : (R:ℝ)*ρ*a = B/4 := by dsimp [ρ]; field_simp
  have second : ((R+1:ℕ):ℝ)*(4*(exponentSlope (k*R):ℝ)/r) < B/2 := by
    rw [← mul_div_assoc]
    change c/r < B/2
    have h := (div_lt_iff₀ bp).mp ((le_max_right ..).trans_lt hr)
    apply (div_lt_iff₀ rpos).mpr
    nlinarith
  have bd : (R:ℝ)*ρ*a+((R+1:ℕ):ℝ)*(4*(exponentSlope (k*R):ℝ)/r) < B := by linarith
  refine ⟨?_,bd.trans_le (min_le_right ..)⟩
  have cap := (lt_div_iff₀ kr).mp (bd.trans_le (min_le_left ..))
  have thetaNonneg : 0 ≤ (R:ℝ)*ρ*a+((R+1:ℕ):ℝ)*(4*(exponentSlope (k*R):ℝ)/r) := by positivity
  nlinarith

/-- Appendix B. These three estimates hold for every allowance no larger than
`N^ρ`, uniformly at all sufficiently large powers of the common alphabet. -/
theorem allowance_reserves {k R r L V extra signal ordinary : ℕ} {ρ ξ η : ℝ}
    (hL : 2 ≤ L) (hρ : 0 < ρ)
    (label : ((20*V:ℕ):ℝ) ≤ (L:ℝ)^(4/(r:ℝ)))
    (rowExp : ((k:ℝ)+2) ≤ R*η)
    (rates : let a := ((2^(k*R)*(6+k*R) : ℕ):ℝ)
             let θ := R*ρ*a+((R+1:ℕ):ℝ)*(4*(exponentSlope (k*R):ℝ)/r)
             ((k:ℝ)+1)*θ < 1 ∧ θ < R*ξ) :
    ∀ᶠ j : ℕ in atTop, ∀ J : ℕ,
      let Q := L^j
      let N := Q^R
      let h := (R+1)*j
      let U := commonBudgetAt J V h (k*R) extra signal ordinary
      (J:ℝ) ≤ (N:ℝ)^ρ → U ≤ Q ∧ (1+U:ℕ) ≤ (N:ℝ)^ξ ∧
        ((stage R h V k ⟨0,1⟩).rows (N*Q) Q U + 3 : ℕ) ≤ (N:ℝ)^(1+η) := by
  let t := k*R
  let a := 2^t*(6+t)
  let p : ℝ := 4*(exponentSlope t:ℝ)/r
  let θ : ℝ := R*ρ*a+((R+1:ℕ):ℝ)*p
  let C : ℝ := 2^a * (((signal+9*ordinary+26:ℕ):ℝ) * ((20*V:ℕ):ℝ)^exponentConstant t extra)
  let Q (j : ℕ) := L^j
  let N (j : ℕ) := Q j^R
  let h (j : ℕ) := (R+1)*j
  let Jmax (j : ℕ) := ⌊(N j:ℝ)^ρ⌋₊
  let U (j : ℕ) := commonBudgetAt (Jmax j) V (h j) t extra signal ordinary
  have Lpos : 0 < L := by omega
  have big : Tendsto Q atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    exact eventually_atTop.mpr ⟨m,fun j hj => hj.trans (Nat.lt_pow_self hL).le⟩
  have castBig : Tendsto (fun j => (Q j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp big
  have posC : 0 ≤ C := by dsimp [C]; positivity
  have posθ : 0 ≤ θ := by dsimp [θ,p]; positivity
  have conditions : ((k:ℝ)+1)*θ < 1 ∧ θ < R*ξ := rates
  have envelope (j : ℕ) : (U j:ℝ) ≤ C*(Q j:ℝ)^θ := by
    have qone : (1:ℝ) ≤ Q j := by exact_mod_cast Nat.one_le_pow j L Lpos
    have qpos : (0:ℝ) < Q j := zero_lt_one.trans_le qone
    have nvol : (N j:ℝ)^ρ = (Q j:ℝ)^((R:ℝ)*ρ) := by
      dsimp only [N]; rw [Nat.cast_pow,← Real.rpow_natCast,← Real.rpow_mul qpos.le]
    have roots : (((Jmax j)+1:ℕ):ℝ) ≤ 2*(Q j:ℝ)^((R:ℝ)*ρ) := by
      have fl := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg (N j)) ρ)
      change (Jmax j:ℝ) ≤ _ at fl
      rw [nvol] at fl
      push_cast
      linarith [Real.one_le_rpow qone (mul_nonneg (Nat.cast_nonneg R) hρ.le)]
    have timePow : ((L^(h j):ℕ):ℝ)^p = (Q j:ℝ)^(((R+1:ℕ):ℝ)*p) := by
      dsimp [h,Q]
      rw [Nat.mul_comm (R+1) j,pow_mul,Nat.cast_pow,← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    have rootPow : ((Q j:ℝ)^((R:ℝ)*ρ))^a = (Q j:ℝ)^((R:ℝ)*ρ*a) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul qpos.le]
    have estimate := commonBudgetAt_power (h := h j) (t := t) (extra := extra)
      (signal := signal) (ordinary := ordinary) (Jmax j) Lpos label
    change (U j:ℝ) ≤ (((Jmax j)+1:ℕ):ℝ)^a * (_ * ((L^(h j):ℕ):ℝ)^p) at estimate
    rw [timePow] at estimate
    apply estimate.trans
    calc
      _ ≤ (2*(Q j:ℝ)^((R:ℝ)*ρ))^a *
          ((((signal+9*ordinary+26:ℕ):ℝ)*((20*V:ℕ):ℝ)^exponentConstant t extra) *
            (Q j:ℝ)^(((R+1:ℕ):ℝ)*p)) := by gcongr
      _ = C*(Q j:ℝ)^θ := by
        rw [mul_pow,rootPow]; dsimp only [C,θ]; rw [Real.rpow_add qpos]; ring
  have reserve := eventualBudgetReserve R k posC posθ conditions.1 Q U big (.of_forall envelope)
  have gap := ((tendsto_rpow_atTop (sub_pos.mpr conditions.2)).comp castBig).eventually_ge_atTop (1+C)
  filter_upwards [reserve,gap,big.eventually_ge_atTop 3] with j enough grow hQ
  intro J
  dsimp only
  intro jsmall
  have hj : J ≤ Jmax j := Nat.le_floor jsmall
  let u := commonBudgetAt J V (h j) t extra signal ordinary
  have mono : u ≤ U j := by dsimp [u,U,commonBudgetAt]; gcongr
  have sufficient : (u+1)*(1+R*u)^k < Q j := lt_of_le_of_lt (by gcongr) enough
  have qone : (1:ℝ) ≤ Q j := by exact_mod_cast (show 1 ≤ Q j by omega)
  have qpos : (0:ℝ) < Q j := zero_lt_one.trans_le qone
  have target (z : ℝ) : (N j:ℝ)^z = (Q j:ℝ)^((R:ℝ)*z) := by
    dsimp only [N]; rw [Nat.cast_pow,← Real.rpow_natCast,← Real.rpow_mul qpos.le]
  refine ⟨?_,?_,?_⟩
  · have := Nat.le_mul_of_pos_right (u+1) (Nat.pow_pos (by omega : 0 < 1+R*u) (n:=k))
    change u ≤ Q j; omega
  · change ((1+u:ℕ):ℝ) ≤ (N j:ℝ)^ξ
    rw [target]
    have m : (u:ℝ) ≤ C*(Q j:ℝ)^θ := (by exact_mod_cast mono : (u:ℝ) ≤ U j) |>.trans (envelope j)
    push_cast
    calc
      1+(u:ℝ) ≤ (1+C)*(Q j:ℝ)^θ := by nlinarith [Real.one_le_rpow qone posθ]
      _ ≤ (Q j:ℝ)^((R:ℝ)*ξ-θ)*(Q j:ℝ)^θ := mul_le_mul_of_nonneg_right grow (Real.rpow_nonneg qpos.le _)
      _ = (Q j:ℝ)^((R:ℝ)*ξ) := by rw [← Real.rpow_add qpos, sub_add_cancel]
  · change (((stage R (h j) V k ⟨0,1⟩).rows ((N j)*(Q j)) (Q j) u + 3 : ℕ):ℝ) ≤ (N j:ℝ)^(1+η)
    have rows := capped_rows_general (h := h j) (V := V) hQ sufficient
    rw [target]
    calc
      _ ≤ (Q j:ℝ)^(R+k+2) := by exact_mod_cast rows
      _ = (Q j:ℝ)^((R+k+2:ℕ):ℝ) := (Real.rpow_natCast ..).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le qone (by push_cast; linarith)

end HirschJournal.StageBudget
