import HirschJournal.StageBudget
import HirschJournal.DriverCounts

/-!
# A common envelope for the finite stage budgets (§6)

The coordinate and ancestry bounds use the same logarithm h. The factors
of the driver row count and the growth of the physical episode lists
are absorbed into one explicit integer bound.
-/

noncomputable section
open scoped BigOperators

namespace HirschJournal.StageBudget

def coordFactor (V h t : ℕ) : ℕ := (20*V) ^ (coordExponent h t t + 1)
def exponentSlope (t : ℕ) : ℕ :=
  (6+t) * 4^t * (t+1) * (2^t-1) + 6^t * (2+7*(2^t-1))
def exponentConstant (t extra : ℕ) : ℕ :=
  (6+t) * (4^t*2+1) + 6^t * (extra+1)

def commonBudget (V h t extra signal ordinary : ℕ) : ℕ :=
  (signal + 9*ordinary + 26) * (coordFactor V h t)^(6+t) * (20*V)^(supportEnvelope h extra t t)

theorem factor_pos {V h t : ℕ} (hV : 1 ≤ V) : 1 ≤ coordFactor V h t :=
  Nat.one_le_pow _ _ (by omega)

theorem coords_le_factor {h V t : ℕ} {shape : Shape} (hV : 1 ≤ V) (fit : shape.Fits h V t t) :
    shape.coords V ≤ coordFactor V h t :=
  (fit.coords_le hV).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))

/-- Two physical overlaps for each color fit before the episodes are
placed. The color count is determined by the resource coordinate count. -/
theorem episode_factor {V h t m : ℕ} (hV : 1 ≤ V)
    (resourceBound : m ≤ (20*V)^coordExponent h t t) :
    2 * (4*V*m+1) ≤ coordFactor V h t := by
  let A := (20*V)^coordExponent h t t
  have hA : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  have hm : 4*V*m ≤ 4*V*A := Nat.mul_le_mul_left _ resourceBound
  have hVA : 1 ≤ V*A := Nat.mul_pos (by omega) (by omega)
  unfold coordFactor
  rw [pow_succ']
  change 2 * (4*V*m+1) ≤ (20*V)*A
  calc
    _ ≤ 2*(4*V*A+1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hm _)
    _ = 8*(V*A)+2 := by ring
    _ ≤ 20*(V*A) := by omega
    _ = _ := by ring

theorem episode_growth_reserve {V h t extra signal ordinary depth : ℕ} (hV : 1 ≤ V)
    (depthBound : depth ≤ t) (factor : ℕ → ℕ)
    (bounded : ∀ j < depth, factor j ≤ coordFactor V h t) :
    (∏ j ∈ Finset.range depth, factor j) ≤ commonBudget V h t extra signal ordinary := by
  let A := coordFactor V h t
  have ha : 1 ≤ A := factor_pos hV
  have prod : (∏ j ∈ Finset.range depth, factor j) ≤ A^depth := by
    simpa only [Finset.prod_const, Finset.card_range] using
      Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun j hj => bounded j (Finset.mem_range.mp hj))
  have pow_bound : A^depth ≤ A^(6+t) := Nat.pow_le_pow_right ha (by omega)
  have a := Nat.mul_le_mul (show 1 ≤ signal + 9*ordinary + 26 by omega) (prod.trans pow_bound)
  have b := Nat.mul_le_mul a (Nat.one_le_pow (supportEnvelope h extra t t) (20*V) (by omega))
  simpa only [Nat.one_mul, Nat.mul_one, commonBudget, A] using b

/-- The uniform budget has an exponent with coefficient depending on the
number of applications alone. -/
theorem common_budget_power {L V r h t extra signal ordinary : ℕ} (hL : 0 < L)
    (labelBudget : ((20 * V : ℕ) : ℝ) ≤ (L : ℝ) ^ (4 / (r : ℝ))) :
    (commonBudget V h t extra signal ordinary : ℝ) ≤
      ((signal + 9*ordinary + 26 : ℕ) : ℝ) * ((20*V : ℕ) : ℝ)^exponentConstant t extra *
        (((L^h : ℕ) : ℝ) ^ (4 * (exponentSlope t : ℝ) / r)) := by
  have hpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have en : (coordExponent h t t + 1) * (6+t) + supportEnvelope h extra t t =
      exponentSlope t * h + exponentConstant t extra := by
    unfold coordExponent supportEnvelope exponentSlope exponentConstant Signature.depthCap
    ring
  have grow : (((20*V : ℕ) : ℝ)^(exponentSlope t*h)) ≤
      (((L^h : ℕ) : ℝ) ^ (4 * (exponentSlope t : ℝ) / r)) := calc
    _ ≤ ((L : ℝ) ^ (4 / (r : ℝ)))^(exponentSlope t*h) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) labelBudget _
    _ = _ := by
      rw [Nat.cast_pow, ← Real.rpow_natCast ((L : ℝ) ^ (4 / (r : ℝ))),
        ← Real.rpow_natCast (L : ℝ), ← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le]
      congr 1
      push_cast
      ring
  unfold commonBudget coordFactor
  rw [← pow_mul, mul_assoc, ← pow_add, en, Nat.cast_mul, Nat.cast_pow, pow_add]
  calc
    _ = (((signal + 9*ordinary + 26 : ℕ) : ℝ) * ((20*V : ℕ) : ℝ)^exponentConstant t extra) *
          (((20*V : ℕ) : ℝ)^(exponentSlope t*h)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left grow (by positivity)

/-- The module rows summed over the probe partition have coefficient
mB times the single-probe budget. Clock floors contribute two copies of
at most two jumps per parent, plus a base row. -/
theorem local_factor {A B m clk signal ordinary : ℕ} (ha : 1 ≤ A)
    (hB : B ≤ A) (hm : m ≤ A) (hc : clk ≤ A) :
    B*m*(signal + ordinary*(B*m+2)^2) + 6*B*clk ≤ (signal + 9*ordinary + 6) * A^6 := by
  let D := A^2
  have hD : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hbm : B*m ≤ D := by simpa only [D, pow_two] using Nat.mul_le_mul hB hm
  have hbc : B*clk ≤ D := by simpa only [D, pow_two] using Nat.mul_le_mul hB hc
  have hthree : B*m+2 ≤ 3*D := by omega
  have hsq : (B*m+2)^2 ≤ 9*A^4 := by
    exact (Nat.pow_le_pow_left hthree 2).trans_eq (by simp only [D]; ring)
  have hD6 : D ≤ A^6 := Nat.pow_le_pow_right ha (by decide)
  calc
    _ ≤ D * (signal + ordinary*(9*A^4)) + 6*D := by
      rw [Nat.mul_assoc 6]
      exact Nat.add_le_add (Nat.mul_le_mul hbm (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsq) _))
        (Nat.mul_le_mul_left _ hbc)
    _ = signal * D + 9*ordinary*A^6 + 6*D := by simp only [D]; ring
    _ ≤ _ := by
      rw [Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hD6) _) (Nat.mul_le_mul_left _ hD6)

/-- Both normalized full input row counts are bounded by twice the old row
budget. The extra cap choice is absorbed using its positive row budget. -/
theorem polygon_factor {A B clk classes s V F : ℕ} (ha : 1 ≤ A) (hV : 1 ≤ V)
    (hF : 1 ≤ F) (hB : B ≤ A) (hc : clk ≤ A) (hM : classes ≤ A) :
    B * (2*((2*F+1)*(clk+1)*classes) + 2*F*(clk+1)^2*(2*V)^s) ≤ 20*A^3*(20*V)^s*F := by
  have hclk : clk+1 ≤ 2*A := by omega
  have hF' : 2*F+1 ≤ 3*F := by omega
  have hp : (2*V)^s ≤ (20*V)^s := Nat.pow_le_pow_left (by omega) _
  have hone : 1 ≤ (20*V)^s := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ A * (2 * ((3*F)*(2*A)*A) + 2*F*(2*A)^2*(20*V)^s) := by gcongr
    _ = 12*A^3*F + 8*A^3*(20*V)^s*F := by ring
    _ ≤ (12*A^3*(20*V)^s)*F + 8*A^3*(20*V)^s*F := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_right F (Nat.le_mul_of_pos_right _ hone)) _
    _ = _ := by ring

/-- §§6 and B. Count the actual labeled rows with any stated coordinate
and ancestry budgets. This separates the fixed driver from the number
of trees used to construct its two inputs. -/
theorem actual_driver_budget_of_bounds
    {Γ Δ Color Client : Type} {H G P Q V A S U signal ordinary F : ℕ}
    {scheduler clock : System Γ H} {resource : System Δ G}
    [Fintype Color] [Fintype Client] [Nonempty Client]
    (driver : Driver.Data scheduler clock.normalized resource.normalized Color Client (Fin P × Bool))
    (hV : 1 ≤ V) (hP : 1 ≤ P) (hF : 1 ≤ F) (ha : 1 ≤ A) (q : driver.q = Q)
    (hn : Fintype.card clock.Coord ≤ A) (hm : Fintype.card resource.Coord ≤ A)
    (hb : Fintype.card Color ≤ A) (hc : 2*V*Fintype.card resource.Coord ≤ A)
    (clockRows : Fintype.card clock.Row ≤ F) (resourceRows : Fintype.card resource.Row ≤ F)
    (localRows : Fintype.card scheduler.Row ≤
      P * (Fintype.card Color * Fintype.card resource.Coord *
        (signal + ordinary*(Fintype.card Color * Fintype.card resource.Coord+2)^2)))
    (classSize : ∀ i, Fintype.card (driver.Class i) ≤ 2*V)
    (allClasses : Fintype.card ((i : Client) × driver.Class i) ≤ 2*V*Fintype.card resource.Coord)
    (used : ∀ row : driver.ResLabel, Fintype.card {i // 0 < (driver.resRows row).coefficients i} ≤ S)
    (ULocal : (signal+9*ordinary+6)*A^6 ≤ U) (UFull : 20*A^3*(20*V)^S ≤ U) :
    @Fintype.card driver.system.Row driver.system.labels ≤ U*P + U*Q*F := by
  let B := Fintype.card Color
  let n := Fintype.card clock.Coord
  let m := Fintype.card resource.Coord
  have counted := driver.row_count classSize (by omega : 0 < 2*V) allClasses used
  rw [q] at counted
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at counted
  have hloc : Fintype.card scheduler.Row + B*2*n*(P*2+1) ≤ U*P := calc
    _ ≤ P * (B*m*(signal+ordinary*(B*m+2)^2)) + B*2*n*(3*P) := by
      exact Nat.add_le_add localRows (Nat.mul_le_mul_left _ (by omega))
    _ = P * (B*m*(signal+ordinary*(B*m+2)^2)+6*B*n) := by ring
    _ ≤ _ := by rw [Nat.mul_comm U P]; exact Nat.mul_le_mul_left P ((local_factor ha hb hm hn).trans ULocal)
  have clkF : Fintype.card clock.normalized.Row ≤ 2*F :=
    clock.normalized_count.trans (Nat.mul_le_mul_left _ clockRows)
  have resF : Fintype.card resource.normalized.Row ≤ 2*F :=
    resource.normalized_count.trans (Nat.mul_le_mul_left _ resourceRows)
  let poly := 2*((Fintype.card clock.normalized.Row+1)*(n+1)*(2*V*m)) +
    Fintype.card resource.normalized.Row*(n+1)^2*(2*V)^S
  have hpoly : B*Q*poly ≤ U*Q*F := calc
    _ = Q * (B*poly) := by ac_rfl
    _ ≤ Q * (B * (2*((2*F+1)*(n+1)*(2*V*m)) + 2*F*(n+1)^2*(2*V)^S)) := by
      unfold poly
      gcongr
    _ ≤ Q * (20*A^3*(20*V)^S*F) := Nat.mul_le_mul_left _ (polygon_factor ha hV hF hb hn hc)
    _ ≤ Q * (U*F) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ UFull)
    _ = _ := by ac_rfl
  exact counted.trans (Nat.add_le_add hloc hpoly)

/-- The two factors in the actual label count are bounded by the common
stage envelope. This theorem uses the normalized clock and resource row
types, including the clock cap index and the represented resource subtype. -/
theorem actual_driver_budget
    {Γ Δ Color Client : Type} {H G P Q V h t extra signal ordinary F : ℕ}
    {scheduler clock : System Γ H} {resource : System Δ G}
    [Fintype Color] [Fintype Client] [Nonempty Client]
    (driver : Driver.Data scheduler clock.normalized resource.normalized Color Client (Fin P × Bool))
    (hV : 1 ≤ V) (hP : 1 ≤ P) (hF : 1 ≤ F)
    (q : driver.q = Q)
    (clockCoords : Fintype.card clock.Coord ≤ (20*V)^coordExponent h t t)
    (resourceCoords : Fintype.card resource.Coord ≤ (20*V)^coordExponent h t t)
    (clockRows : Fintype.card clock.Row ≤ F) (resourceRows : Fintype.card resource.Row ≤ F)
    (colors : Fintype.card Color ≤ 4*V*Fintype.card resource.Coord+1)
    (localRows : Fintype.card scheduler.Row ≤
      P * (Fintype.card Color * Fintype.card resource.Coord *
        (signal + ordinary*(Fintype.card Color * Fintype.card resource.Coord+2)^2)))
    (classSize : ∀ i, Fintype.card (driver.Class i) ≤ 2*V)
    (allClasses : Fintype.card ((i : Client) × driver.Class i) ≤ 2*V*Fintype.card resource.Coord)
    (used : ∀ row : driver.ResLabel, Fintype.card {i // 0 < (driver.resRows row).coefficients i} ≤
      supportEnvelope h extra t t) :
    @Fintype.card driver.system.Row driver.system.labels ≤
      commonBudget V h t extra signal ordinary * P +
        commonBudget V h t extra signal ordinary * Q * F := by
  let A := coordFactor V h t
  let S := supportEnvelope h extra t t
  let B := Fintype.card Color
  let n := Fintype.card clock.Coord
  let m := Fintype.card resource.Coord
  let U := commonBudget V h t extra signal ordinary
  have ha : 1 ≤ A := factor_pos hV
  have hz : (20*V)^coordExponent h t t ≤ A := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  have hb2 : 2*(4*V*m+1) ≤ A := episode_factor hV resourceCoords
  have hb : B ≤ A := colors.trans (le_trans (by omega : 4*V*m+1 ≤ 2*(4*V*m+1)) hb2)
  have hm : m ≤ A := resourceCoords.trans hz
  have hn : n ≤ A := clockCoords.trans hz
  have hc : 2*V*m ≤ A := calc
    _ ≤ 4*V*m := Nat.mul_le_mul_right m (Nat.mul_le_mul_right V (by decide))
    _ ≤ 2*(4*V*m+1) := by omega
    _ ≤ _ := hb2
  have pwr (j : ℕ) (hj : j ≤ 6+t) : A^j ≤ A^(6+t) := Nat.pow_le_pow_right ha hj
  have hAs : 1 ≤ (20*V)^S := Nat.one_le_pow _ _ (by omega)
  have ULocal : (signal+9*ordinary+6)*A^6 ≤ U := calc
    _ ≤ (signal+9*ordinary+26)*A^(6+t) := Nat.mul_le_mul (by omega) (pwr 6 (by omega))
    _ ≤ _ := Nat.le_mul_of_pos_right _ hAs
  have UFull : 20*A^3*(20*V)^S ≤ U := Nat.mul_le_mul_right _
    (Nat.mul_le_mul (by omega) (pwr 3 (by omega)))
  exact actual_driver_budget_of_bounds driver hV hP hF ha q hn hm hb hc clockRows resourceRows
    localRows classSize allClasses used ULocal UFull

end HirschJournal.StageBudget
