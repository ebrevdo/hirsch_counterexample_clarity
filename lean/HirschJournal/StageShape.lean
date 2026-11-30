import HirschJournal.StageEnvelope

/-!
# Capacities and row counts of the recursive construction (§6)

Each initialized full input starts with N episodes. The single physical
input receives the list produced by the current driver.
-/

noncomputable section
open scoped BigOperators

namespace HirschJournal.StageBudget

def Shape.demand (V N : ℕ) : Shape → ℕ → ℕ
  | .base _, incoming => incoming
  | .application _ clk res phys, incoming =>
    let children := incoming * (2*(4*V*res.coords V+1))
    max (max incoming (clk.demand V N N)) (max (res.demand V N N) (phys.demand V N children))

theorem Shape.Fits.demand_le {h V t fuel N : ℕ} {shape : Shape} (hV : 1 ≤ V)
    (within : fuel ≤ t) (fit : shape.Fits h V t fuel) :
    ∀ incoming, shape.demand V N incoming ≤ max incoming N * (coordFactor V h t)^fuel := by
  induction fit with
  | @base fuel sig fs =>
    intro incoming
    have hp : 1 ≤ (coordFactor V h t)^fuel := Nat.one_le_pow _ _
      (factor_pos (h := h) (t := t) hV)
    change incoming ≤ _
    exact (le_max_left _ _).trans (Nat.le_mul_of_pos_right _ hp)
  | @app fuel sig clk res phys fs fc fr fp ic ir ip =>
    intro incoming
    let A := coordFactor V h t
    have ha : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
    have hap : 1 ≤ A^(fuel + 1) := Nat.one_le_pow _ _ ha
    have hg : 2*(4*V*res.coords V+1) ≤ A :=
      episode_factor hV ((fr.more (by omega : fuel ≤ t)).coords_le hV)
    have hpower : A^fuel ≤ A^(fuel+1) := Nat.pow_le_pow_right ha (Nat.le_succ _)
    have hfull : max N N * A^fuel ≤ max incoming N * A^(fuel+1) :=
      Nat.mul_le_mul (by rw [max_self]; exact le_max_right ..) hpower
    have hphysical : max (incoming*(2*(4*V*res.coords V+1))) N ≤ max incoming N*A :=
      max_le (Nat.mul_le_mul (le_max_left ..) hg)
        ((le_max_right incoming N).trans (Nat.le_mul_of_pos_right _ ha))
    apply max_le
    · exact max_le ((le_max_left _ _).trans (Nat.le_mul_of_pos_right _ hap))
        ((ic (by omega) N).trans hfull)
    · exact max_le ((ir (by omega) N).trans hfull) (calc
          _ ≤ max (incoming*(2*(4*V*res.coords V+1))) N*A^fuel := ip (by omega) _
          _ ≤ (max incoming N*A)*A^fuel := Nat.mul_le_mul_right _ hphysical
          _ = _ := by rw [pow_succ', Nat.mul_assoc])

/-- For the actual recursive stage arrangement, the common budget bounds
every requested list size by N times the uniform growth reserve. -/
theorem stage_demand {h V R t k N extra signal ordinary : ℕ} (hV : 1 ≤ V) (hR : 0 < R)
    (room : k*R ≤ t) :
    (stage R h V k ⟨0, 1⟩).demand V N N ≤ N * commonBudget V h t extra signal ordinary := by
  let A := coordFactor V h t
  let U := commonBudget V h t extra signal ordinary
  have fit := stage_fits hV hR k 0 ⟨0, 1⟩ (by simpa using room) (Signature.initial_within h V)
  have hle := fit.demand_le hV room (N := N) N
  rw [max_self] at hle
  apply hle.trans
  have hgrowth : A^(k*R) ≤ U := by
    simpa only [Finset.prod_const, Finset.card_range, A, U] using
      episode_growth_reserve (extra := extra) (signal := signal) (ordinary := ordinary)
        (h := h) hV room (fun _ => A) (fun _ _ => le_rfl)
  exact Nat.mul_le_mul_left _ hgrowth

/-- The row envelope installed by a shape counts only the recursively
installed physical child. Its other two inputs are charged by window rows. -/
def Shape.rows (P Q U : ℕ) : Shape → ℕ
  | .base _ => U*P
  | .application _ clk res phys =>
    phys.rows P Q U + (U*P + U*Q*max (clk.rows P Q U) (res.rows P Q U))

def stageRows (R P Q U : ℕ) : ℕ → ℕ
  | 0 => U*P
  | k+1 =>
    let F := stageRows R P Q U k
    F + R*(U*P+U*Q*F)

theorem split_row_envelope {h V P Q U F : ℕ} {sig : Signature} {clock resource : Shape}
    (hc : clock.rows P Q U ≤ F) (hr : resource.rows P Q U ≤ F) (length : ℕ) :
    (Shape.split h V sig clock resource length).rows P Q U ≤ F + length*(U*P+U*Q*F) := by
  induction length with
  | zero => simpa [Shape.split] using hc
  | succ length ih =>
    change (Shape.split h V sig clock resource length).rows P Q U +
      (U*P+U*Q*max (clock.rows P Q U) (resource.rows P Q U)) ≤ _
    have hstep : U*P+U*Q*max (clock.rows P Q U) (resource.rows P Q U) ≤ U*P+U*Q*F :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (max_le hc hr)) _
    exact (Nat.add_le_add ih hstep).trans_eq (by rw [Nat.succ_mul, Nat.add_assoc])

theorem shape_rows_le_stageRows (R h V P Q U : ℕ) :
    ∀ k signature, (stage R h V k signature).rows P Q U ≤ stageRows R P Q U k := by
  intro k
  induction k with
  | zero => exact fun _ => le_rfl
  | succ k ih =>
    intro signature
    exact split_row_envelope (ih signature) (ih (signature.advance h V)) R

theorem stageRows_recurrence {R P Q U : ℕ} (qpos : 1 ≤ Q) (j : ℕ) :
    stageRows R P Q U (j+1) + P ≤ (1+R*U*Q)*(stageRows R P Q U j+P) := by
  let F := stageRows R P Q U j
  change F+R*(U*P+U*Q*F)+P ≤ (1+R*U*Q)*(F+P)
  calc
    _ ≤ F+R*(U*Q*P+U*Q*F)+P := by
      have hmul : U*P ≤ U*Q*P :=
        Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_left U qpos)
      gcongr
    _ = _ := by ring

/-- The actual recursive arrangement has room for the cap and time rows
once the residual common-budget factor is below Q. -/
theorem capped_shape_rows {h V Q k U : ℕ}
    (hq : 1 ≤ Q) (reserve : (U+1)*(1+(k+2)*U)^k < Q) :
    let R := k+2
    let P := Q^R*Q
    ((stage R h V k ⟨0, 1⟩).rows P Q U) + 3 ≤ (Q^R)^2 := by
  dsimp only
  exact (Nat.add_le_add_right (shape_rows_le_stageRows (k+2) h V _ Q U k ⟨0, 1⟩) _).trans
    (cappedRows_le_square hq (stageRows (k+2) (Q^(k+2)*Q) Q U) le_rfl
      (stageRows_recurrence hq) reserve)

open Filter

/-- Choose Q along powers of L. The same integer common budget gives both
the episode capacity and the row reserve needed before applying the cap. -/
theorem eventual_stage_reserves {L V r k extra signal ordinary : ℕ}
    (hL : 2 ≤ L) (hV : 1 ≤ V)
    (labelBudget : ((20 * V : ℕ) : ℝ) ≤ (L : ℝ) ^ (4 / (r : ℝ)))
    (small : ((k : ℝ) + 1) * (((k : ℝ) + 3) * (4 * (exponentSlope (k*(k+2)) : ℝ) / r)) < 1) :
    ∀ᶠ j : ℕ in atTop,
      let R := k+2
      let t := k*R
      let Q := L^j
      let h := (R+1)*j
      let U := commonBudget V h t extra signal ordinary
      let N := Q^R
      let P := N*Q
      (stage R h V k ⟨0, 1⟩).demand V N N ≤ P ∧
        ((stage R h V k ⟨0, 1⟩).rows P Q U) + 3 ≤ N^2 := by
  let R := k+2
  let t := k*R
  let Q (j : ℕ) := L^j
  let h (j : ℕ) := (R+1)*j
  let U (j : ℕ) := commonBudget V (h j) t extra signal ordinary
  let exp : ℝ := (4*(exponentSlope t : ℝ)/r)
  let C := ((signal+9*ordinary+26 : ℕ) : ℝ) * ((20*V : ℕ) : ℝ)^exponentConstant t extra
  have hpos : 0 < L := by omega
  have exp_nonneg : 0 ≤ ((R+1 : ℕ) : ℝ)*exp := by positivity
  have small_exp : ((k : ℝ)+1) * (((R+1 : ℕ) : ℝ)*exp) < 1 := by
    simpa [R, t, exp, add_assoc] using small
  have unbounded : Tendsto Q atTop atTop := by
    apply tendsto_atTop.mpr
    intro stop
    exact Filter.eventually_atTop.mpr ⟨stop, fun j hj => hj.trans (Nat.lt_pow_self hL).le⟩
  have exponent_bound : ∀ j, (U j : ℝ) ≤ C * (Q j : ℝ)^(((R+1 : ℕ) : ℝ)*exp) := by
    intro j
    have hpow : ((L ^ h j : ℕ) : ℝ) ^ exp = (Q j : ℝ)^(((R+1 : ℕ) : ℝ)*exp) := by
      dsimp [Q, h]
      rw [Nat.mul_comm (R+1) j, pow_mul, Nat.cast_pow,
        ← Real.rpow_natCast (((L^j : ℕ) : ℝ)), ← Real.rpow_mul (Nat.cast_nonneg _)]
    exact (common_budget_power hpos labelBudget).trans_eq (congrArg (C * ·) hpow)
  have eventually := eventualBudgetReserve R k (C := C) (by positivity) exp_nonneg small_exp
    Q U unbounded (Filter.Eventually.of_forall exponent_bound)
  filter_upwards [eventually] with j reserve
  have hQ : 1 ≤ Q j := Nat.one_le_pow j L hpos
  have hfactor : 1 ≤ (1+R*U j)^k := Nat.one_le_pow _ _ (by omega)
  have hsmall : U j < Q j := lt_of_le_of_lt
    ((Nat.le_succ (U j)).trans (Nat.le_mul_of_pos_right _ hfactor)) reserve
  refine ⟨?_, capped_shape_rows hQ reserve⟩
  exact (stage_demand (h := h j) (V := V) (R := R) (t := t) (k := k) (N := Q j^R)
    hV (by simp [R]) le_rfl).trans (Nat.mul_le_mul_left _ hsmall.le)

/-- The accuracy can be fixed before the choice of the site alphabet. -/
theorem choose_accuracy (k : ℕ) :
    ∃ r : ℕ, 2 ≤ r ∧
      ((k : ℝ) + 1) * (((k : ℝ) + 3) * (4 * (exponentSlope (k*(k+2)) : ℝ) / r)) < 1 := by
  let a := (k+1)*(k+3)*4*exponentSlope (k*(k+2))
  refine ⟨a+2, by omega, ?_⟩
  have pos : (0 : ℝ) < ((a+2 : ℕ) : ℝ) := by positivity
  have split : ((k : ℝ) + 1) * (((k : ℝ) + 3) *
      (4 * (exponentSlope (k*(k+2)) : ℝ) / ((a+2 : ℕ) : ℝ))) =
      (a : ℝ) / ((a+2 : ℕ) : ℝ) := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    congr 1
    simp [a]
    ring
  rw [split, div_lt_one pos]
  exact_mod_cast (show a < a+2 by omega)

end HirschJournal.StageBudget
