import HirschJournal.AllowanceBudget
import HirschJournal.JoinFootprints

/-!
# Actual systems with a budgeted construction shape (§6)

The base constructor uses the exact initial system. The application
constructor joins the actual polygon driver to one physical system.
The local scheduler supplies its coordinate, row, and representative
bounds and the ancestry bound of the installed driver. The full input
row counts and inherited ancestry are computed by induction.
-/

noncomputable section

namespace HirschJournal.StageBudget

/-- The local data required to count an application. Every charge is stated
for the finite index actually used by the driver. -/
structure DriverCharge {Γ Δ Color Client : Type} {H G : ℕ}
    {scheduler clock : System Γ H} {resource : System Δ G}
    [Fintype Γ] [Fintype Color] [Fintype Client] [Nonempty Client]
    {P : ℕ} (driver : Driver.Data scheduler clock.normalized resource.normalized Color Client (Fin P × Bool))
    (V h extra signal ordinary Q : ℕ) (resourceShape : Shape) : Prop where
  schedulerUnique : scheduler.UniqueRequests
  windows : driver.q = Q
  colors : Fintype.card Color ≤ 4*V*Fintype.card resource.Coord+1
  coordinates : Fintype.card scheduler.Coord ≤ 4*V*Fintype.card Color*Fintype.card resource.Coord
  schedulerRows : Fintype.card scheduler.Row ≤
    P*(Fintype.card Color*Fintype.card resource.Coord *
      (signal+ordinary*(Fintype.card Color*Fintype.card resource.Coord+2)^2))
  localClasses : ∀ i, Fintype.card (driver.Class i) ≤ 2*V
  allClasses : Fintype.card ((i : Client) × driver.Class i) ≤ 2*V*Fintype.card resource.Coord
  used : ∀ row : driver.ResLabel, Fintype.card {i // 0 < (driver.resRows row).coefficients i} ≤
    resourceShape.support h extra

/-- The explicit recursive schedule applied to actual finite halfspace
systems. Geometry must supply the scheduler and its local charges. -/
inductive BuiltAt (J V h extra signal ordinary P Q : ℕ) :
    {Γ : Type} → {H : ℕ} → Shape → System Γ H → Prop
  | initial {Γ : Type} [Fintype Γ] (H : ℕ) (marks : Finset ℝ) (capacity : marks.card ≤ P) :
      BuiltAt J V h extra signal ordinary P Q (.base ⟨H, Fintype.card Γ⟩) (System.initialAt J Γ H marks)
  | application {Γ Δ Color Client : Type} [Fintype Γ] [Fintype Color] [Fintype Client] [Nonempty Client]
      {H G : ℕ} {scheduler clock physical : System Γ H} {resource : System Δ G}
      {clockShape resourceShape physicalShape : Shape}
      (clockBuilt : BuiltAt J V h extra signal ordinary P Q clockShape clock)
      (resourceBuilt : BuiltAt J V h extra signal ordinary P Q resourceShape resource)
      (physicalBuilt : BuiltAt J V h extra signal ordinary P Q physicalShape physical)
      (driver : Driver.Data scheduler clock.normalized resource.normalized Color Client (Fin P × Bool))
      (charge : DriverCharge driver V h extra signal ordinary Q resourceShape)
      (ancestry : ∀ r, (driver.system.rowAncestry r).card ≤
        max (clockShape.support h extra) (5 * resourceShape.support h extra) + 2*h + 6*H + extra) :
      BuiltAt J V h extra signal ordinary P Q (.application ⟨H, Fintype.card Γ⟩ clockShape resourceShape physicalShape)
        (driver.system.join physical)

/-- The coordinate count is determined before physical placements. -/
theorem BuiltAt.coordinatesAt {J : ℕ} {Γ : Type} {H V h extra signal ordinary P Q : ℕ} {shape : Shape} {s : System Γ H}
    (built : BuiltAt J V h extra signal ordinary P Q shape s) : Fintype.card s.Coord ≤ shape.coordsAt J V := by
  induction built with
  | @initial Γ inst H marks cap =>
    change Fintype.card (Fin (J+1) × InitialFloor.Word Γ H) ≤ (J+1) * (Fintype.card Γ+1)^H
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left (J+1) (SupportCount.word_count (Γ := Γ) H)
  | application _ _ _ driver charge ancestry hc hr hp =>
    rw [(System.join_counts ..).2, driver.coordinate_count]
    simp only [Shape.coordsAt]
    have hB := charge.colors.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (4*V) hr) _)
    have ha := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hB) hc
    have hs := charge.coordinates.trans (Nat.mul_le_mul (Nat.mul_le_mul_left (4*V) hB) hr)
    exact (Nat.add_le_add (Nat.add_le_add hs ha) hp).trans_eq (by ring)

/-- Appendix B. The size lower bound from the initial roots remains available
through the physical child at every assembly. -/
theorem BuiltAt.moreThan {J : ℕ} {Γ : Type} {H V h extra signal ordinary P Q : ℕ} {shape : Shape} {s : System Γ H}
    (built : BuiltAt J V h extra signal ordinary P Q shape s) : s.MoreThan J := by
  induction built with
  | @initial Γ inst H marks cap => exact System.initialAt_moreThan J Γ H marks
  | application _ _ _ driver charge ancestry _ _ hp => exact System.MoreThan.join driver.system _ hp

/-- Unique occurrence names survive the actual sequence of clock copies,
scheduler installation, and physical joins. -/
theorem BuiltAt.unique_requests {J : ℕ} {Γ : Type} {H V h extra signal ordinary P Q : ℕ}
    {shape : Shape} {s : System Γ H} (built : BuiltAt J V h extra signal ordinary P Q shape s) :
    ∀ inst : Fintype Γ, @System.UniqueRequests Γ inst H s := by
  induction built with
  | @initial Γ inst H marks cap =>
    intro use
    have same : use = inst := Subsingleton.elim _ _
    subst use
    exact InitialFloor.rootsWithCount_unique (J+1) Γ H
  | @application Γ Δ Color Client instΓ instColor instClient nonempty H G scheduler clock physical resource
      clockShape resourceShape physicalShape bc br bp driver charge ancestry hc hr hp =>
    intro use
    have same : use = instΓ := Subsingleton.elim _ _
    subst use
    exact System.join_unique_requests
      (driver.unique_requests charge.schedulerUnique ((System.normalized_unique_requests _).mpr (hc instΓ)))
      (hp instΓ)

/-- Normalization floors fit the support envelope's depth allowance. -/
theorem BuiltAt.ancestry_room {J : ℕ} {Γ : Type} {H V h extra signal ordinary P Q : ℕ}
    {shape : Shape} {s : System Γ H} (built : BuiltAt J V h extra signal ordinary P Q shape s)
    (room : 1 ≤ extra) : H+1 ≤ shape.support h extra := by
  cases built with
  | initial => exact le_rfl
  | application =>
    simp only [Shape.support]
    omega

/-- Every actual installed row obeys its shape's inherited ancestry bound. -/
theorem BuiltAt.ancestry {J : ℕ} {Γ : Type} {H V h extra signal ordinary P Q : ℕ}
    {shape : Shape} {s : System Γ H} (built : BuiltAt J V h extra signal ordinary P Q shape s) :
    ∀ (inst : Fintype Γ) (r : s.Row), (@System.rowAncestry Γ inst H s r).card ≤ shape.support h extra := by
  induction built with
  | @initial Γ inst H marks capacity =>
    intro use r
    have same : use = inst := Subsingleton.elim _ _
    subst use
    exact System.initialAt_ancestry J Γ H marks r
  | @application Γ Δ Color Client instΓ instColor instClient nonempty H G scheduler clock physical resource
      clockShape resourceShape physicalShape bc br bp driver charge ancestry ic ir ip =>
    intro use r
    have same : use = instΓ := Subsingleton.elim _ _
    subst use
    rw [System.join_ancestry_count]
    cases r with
    | inl r =>
      apply (ancestry r).trans
      apply Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right _ _) _) _
      exact le_max_right ..
    | inr r =>
      have old := ip instΓ r
      simp only [Shape.support]
      omega

/-- The previous call's bound remains available for every normalized row
used by the next polygon driver. -/
theorem BuiltAt.normalized_ancestry {J : ℕ} {Γ : Type} [Fintype Γ] {H V h extra signal ordinary P Q : ℕ}
    {shape : Shape} {s : System Γ H} (built : BuiltAt J V h extra signal ordinary P Q shape s)
    (room : 1 ≤ extra) (r : s.normalized.Row) :
    (s.normalized.rowAncestry r).card ≤ shape.support h extra :=
  s.normalized_ancestry_count (built.unique_requests inferInstance) (built.ancestry inferInstance)
    (built.ancestry_room room) r

/-- The systems of the main text use allowance two throughout. -/
abbrev Built (V h extra signal ordinary P Q : ℕ) {Γ : Type} {H : ℕ}
    (shape : Shape) (s : System Γ H) := BuiltAt 2 V h extra signal ordinary P Q shape s

namespace Built
export BuiltAt (initial application unique_requests ancestry_room ancestry normalized_ancestry)
end Built

theorem Built.coordinates {Γ : Type} {H V h extra signal ordinary P Q : ℕ} {shape : Shape}
    {s : System Γ H} (built : Built V h extra signal ordinary P Q shape s) :
    Fintype.card s.Coord ≤ shape.coords V := by
  simpa only [Shape.coordsAt_two] using built.coordinatesAt

theorem Built.three {Γ : Type} {H V h extra signal ordinary P Q : ℕ} {shape : Shape}
    {s : System Γ H} (built : Built V h extra signal ordinary P Q shape s) : s.Three :=
  built.moreThan

/-- There is at least one row in the numerical stage envelope when its
base capacity and constant are positive. -/
private theorem rows_pos {P Q U : ℕ} (hP : 1 ≤ P) (hU : 1 ≤ U) (shape : Shape) :
    1 ≤ shape.rows P Q U := by
  induction shape with
  | base => exact Nat.mul_pos hU hP
  | application sig clk res phys hc hr hp =>
    exact hp.trans (Nat.le_add_right ..)

/-- §§6 and B. A common multiplier `K` for the coordinate counts enlarges the
row budget by at most `K^(6+t)`. The ancestry recurrence does not involve `K`. -/
theorem BuiltAt.rows_scaled {Γ : Type} {J H V h t extra signal ordinary P Q K : ℕ}
    {shape : Shape} {s : System Γ H} (built : BuiltAt J V h extra signal ordinary P Q shape s)
    (hV : 1 ≤ V) (hP : 1 ≤ P) {fuel : ℕ} (fit : shape.Fits h V t fuel) (depth : fuel ≤ t)
    (hK : 1 ≤ K) (coordinateBound : ∀ sh : Shape, sh.Fits h V t t →
      sh.coordsAt J V ≤ K*(20*V)^coordExponent h t t) :
    Fintype.card s.Row ≤ shape.rows P Q (K^(6+t)*commonBudget V h t extra signal ordinary) := by
  let X := K*(20*V)^coordExponent h t t
  let A := K*coordFactor V h t
  let S := supportEnvelope h extra t t
  let U := K^(6+t)*commonBudget V h t extra signal ordinary
  have hX : 1 ≤ X := Nat.mul_pos hK (Nat.pow_pos (by omega))
  have hA : 1 ≤ A := Nat.mul_pos hK (factor_pos hV)
  have enlarge : X ≤ A := Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have value : U = (signal+9*ordinary+26)*A^(6+t)*(20*V)^S := by
    dsimp only [U,A,S,commonBudget]
    rw [mul_pow K (coordFactor V h t)]
    ring
  have localRoom : (signal+9*ordinary+6)*A^6 ≤ U := by
    rw [value]
    exact (Nat.mul_le_mul (by omega : signal+9*ordinary+6 ≤ signal+9*ordinary+26)
      (Nat.pow_le_pow_right hA (by omega : 6 ≤ 6+t))).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have fullRoom : 20*A^3*(20*V)^S ≤ U := by
    rw [value]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega : 20 ≤ signal+9*ordinary+26)
      (Nat.pow_le_pow_right hA (by omega : 3 ≤ 6+t)))
  have initRoom : 2*X ≤ U := by
    have power : A ≤ A^6 := (pow_one A).symm.le.trans (Nat.pow_le_pow_right hA (by decide))
    exact (Nat.mul_le_mul (by omega : 2 ≤ signal+9*ordinary+6) (enlarge.trans power)).trans localRoom
  have hU : 1 ≤ U := (show 1 ≤ 2*X from Nat.mul_pos (by decide) hX).trans initRoom
  have size {m : ℕ} (room : m ≤ X) : 2*(4*V*m+1) ≤ A := calc
    _ ≤ 2*(4*V*X+K) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ room) hK)
    _ = K*(2*(4*V*((20*V)^coordExponent h t t)+1)) := by dsimp [X]; ring
    _ ≤ A := Nat.mul_le_mul_left K (episode_factor hV le_rfl)
  induction built generalizing fuel with
  | @initial Γ inst H marks capacity =>
    have initial := (BuiltAt.initial (Γ := Γ) H marks capacity :
      BuiltAt J V h extra signal ordinary P Q _ _).coordinatesAt
    have coords := initial.trans (coordinateBound _ (fit.more depth))
    change Fintype.card ((Fin (J+1) × InitialFloor.Word Γ H) × Option (↑marks)) ≤ U*P
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_coe]
    calc
      _ ≤ X*(2*P) := Nat.mul_le_mul coords (by omega)
      _ = (2*X)*P := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ initRoom
  | @application Γ Δ Color Client instΓ instColor instClient nonempty H G scheduler clock physical resource
      clockShape resourceShape physicalShape bc br bp driver charge ancestry ic ir ip =>
    cases fit with
    | app fs fc fr fp =>
      have below := (Nat.le_succ _).trans depth
      let F := max (clockShape.rows P Q U) (resourceShape.rows P Q U)
      have hc : Fintype.card clock.Row ≤ F := (ic fc below).trans (le_max_left _ _)
      have hr : Fintype.card resource.Row ≤ F := (ir fr below).trans (le_max_right _ _)
      have hF : 1 ≤ F := (rows_pos hP hU clockShape).trans (le_max_left _ _)
      have n := bc.coordinatesAt.trans (coordinateBound _ (fc.more below))
      have m := br.coordinatesAt.trans (coordinateBound _ (fr.more below))
      have colorSize := size m
      have colors := charge.colors
      have classes : 2*V*Fintype.card resource.Coord ≤ A := by
        apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right V (by decide : 2 ≤ 4)))
        omega
      have driverRows := actual_driver_budget_of_bounds driver hV hP hF hA charge.windows
        (n.trans enlarge) (m.trans enlarge) (by omega) classes hc hr charge.schedulerRows
        charge.localClasses charge.allClasses (fun row => (charge.used row).trans ((fr.more below).support_le))
        localRoom fullRoom
      rw [(System.join_counts ..).1]
      change _ ≤ physicalShape.rows P Q U + (U*P+U*Q*F)
      exact (Nat.add_le_add driverRows (ip fp below)).trans_eq (Nat.add_comm _ _)

/-- Section 6 uses the original three-tree coordinate envelope. -/
theorem Built.rows {Γ : Type} {H V h t extra signal ordinary P Q : ℕ} {shape : Shape} {s : System Γ H}
    (built : Built V h extra signal ordinary P Q shape s) (hV : 1 ≤ V) (hP : 1 ≤ P)
    {fuel : ℕ} (fit : shape.Fits h V t fuel) (depth : fuel ≤ t) :
    Fintype.card s.Row ≤ shape.rows P Q (commonBudget V h t extra signal ordinary) := by
  simpa using built.rows_scaled hV hP fit depth (K := 1) (by decide) (fun sh fs => by
    simpa only [Shape.coordsAt_two, one_mul] using fs.coords_le hV)

/-- Appendix B. This is the row count of the installed finite system for
the variable root count, including the full and physical inputs. -/
theorem BuiltAt.rowsAt {Γ : Type} {J H V h t extra signal ordinary P Q : ℕ} {shape : Shape}
    {s : System Γ H} (built : BuiltAt J V h extra signal ordinary P Q shape s) (hV : 1 ≤ V)
    (hP : 1 ≤ P) {fuel : ℕ} (fit : shape.Fits h V t fuel) (depth : fuel ≤ t) :
    Fintype.card s.Row ≤ shape.rows P Q (commonBudgetAt J V h t extra signal ordinary) := by
  simpa only [commonBudgetAt, pow_mul] using built.rows_scaled hV hP fit depth
    (K := (J+1)^(2^t)) (Nat.one_le_pow _ _ (by omega)) (fun sh fs =>
      (fs.coordsAt_le J).trans (Nat.mul_le_mul_left _ (fs.coords_le hV)))

/-- The final row budget applies to the actual installed system once its
construction has the manuscript stage shape. -/
theorem built_stage_capped_rows {Γ : Type} {H V h k extra signal ordinary Q : ℕ}
    {s : System Γ H} (hV : 1 ≤ V) (hq : 1 ≤ Q)
    (built : Built V h extra signal ordinary (Q^(k+2)*Q) Q (stage (k+2) h V k ⟨0, 1⟩) s)
    (reserve : let U := commonBudget V h (k*(k+2)) extra signal ordinary
      (U+1)*(1+(k+2)*U)^k < Q) :
    Fintype.card s.Row + 3 ≤ (Q^(k+2))^2 := by
  have hP : 1 ≤ Q^(k+2)*Q := Nat.mul_pos (Nat.pow_pos hq) hq
  have fit := stage_fits (h := h) (t := k*(k+2)) hV (by omega : 0 < k+2)
    k 0 ⟨0, 1⟩ (by simp) (Signature.initial_within h V)
  exact (Nat.add_le_add_right (built.rows hV hP fit le_rfl) _).trans (capped_shape_rows hq reserve)

open Filter

/-- The stage reserves apply to the finite row index of every actual system
built with the required arrangement, on the same sequence of powers of L
used for the physical episode capacity. -/
theorem eventual_built_stages {L V r k extra signal ordinary : ℕ}
    (hL : 2 ≤ L) (hV : 1 ≤ V)
    (labelBudget : ((20 * V : ℕ) : ℝ) ≤ (L : ℝ) ^ (4 / (r : ℝ)))
    (small : ((k : ℝ) + 1) * (((k : ℝ) + 3) * (4 * (exponentSlope (k*(k+2)) : ℝ) / r)) < 1) :
    ∀ᶠ j : ℕ in atTop,
      let R := k+2
      let Q := L^j
      let h := (R+1)*j
      let N := Q^R
      let P := N*Q
      (stage R h V k ⟨0, 1⟩).demand V N N ≤ P ∧
        ∀ {Γ : Type} {H : ℕ} (s : System Γ H),
          Built V h extra signal ordinary P Q (stage R h V k ⟨0, 1⟩) s →
          Fintype.card s.Row + 3 ≤ N^2 := by
  filter_upwards [eventual_stage_reserves (extra := extra) (signal := signal) (ordinary := ordinary)
    hL hV labelBudget small] with j bounds
  dsimp only at bounds ⊢
  refine ⟨bounds.1, ?_⟩
  intro Γ H s built
  have hQ : 1 ≤ L^j := Nat.one_le_pow _ _ (by omega)
  have hP : 1 ≤ (L^j)^(k+2)*(L^j) := Nat.mul_pos (Nat.pow_pos hQ) hQ
  have fit := stage_fits (h := (k+2+1)*j) (t := k*(k+2)) hV (by omega : 0 < k+2)
    k 0 ⟨0, 1⟩ (by simp) (Signature.initial_within _ _)
  exact (Nat.add_le_add_right (built.rows hV hP fit le_rfl) _).trans bounds.2

end HirschJournal.StageBudget
