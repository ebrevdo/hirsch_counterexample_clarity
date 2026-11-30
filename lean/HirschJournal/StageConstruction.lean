import HirschJournal.BuiltStage
import HirschJournal.LayoutCounts

/-!
# Assembling the stage from one geometric invocation (§§2, 6)

A full input starts from the fixed episode list. The one physical input
receives the smaller list selected by the actual driver. Induction on
the stage and then on the remaining physical splits assembles the systems.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

theorem letter_count (Label Alpha : Type) [Fintype Label] [Fintype Alpha] :
    Fintype.card (Letter Label Alpha) =
      Fintype.card Label + 4*Fintype.card Label*Fintype.card Alpha := by
  rw [← Fintype.card_congr (Letter.proxyTypeEquiv Label Alpha)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_bool, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id]
  ring

end HirschJournal.Scheduler.Layout

namespace HirschJournal.StageBudget

open Scheduler.Layout (Letter letter_count)

/-- A single geometric call installs an actual driver on finite systems and
assigns at most two physical intervals per parent's color. -/
structure Invocation {Γ Δ : Type} [Fintype Γ] {H G : ℕ}
    {P Q V h extra signal ordinary n fullCost : ℕ}
    (clock : System Γ H) (resource : System Δ G) (clockShape resourceShape : Shape)
    (parents : Fin n → Episode) (allowance : ℕ := 2) where
  Color : Type
  Client : Type
  [finiteColor : Fintype Color]
  [finiteClient : Fintype Client]
  [clientExists : Nonempty Client]
  scheduler : System Γ H
  driver : Driver.Data scheduler clock.normalized resource.normalized Color Client (Fin P × Bool)
  charge : DriverCharge driver V h extra signal ordinary Q resourceShape
  ancestry : ∀ r, (driver.system.rowAncestry r).card ≤
    max (clockShape.support h extra) (5 * resourceShape.support h extra) + 2*h + 6*H + extra
  m : ℕ
  children : Fin m → Episode
  separated : Episode.Separated children
  growth : m ≤ n * (2 * Fintype.card Color)
  extracts : driver.system.Extracts parents children Q fullCost allowance

attribute [instance] Invocation.finiteColor Invocation.finiteClient Invocation.clientExists

/-- The precise local geometry needed by the stage induction. Both old
systems are supplied on the fixed full list, with their certificates.
The invocation may choose its scheduler, overlap positions, and scales. -/
def Geometry (Label : Type) [Fintype Label] (P Q h extra signal ordinary : ℕ)
    {N : ℕ} (full : Fin N → Episode) (allowance : ℕ := 2) : Prop :=
  ∀ (Γ : Type) [Fintype Γ] (H : ℕ)
    (clock : System Γ H) (resource : System (Letter Label Γ) (h+2*H))
    (clockShape resourceShape : Shape),
    BuiltAt allowance (Fintype.card Label) h extra signal ordinary P Q clockShape clock →
    BuiltAt allowance (Fintype.card Label) h extra signal ordinary P Q resourceShape resource →
    ∀ D, clock.Hard full D allowance → resource.Hard full D allowance →
    ∀ n (parents : Fin n → Episode), Episode.Separated parents → n ≤ P →
    Nonempty (Invocation (P := P) (Q := Q) (V := Fintype.card Label) (h := h) (extra := extra)
      (signal := signal) (ordinary := ordinary) (fullCost := N*D) clock resource clockShape resourceShape parents allowance)

theorem Shape.demandAt_monotone (allowance V N : ℕ) (shape : Shape) :
    Monotone (shape.demandAt allowance V N) := by
  induction shape with
  | base => intro a b hab; exact hab
  | application sig clk res phys hc hr hp =>
    intro a b hab
    apply max_le_max (max_le_max hab le_rfl)
    apply max_le_max le_rfl
    exact hp (Nat.mul_le_mul_right _ hab)

theorem Shape.le_demandAt (allowance V N : ℕ) (shape : Shape) (incoming : ℕ) :
    incoming ≤ shape.demandAt allowance V N incoming := by
  cases shape with
  | base => exact le_rfl
  | application =>
    exact (le_max_left _ _).trans (le_max_left _ _)

theorem Shape.demand_monotone (V N : ℕ) (shape : Shape) : Monotone (shape.demand V N) := by
  intro a b le
  simpa only [Shape.demandAt_two] using shape.demandAt_monotone 2 V N le

theorem Shape.le_demand (V N : ℕ) (shape : Shape) (incoming : ℕ) :
    incoming ≤ shape.demand V N incoming := by
  simpa only [Shape.demandAt_two] using shape.le_demandAt 2 V N incoming

/-- From the single-call geometry and the checked list capacity, build the
actual system of every stage. The row certificate retains the recursively
installed driver and physical system. -/
theorem build_of_geometry_at {allowance : ℕ} {Label : Type} [Fintype Label] {P Q R h extra signal ordinary : ℕ}
    (qpos : 0 < Q) (full : Fin (Q^R) → Episode) (separatedFull : Episode.Separated full)
    (invoke : Geometry Label P Q h extra signal ordinary full allowance) :
    ∀ k (Γ : Type) [Fintype Γ] (H n : ℕ) (episodes : Fin n → Episode),
      Episode.Separated episodes →
      let shape := stage R h (Fintype.card Label) k ⟨H, Fintype.card Γ⟩
      shape.demandAt allowance (Fintype.card Label) (Q^R) n ≤ P →
      ∃ s : System Γ H,
        BuiltAt allowance (Fintype.card Label) h extra signal ordinary P Q shape s ∧
        s.Hard episodes ((Q^R)^k) allowance := by
  let V := Fintype.card Label
  let N := Q^R
  intro k
  induction k with
  | zero =>
    intro Γ finiteΓ H n episodes sep
    dsimp only
    intro room
    let marks := System.episodeMarks episodes
    have count : marks.card ≤ n := Finset.card_image_le.trans (by simp)
    have within : marks.card ≤ P := count.trans room
    exact ⟨System.initialAt allowance Γ H marks, .initial H marks within,
      System.initialAt_hard allowance Γ H episodes⟩
  | succ k previous =>
    intro Γ finiteΓ H
    let initial : Signature := ⟨H, Fintype.card Γ⟩
    let clkShape := stage R h V k initial
    let resShape := stage R h V k (initial.advance h V)
    let D := N^k
    suffices chain : ∀ length ≤ R, ∀ n (episodes : Fin n → Episode), Episode.Separated episodes →
        let shape := Shape.split h V initial clkShape resShape length
        shape.demandAt allowance V N n ≤ P →
        ∃ s : System Γ H, BuiltAt allowance V h extra signal ordinary P Q shape s ∧
          s.Hard episodes (Q^length*D) allowance by
      intro n episodes sep
      dsimp only
      intro room
      obtain ⟨s, built, hard⟩ := chain R le_rfl n episodes sep room
      refine ⟨s, built, ?_⟩
      simpa only [N, D, pow_succ'] using hard
    intro length
    induction length with
    | zero =>
      intro within n episodes sep
      dsimp only
      intro room
      obtain ⟨s, built, hard⟩ := previous Γ H n episodes sep room
      exact ⟨s, built, by simpa only [pow_zero, one_mul] using hard⟩
    | succ length ih =>
      intro within n episodes sep
      dsimp only
      intro room
      let physShape := Shape.split h V initial clkShape resShape length
      let childrenBound := n*(2*(4*V*resShape.coordsAt allowance V+1))
      have hroom : max (max n (clkShape.demandAt allowance V N N))
          (max (resShape.demandAt allowance V N N) (physShape.demandAt allowance V N childrenBound)) ≤ P := room
      have clockRoom := (le_max_right n (clkShape.demandAt allowance V N N)).trans
        ((le_max_left _ _).trans hroom)
      have resourceRoom := (le_max_left (resShape.demandAt allowance V N N) (physShape.demandAt allowance V N childrenBound)).trans
        ((le_max_right _ _).trans hroom)
      have incoming := (le_max_left n (clkShape.demandAt allowance V N N)).trans
        ((le_max_left _ _).trans hroom)
      obtain ⟨clock, clockBuilt, clockHard⟩ := previous Γ H N full separatedFull clockRoom
      have sig_eq : (Signature.mk (h+2*H) (Fintype.card (Letter Label Γ))) = initial.advance h V := by
        rw [letter_count]
        rfl
      have hresShape : stage R h V k ⟨h+2*H, Fintype.card (Letter Label Γ)⟩ = resShape :=
        congrArg (stage R h V k) sig_eq
      have resRoom : (stage R h V k ⟨h+2*H, Fintype.card (Letter Label Γ)⟩).demandAt allowance V N N ≤ P :=
        hresShape.symm ▸ resourceRoom
      obtain ⟨resource, rawBuilt, resourceHard⟩ := previous (Letter Label Γ) (h+2*H) N full separatedFull resRoom
      have resourceBuilt : BuiltAt allowance V h extra signal ordinary P Q resShape resource := hresShape ▸ rawBuilt
      obtain ⟨call⟩ := invoke Γ H clock resource clkShape resShape clockBuilt resourceBuilt D
        clockHard resourceHard n episodes sep incoming
      have mBound : call.m ≤ childrenBound :=
        call.growth.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (call.charge.colors.trans (Nat.add_le_add_right
            (Nat.mul_le_mul_left _ resourceBuilt.coordinatesAt) _))))
      have physRoom : physShape.demandAt allowance V N call.m ≤ P :=
        ((physShape.demandAt_monotone allowance V N) mBound).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hroom))
      obtain ⟨physical, physicalBuilt, physicalHard⟩ :=
        ih (by omega) call.m call.children call.separated physRoom
      have paid : Q*(Q^length*D) ≤ N*D := by
        rw [← Nat.mul_assoc, ← pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right qpos within)
      refine ⟨call.driver.system.join physical, .application clockBuilt resourceBuilt physicalBuilt call.driver
        call.charge call.ancestry, ?_⟩
      rw [pow_succ', Nat.mul_assoc]
      exact System.hard_join_of_extracts call.extracts physicalHard paid

/-- §2 uses the stage construction at allowance two. -/
theorem build_of_geometry {Label : Type} [Fintype Label] {P Q R h extra signal ordinary : ℕ}
    (qpos : 0 < Q) (full : Fin (Q^R) → Episode) (separatedFull : Episode.Separated full)
    (invoke : Geometry Label P Q h extra signal ordinary full) :
    ∀ k (Γ : Type) [Fintype Γ] (H n : ℕ) (episodes : Fin n → Episode),
      Episode.Separated episodes →
      let shape := stage R h (Fintype.card Label) k ⟨H, Fintype.card Γ⟩
      shape.demand (Fintype.card Label) (Q^R) n ≤ P →
      ∃ s : System Γ H,
        Built (Fintype.card Label) h extra signal ordinary P Q shape s ∧
        s.Hard episodes ((Q^R)^k) := by
  intro k Γ _ H n episodes separated
  dsimp only
  intro room
  exact build_of_geometry_at (allowance := 2) qpos full separatedFull invoke k Γ H n episodes
    separated (by simpa only [Shape.demandAt_two] using room)

open Filter

/-- Along the permitted powers of L, the geometric invocation alone
supplies systems with both the target episode cost and the final row
reserve. -/
theorem eventual_hard_system_of_geometry {Label : Type} [Fintype Label] {L r k extra signal ordinary : ℕ}
    (hL : 2 ≤ L) (hV : 1 ≤ Fintype.card Label)
    (labelBudget : ((20 * Fintype.card Label : ℕ) : ℝ) ≤ (L : ℝ) ^ (4 / (r : ℝ)))
    (small : ((k : ℝ) + 1) * (((k : ℝ) + 3) * (4 * (exponentSlope (k*(k+2)) : ℝ) / r)) < 1)
    (full : ∀ j : ℕ, Fin ((L^j)^(k+2)) → Episode)
    (separated : ∀ j, Episode.Separated (full j))
    (invoke : ∀ᶠ j : ℕ in atTop, let Q := L^j
      Geometry Label (Q^(k+2)*Q) Q ((k+3)*j) extra signal ordinary (full j)) :
    ∀ᶠ j : ℕ in atTop, let N := (L^j)^(k+2)
      ∃ s : System (Fin 1) 0, s.Three ∧ s.Hard (full j) (N^k) ∧ Fintype.card s.Row + 3 ≤ N^2 := by
  have reserves := eventual_built_stages (extra := extra) (signal := signal) (ordinary := ordinary)
    hL hV labelBudget small
  filter_upwards [invoke, reserves] with j geometry budget
  let Q := L^j
  let h := (k+3)*j
  let P := Q^(k+2)*Q
  have hQ : 0 < Q := Nat.pow_pos (by omega : 0 < L)
  obtain ⟨system, built, hard⟩ :=
    build_of_geometry (P := P) (Q := Q) (R := k+2) (h := h)
      hQ (full j) (separated j) geometry k (Fin 1) 0 _ (full j) (separated j) (by
        simpa only [Fintype.card_fin, Q, h] using budget.1)
  exact ⟨system, built.three, hard, budget.2 system (by simpa only [Fintype.card_fin] using built)⟩

end HirschJournal.StageBudget
