import HirschJournal.Allowance
import HirschJournal.RequestFootprints
import HirschJournal.StageShape

/-!
# Initial trees and recursive counts at variable allowance (Appendix B)

Each initial tree contributes one retained coordinate and one copy of
the word-indexed floor rows. The allowance affects the subsequent counts
through the coordinate counts. Each initial row still uses one path.
-/

noncomputable section
open Set AffineMap

namespace HirschJournal.System

/-- The construction and the base row labels specialize to those of §2. -/
theorem initialAt_two (Γ : Type) [Fintype Γ] (H : ℕ) (marks : Finset ℝ) :
    initialAt 2 Γ H marks = initial Γ H marks := rfl

/-- Appendix B. The `J+1` disjoint trees certify the size invariant
needed by the endpoint and supported-row arguments. -/
theorem initialAt_moreThan (J : ℕ) (Γ : Type) [Fintype Γ] (H : ℕ) (marks : Finset ℝ) :
    (initialAt J Γ H marks).MoreThan J := by
  intro U finite serves
  change Set (Fin (J+1) × InitialFloor.Word Γ H) at U
  let _ : Fintype U := finite
  exact InitialFloor.rootsWithCount_retained serves

/-- Appendix B. All coordinates and all labeled rows of the initial
system are counted before any redundancy is removed. -/
theorem initialAt_counts (J : ℕ) (Γ : Type) [Fintype Γ] (H : ℕ) (marks : Finset ℝ) :
    Fintype.card (initialAt J Γ H marks).Coord = (J+1)*Fintype.card (InitialFloor.Word Γ H) ∧
      Fintype.card (initialAt J Γ H marks).Row =
        (J+1)*Fintype.card (InitialFloor.Word Γ H)*(marks.card+1) := by
  classical
  change Fintype.card (Fin (J+1) × InitialFloor.Word Γ H) = _ ∧
    Fintype.card ((Fin (J+1) × InitialFloor.Word Γ H) × Option (↑marks)) = _
  simp [Fintype.card_prod, Fintype.card_option]

/-- Appendix B. A single initial row has at most one request path regardless
of how many trees were installed. -/
theorem initialAt_ancestry (J : ℕ) (Γ : Type) [Fintype Γ] (H : ℕ) (marks : Finset ℝ)
    (r : (initialAt J Γ H marks).Row) : ((initialAt J Γ H marks).rowAncestry r).card ≤ H+1 := by
  classical
  let system := initialAt J Γ H marks
  have unique : system.UniqueRequests := InitialFloor.rootsWithCount_unique (J+1) Γ H
  have one : (system.rows r).positiveNames = {r.1} := by
    change (Fin (J+1) × InitialFloor.Word Γ H) × Option (↑marks) at r
    change (InitialFloor.row marks r).positiveNames = {r.1}
    ext i
    simp only [BlockingRow.positiveNames, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    by_cases equal : i = r.1 <;> simp [InitialFloor.row, equal]
  change (Request.ancestorNames H system.roots (system.rows r).positiveNames).card ≤ H+1
  rw [one]
  exact Request.singleton_ancestor_count H system.roots unique r.1

private theorem initialAt_no_chord {J H : ℕ} {Γ : Type} [Fintype Γ]
    [DecidableEq (Fin (J+1) × InitialFloor.Word Γ H)] {marks : Finset ℝ}
    {m : ℝ} (member : m ∈ marks) {p q : Point (Fin (J+1) × InitialFloor.Word Γ H)}
    (left : p.1 < m) (right : m < q.1) :
    ¬ segment ℝ p q ⊆ {x | QualifiesAt J (InitialFloor.rootsWithCount (J+1) Γ H)
      (InitialFloor.row marks) x} := by
  classical
  intro chord
  obtain ⟨_, _, hp, _, _⟩ := chord (left_mem_segment ℝ p q)
  obtain ⟨_, _, hq, _, _⟩ := chord (right_mem_segment ℝ p q)
  let t := (m-p.1)/(q.1-p.1)
  have den := sub_pos.mpr (left.trans right)
  have ht : 0 < t := div_pos (sub_pos.mpr left) den
  have ht' : t < 1 := (div_lt_one den).mpr (by linarith)
  have product : t*(q.1-p.1) = m-p.1 := div_mul_cancel₀ _ den.ne'
  have time : (1-t)*p.1+t*q.1 = m := by linarith only [product]
  let x := lineMap p q t
  obtain ⟨U, inst, cert⟩ := chord (lineMap_mem_segment ℝ p q ⟨ht.le, ht'.le⟩)
  let _ : Fintype U := inst
  have served : Viable (InitialFloor.rootsWithCount (J+1) Γ H) U := cert.2.1
  have size := InitialFloor.rootsWithCount_retained served
  obtain ⟨r,_,tight⟩ := exists_tightSupported_of_certifiesAt cert (by omega)
  change (InitialFloor.row marks r).slack x = 0 at tight
  rw [InitialFloor.row_slack, sub_eq_zero] at tight
  have hx := (InitialFloor.feasible_iff marks x).mp cert.1 r.1
  have contact : x.2 r.1 = InitialFloor.floor marks x.1 :=
    le_antisymm (tight.trans_le (InitialFloor.arm_le_floor
      (by cases r.2 <;> simp [InitialFloor.marksThrough]) _)) hx
  dsimp only [x] at contact
  rw [fst_lineMap, lineMap_apply_ring, time, snd_lineMap, lineMap_apply_module] at contact
  change (1-t)*p.2 r.1 + t*q.2 r.1 = _ at contact
  have ends := add_le_add
    (mul_le_mul_of_nonneg_left ((InitialFloor.feasible_iff _ _).mp hp r.1) (by linarith : 0 ≤ 1-t))
    (mul_le_mul_of_nonneg_left ((InitialFloor.feasible_iff _ _).mp hq r.1) ht.le)
  have strict := InitialFloor.strict_at_mark member left right ht ht' time
  linarith only [contact, ends, strict]

/-- Appendix B. The marked initial system costs one break per episode
for every allowance, with the same midpoints used in §2. -/
theorem initialAt_hard (J : ℕ) (Γ : Type) [Fintype Γ] (H : ℕ) {N : ℕ}
    (episodes : Fin N → Episode) : HardAt J (initialAt J Γ H (episodeMarks episodes)) episodes 1 := by
  classical
  intro i p path crosses
  by_contra! small
  obtain ⟨m,member,left,right⟩ := marks_inside episodes i
  obtain ⟨f, agrees⟩ := path.affine p ⟨le_rfl,le_rfl⟩ (by omega)
  have ends t (ht : t ∈ p.interval) : (f t).1 = path.time t := congrArg Prod.fst (agrees ht).symm
  have sl : p.left ∈ p.interval := ⟨le_rfl,p.left_lt_right.le⟩
  have sr : p.right ∈ p.interval := ⟨p.left_lt_right.le,le_rfl⟩
  let system := initialAt J Γ H (episodeMarks episodes)
  have segment_ok : segment ℝ (f p.left) (f p.right) ⊆
      {x | QualifiesAt J system.roots system.rows x} := by
    rw [← image_segment]
    rintro x ⟨t, ht, rfl⟩
    have bound : t ∈ p.interval := by simpa [segment_eq_Icc p.left_lt_right.le, Passage.interval] using ht
    exact agrees bound ▸ path.qualifying t bound
  rcases crosses.2 with ⟨a,b⟩ | ⟨a,b⟩
  · exact initialAt_no_chord (J := J) (Γ := Γ) (H := H) member
      ((ends _ sl).trans a ▸ left) ((ends _ sr).trans b ▸ right) segment_ok
  · rw [segment_symm] at segment_ok
    exact initialAt_no_chord (J := J) (Γ := Γ) (H := H) member
      ((ends _ sr).trans b ▸ left) ((ends _ sl).trans a ▸ right) segment_ok

end HirschJournal.System

namespace HirschJournal.StageBudget

/-- Appendix B. The same coordinate recurrence as §6, with `J+1`
initial roots at every leaf of the construction. -/
def Shape.coordsAt (J V : ℕ) : Shape → ℕ
  | .base sig => (J+1)*(sig.alphabet+1)^sig.height
  | .application _ clock resource physical =>
    let B := 4*V*(coordsAt J V resource)+1
    coordsAt J V physical + 2*B*coordsAt J V clock + 4*V*B*coordsAt J V resource

theorem Shape.coordsAt_two (V : ℕ) (shape : Shape) : shape.coordsAt 2 V = shape.coords V := by
  induction shape <;> simp_all [Shape.coordsAt, Shape.coords]

/-- Appendix B. One application is quadratic in the input coordinate
counts. Hence a branch with at most `fuel` applications raises the
initial multiplicative cost to the power `2^fuel`. -/
theorem Shape.Fits.coordsAt_le {h V t fuel : ℕ} {shape : Shape}
    (fit : shape.Fits h V t fuel) (J : ℕ) :
    shape.coordsAt J V ≤ (J+1)^(2^fuel)*shape.coords V := by
  induction fit with
  | @base fuel sig fs =>
    have base : J+1 ≤ (J+1)^(2^fuel) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < J+1)
        (Nat.one_le_pow fuel 2 (by decide))
    change (J+1)*_ ≤ (J+1)^(2^fuel)*(3*_)
    exact Nat.mul_le_mul base (Nat.le_mul_of_pos_left _ (by decide))
  | @app fuel sig c r p fs fc fr fp ic ir ip =>
    let K := (J+1)^(2^fuel)
    have kpos : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
    let B := 4*V*r.coords V+1
    have color : 4*V*r.coordsAt J V+1 ≤ K*B := calc
      _ ≤ 4*V*(K*r.coords V)+K := Nat.add_le_add (Nat.mul_le_mul_left _ ir) kpos
      _ = _ := by dsimp [B]; ring
    have physical : p.coordsAt J V ≤ K^2*p.coords V :=
      ip.trans (Nat.mul_le_mul_right _ (by simpa only [pow_two] using Nat.le_mul_of_pos_left K kpos))
    have grow : (J+1)^(2^(fuel+1)) = K^2 := by rw [pow_succ, pow_mul]
    rw [grow]
    change p.coordsAt J V + 2*(4*V*r.coordsAt J V+1)*c.coordsAt J V +
      4*V*(4*V*r.coordsAt J V+1)*r.coordsAt J V ≤ _
    calc
      _ ≤ K^2*p.coords V+2*(K*B)*(K*c.coords V)+4*V*(K*B)*(K*r.coords V) :=
        Nat.add_le_add (Nat.add_le_add physical
          (Nat.mul_le_mul (Nat.mul_le_mul_left 2 color) ic))
          (Nat.mul_le_mul (Nat.mul_le_mul_left (4*V) color) ir)
      _ = K^2*(p.coords V+2*B*c.coords V+4*V*B*r.coords V) := by ring

/-- Appendix B. This common integer budget pays the initial-root factor
in coordinate and list counts. The ancestry exponent is unchanged. -/
def commonBudgetAt (J V h t extra signal ordinary : ℕ) : ℕ :=
  (J+1)^(2^t*(6+t)) * commonBudget V h t extra signal ordinary

/-- Appendix B. A coordinate estimate enlarged by the root factor still
bounds the two physical intervals per color requested by one parent. -/
theorem episode_factorAt {J V h t m : ℕ} (hV : 1 ≤ V)
    (resource : m ≤ (J+1)^(2^t)*(20*V)^coordExponent h t t) :
    2*(4*V*m+1) ≤ (J+1)^(2^t)*coordFactor V h t := by
  let K := (J+1)^(2^t)
  let A := (20*V)^coordExponent h t t
  have kpos : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 2*(4*V*(K*A)+K) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ resource) kpos)
    _ = K*(2*(4*V*A+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (episode_factor hV (le_refl A))

/-- Appendix B. The variable-root budget written with the enlarged
coordinate factor and the same support exponent as §6. -/
theorem commonBudgetAt_eq (J V h t extra signal ordinary : ℕ) :
    commonBudgetAt J V h t extra signal ordinary =
      (signal+9*ordinary+26)*((J+1)^(2^t)*coordFactor V h t)^(6+t)*
        (20*V)^supportEnvelope h extra t t := by
  unfold commonBudgetAt commonBudget
  rw [pow_mul, mul_pow ((J+1)^(2^t)) (coordFactor V h t)]
  ring

/-- Appendix B. Physical lists grow by two intervals per color, and
both full inputs restart with the same `N` episodes as in §6. -/
def Shape.demandAt (J V N : ℕ) : Shape → ℕ → ℕ
  | .base _, incoming => incoming
  | .application _ clock resource physical, incoming =>
    let children := incoming*(2*(4*V*resource.coordsAt J V+1))
    max (max incoming (clock.demandAt J V N N))
      (max (resource.demandAt J V N N) (physical.demandAt J V N children))

theorem Shape.demandAt_two (V N : ℕ) (shape : Shape) (n : ℕ) :
    shape.demandAt 2 V N n = shape.demand V N n := by
  induction shape generalizing n <;> simp_all [Shape.demandAt, Shape.demand, Shape.coordsAt_two]

private theorem Shape.Fits.demandAt_le {J h V t fuel N : ℕ} {shape : Shape} (hV : 1 ≤ V)
    (fit : shape.Fits h V t fuel) (within : fuel ≤ t) (incoming : ℕ) :
    shape.demandAt J V N incoming ≤ max incoming N*((J+1)^(2^t)*coordFactor V h t)^fuel := by
  let A := (J+1)^(2^t)*coordFactor V h t
  have ha : 1 ≤ A := Nat.mul_pos (Nat.pow_pos (by omega)) (factor_pos hV)
  induction fit generalizing incoming with
  | base fs =>
    exact (le_max_left _ _).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ A ha))
  | @app fuel sig c r p fs fc fr fp ic ir ip =>
    have inner : fuel ≤ t := by omega
    have grown := fr.more inner
    have children := episode_factorAt hV ((grown.coordsAt_le J).trans
      (Nat.mul_le_mul_left _ (grown.coords_le hV)))
    have old : max incoming N*A^fuel ≤ max incoming N*A^(fuel+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha (Nat.le_succ _))
    have full : max N N*A^fuel ≤ max incoming N*A^(fuel+1) := by
      rw [max_self]
      exact (Nat.mul_le_mul_right _ (le_max_right _ _)).trans old
    have next : max (incoming*(2*(4*V*r.coordsAt J V+1))) N ≤ max incoming N*A :=
      max_le (Nat.mul_le_mul (le_max_left ..) children)
        ((le_max_right ..).trans (Nat.le_mul_of_pos_right _ ha))
    apply max_le
    · exact max_le ((le_max_left ..).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ A ha)))
        ((ic inner N).trans full)
    · apply max_le ((ir inner N).trans full)
      exact (ip inner _).trans ((Nat.mul_le_mul_right _ next).trans_eq
        (by rw [pow_succ']; ac_rfl : (max incoming N*A)*A^fuel = max incoming N*A^(fuel+1)))

/-- Appendix B. Every physical or full input of the stage fits in `N`
times the common integer budget, before any physical probes are placed. -/
theorem stage_demandAt {J h V R t k N extra signal ordinary : ℕ} (hV : 1 ≤ V)
    (hR : 0 < R) (room : k*R ≤ t) :
    (stage R h V k ⟨0,1⟩).demandAt J V N N ≤ N*commonBudgetAt J V h t extra signal ordinary := by
  let A := (J+1)^(2^t)*coordFactor V h t
  have ha : 1 ≤ A := Nat.mul_pos (Nat.pow_pos (by omega)) (factor_pos hV)
  have fit := stage_fits hV hR k 0 ⟨0,1⟩ (by simpa using room) (Signature.initial_within h V)
  have demand := fit.demandAt_le (J := J) (N := N) hV room N
  rw [max_self] at demand
  apply demand.trans (Nat.mul_le_mul_left N ?_)
  rw [commonBudgetAt_eq]
  have first := Nat.pow_le_pow_right ha (show k*R ≤ 6+t by omega)
  exact (first.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < signal+9*ordinary+26))).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

/-- Appendix B, the row count for one application. The only changes in
the driver premises are the enlarged coordinate caps on the two inputs. -/
theorem actual_driver_budgetAt
    {Γ Δ Color Client : Type} {J H G P Q V h t extra signal ordinary F : ℕ}
    {scheduler clock : System Γ H} {resource : System Δ G}
    [Fintype Color] [Fintype Client] [Nonempty Client]
    (driver : Driver.Data scheduler clock.normalized resource.normalized Color Client (Fin P × Bool))
    (hV : 1 ≤ V) (hP : 1 ≤ P) (hF : 1 ≤ F) (q : driver.q = Q)
    (clockCoords : Fintype.card clock.Coord ≤ (J+1)^(2^t)*(20*V)^coordExponent h t t)
    (resourceCoords : Fintype.card resource.Coord ≤ (J+1)^(2^t)*(20*V)^coordExponent h t t)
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
      commonBudgetAt J V h t extra signal ordinary*P + commonBudgetAt J V h t extra signal ordinary*Q*F := by
  let A := (J+1)^(2^t)*coordFactor V h t
  have ha : 1 ≤ A := Nat.mul_pos (Nat.pow_pos (by omega)) (factor_pos hV)
  have oldCap : (20*V)^coordExponent h t t ≤ coordFactor V h t :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  have enlarge := Nat.mul_le_mul_left ((J+1)^(2^t)) oldCap
  have rooms : 2*(4*V*Fintype.card resource.Coord+1) ≤ A := episode_factorAt hV resourceCoords
  have hc : 2*V*Fintype.card resource.Coord ≤ A := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right V (by decide : 2 ≤ 4)))
    omega
  apply actual_driver_budget_of_bounds driver hV hP hF ha q
    (clockCoords.trans enlarge) (resourceCoords.trans enlarge) (by omega) hc clockRows resourceRows
    localRows classSize allClasses used
  · rw [commonBudgetAt_eq]
    exact (Nat.mul_le_mul (by omega : signal+9*ordinary+6 ≤ signal+9*ordinary+26)
      (Nat.pow_le_pow_right ha (by omega : 6 ≤ 6+t))).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · rw [commonBudgetAt_eq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega : 20 ≤ signal+9*ordinary+26)
      (Nat.pow_le_pow_right ha (by omega : 3 ≤ 6+t)))

/-- Appendix B, displayed uniform estimate. The root exponent depends on
the application depth alone. All dependence on the numerical scheduler in
the exponent of `L^h` stays divided by the accuracy `r`. -/
theorem commonBudgetAt_power {L V r h t extra signal ordinary : ℕ} (J : ℕ)
    (hL : 0 < L) (labels : ((20*V : ℕ) : ℝ) ≤ (L : ℝ)^(4/(r : ℝ))) :
    (commonBudgetAt J V h t extra signal ordinary : ℝ) ≤
      ((J+1 : ℕ) : ℝ)^(2^t*(6+t)) *
        (((signal+9*ordinary+26 : ℕ) : ℝ)*((20*V : ℕ) : ℝ)^exponentConstant t extra *
         (((L^h : ℕ) : ℝ)^(4*(exponentSlope t : ℝ)/r))) := by
  rw [commonBudgetAt, Nat.cast_mul, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (common_budget_power hL labels) (by positivity)

end HirschJournal.StageBudget
