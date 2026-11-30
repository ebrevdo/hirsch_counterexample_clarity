import HirschJournal.GeometricInvocation
import HirschJournal.PhysicalDriverCharges

/-!
# Invoking the geometric driver with the compiled scheduler (§§3–6)

The numerical and authored-row data feed the finite scheduler with
its actual physical price routes. Every permitted new polygon has the
inherited ancestry bound required by the recursive construction.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout

variable {allowance : ℕ}

open StageBudget

variable {L C A R : Type} [Fintype L] [DecidableEq L] [Fintype C] [Fintype A] [Fintype R]
variable {h H P Q extra signal ordinaryBudget : ℕ}
variable (resource : System (Letter L A) (h+2*H)) (clock : System A H) (first : L)

variable [Nonempty (RepresentedClient (Mounted (C := C) resource first))]
variable (ε : ℕ → ℝ) (hε : ∀ height, 0 < ε height)
variable (ordinary : R → BlockingRow (CoordinateType (Mounted (C := C) resource first))) (gap : ℝ)
variable (floor : ∀ i : CoordinateType (Mounted (C := C) resource first), ∃ r : R, ∃ w : ℝ,
  0 < w ∧ (ordinary r).normal = w •
    (LinearMap.proj i : (CoordinateType (Mounted (C := C) resource first) → ℝ) →ₗ[ℝ] ℝ))

def representedOrigin (k : ProducedClass (Mounted (C := C) resource first)) : RepresentedClient (Mounted (C := C) resource first) :=
  ⟨(origin (Mounted (C := C) resource first) k).1, k, rfl⟩

def classRaise (ρ : C × RepresentedClient (Mounted (C := C) resource first) → ℝ) (k : ProducedClass (Mounted (C := C) resource first)) (c : C) : ℝ :=
  ρ (c,representedOrigin (C := C) resource first k)

omit [Nonempty (RepresentedClient (Mounted (C := C) resource first))] in
private theorem pointwise_red_raise (ρ : C × RepresentedClient (Mounted (C := C) resource first) → ℝ) (i : RepresentedClient (Mounted (C := C) resource first))
    (k : ClientClass (Mounted (C := C) resource first) i) (c : C) :
    {((physicalOutputs (C := C) resource first ε hε).red k.val c 0) with bound :=
      ((physicalOutputs (C := C) resource first ε hε).red k.val c 0).bound + AffineMap.const ℝ ℝ (ρ (c,i))} =
      (physicalOutputs (C := C) resource first ε hε).red k.val c (classRaise resource first ρ k.val c) := by
  have hi : representedOrigin (C := C) resource first k.val = i := Subtype.ext k.property
  have h : AffineMap.const ℝ ℝ (0 : ℝ) + AffineMap.const ℝ ℝ (ρ (c,i)) =
      AffineMap.const ℝ ℝ (classRaise resource first ρ k.val c) := by
    ext x
    change 0 + ρ (c,i) = ρ (c,representedOrigin (C := C) resource first k.val)
    rw [hi,zero_add]
  unfold Outputs.red
  exact congrArg (fun ell : ℝ →ᵃ[ℝ] ℝ => {((physicalOutputs (C := C) resource first ε hε).red k.val c 0) with bound := ell}) h

variable (floors : C → Bool → ClockFloors.Jumps (Fin P × Bool))
variable (cap scale : ℝ) (positive : 0 < scale)
variable (clockSmall : ∀ r, |4*scale*(clock.normalized.rows r).bound.linear 1| ≤ 1/8)
variable (resSmall : ∀ r, |4*scale*(resource.normalized.rows r).bound.linear 1| ≤ 1/8)

abbrev initialDriver (Q : ℕ) := compiledDriver resource clock first
  (physicalOutputs (C := C) resource first ε hε) ordinary gap floor (fun _ _ => 0)
  floors cap scale positive Q clockSmall resSmall

omit [Nonempty (RepresentedClient (Mounted (C := C) resource first))] in
/-- One grouped resource raise is exactly a raise of the authored physical
output of its own origin and color. -/
theorem compiled_raised_polygon (ρ : C × RepresentedClient (Mounted (C := C) resource first) → ℝ)
    (replacement : C → Bool → ClockFloors.Jumps (Fin P × Bool)) (cap' scale' : ℝ) (pos' : 0 < scale')
    (cs : ∀ r, |4*scale'*(clock.normalized.rows r).bound.linear 1| ≤ 1/8)
    (rs : ∀ r, |4*scale'*(resource.normalized.rows r).bound.linear 1| ≤ 1/8) :
    ((initialDriver resource clock first ε hε ordinary gap floor floors cap scale positive clockSmall resSmall Q).raiseBy ρ).setPolygon replacement cap' scale' pos' Q cs rs =
      compiledDriver resource clock first (physicalOutputs (C := C) resource first ε hε) ordinary gap floor (classRaise resource first ρ)
        replacement cap' scale' pos' Q cs rs := by
  unfold Driver.Data.setPolygon Driver.Data.raiseBy compiledDriver driverRed
  congr 1
  funext i k c
  exact pointwise_red_raise resource first ε hε ρ i k c

set_option maxHeartbeats 400000 in
/-- The compiled scheduler with its real row and ancestry bounds yields
one driver invocation. The remaining local geometric input is the probe
service of that compiled scheduler. -/
theorem invocation_of_compiled_scheduler {n N D : ℕ} {clkShape resShape : Shape}
    (qpos : 0 < Q) (capPos : 1 ≤ P) (extraRoom : 5 ≤ extra)
    (clockBuilt : BuiltAt allowance (Fintype.card L) h extra signal (ordinaryBudget+2*Fintype.card L) P Q clkShape clock)
    (resourceBuilt : BuiltAt allowance (Fintype.card L) h extra signal (ordinaryBudget+2*Fintype.card L) P Q resShape resource)
    (colorCount : Fintype.card C = 4*Fintype.card L*Fintype.card resource.Coord+1)
    (count : Fintype.card R ≤ P*(Fintype.card C*Fintype.card resource.Coord *
      (signal+ordinaryBudget*(Fintype.card C*Fintype.card resource.Coord+2)^2)))
    (localAncestry : ∀ r : R,
      ((ordinarySystem (Mounted (C := C) resource first) (physicalOutputs (C := C) resource first ε hε) H ordinary gap floor).rowAncestry (.inl r)).card ≤
        2*h+6*H+extra)
    (parents : Fin n → Episode) (separated : Episode.Separated parents) (capacity : n ≤ P)
    (probe : Fin n × C → ℚ) (distinct : Function.Injective probe)
    (inside : ∀ z : Fin n × C, (parents z.1).left < probe z ∧ probe z < (parents z.1).right)
    {old : Fin N → Episode} (full : Episode.Separated old) (clockHard : clock.Hard old D allowance)
    (resHard : resource.Hard old D allowance) (gapPos : 0 < gap) {θ : ℝ} (θpos : 0 < θ)
    (vertices : ∀ ρ : C × RepresentedClient (Mounted (C := C) resource first) → ℝ, (∀ g, 0 < ρ g ∧ ρ g < θ) → ∀ i c,
      ((initialDriver resource clock first ε hε ordinary gap floor floors cap scale positive clockSmall resSmall Q).raiseBy ρ).ServesVertices (probe (i,c)) c) :
    Nonempty (Invocation (P := P) (Q := Q) (V := Fintype.card L) (h := h)
      (extra := extra) (signal := signal) (ordinary := ordinaryBudget+2*Fintype.card L)
      (fullCost := N*D) clock resource clkShape resShape parents allowance) := by
  classical
  let : Nonempty L := ⟨first⟩
  let : Nonempty C := Fintype.card_pos_iff.mp (by rw [colorCount]; omega)
  have charge : DriverCharge (initialDriver resource clock first ε hε ordinary gap floor floors cap scale positive clockSmall resSmall Q) (Fintype.card L) h extra signal
      (ordinaryBudget+2*Fintype.card L) Q resShape :=
    compiled_driver_charge resource clock first (physicalOutputs (C := C) resource first ε hε) ordinary gap floor (fun _ _ => 0)
      floors cap scale positive Q clockSmall resSmall resShape extra signal ordinaryBudget capPos
      (resourceBuilt.unique_requests inferInstance) colorCount.le count
      (fun r => (resource.positive_count_le_ancestry r).trans (resourceBuilt.ancestry inferInstance r))
  have enough : 2 * Fintype.card (Σ i, (initialDriver resource clock first ε hε ordinary gap floor floors cap scale positive clockSmall resSmall Q).Class i) < Fintype.card C := by
    rw [colorCount]
    calc
      _ ≤ 2 * (2*Fintype.card L*Fintype.card resource.Coord) := Nat.mul_le_mul_left _ charge.allClasses
      _ = 4*Fintype.card L*Fintype.card resource.Coord := by ring
      _ < _ := Nat.lt_succ_self _
  refine invocation_of_scheduler (initialDriver resource clock first ε hε ordinary gap floor floors cap scale positive clockSmall resSmall Q) qpos charge parents separated capacity probe distinct inside
    full clockHard resHard clockBuilt.moreThan enough gapPos θpos ?_ vertices ?_
  · intro p feasible k a b hab
    let pair : ColorPair C := ⟨(a,b),hab⟩
    have pairRow := feasible (.inr (k.2.val,pair))
    change 0 ≤ ((physicalOutputs (C := C) resource first ε hε).pair gap k.2.val pair).slack p at pairRow
    let out := physicalOutputs (C := C) resource first ε hε
    let klass : ProducedClass (Mounted (C := C) resource first) := k.2.val
    have hb := out.pair_slack gap klass pair p
    have given : 0 ≤ out.value klass a p.2 + out.value klass b p.2 - gap := hb ▸ pairRow
    have aeq := out.red_slack klass a 0 p
    have beq := out.red_slack klass b 0 p
    change gap ≤ (out.red klass a 0).slack p + (out.red klass b 0).slack p
    rw [aeq,beq]
    linarith
  · intro ρ replacement cap' scale' pos' cs rs
    dsimp only
    have same := compiled_raised_polygon resource clock first ε hε ordinary gap floor
      floors cap scale positive clockSmall resSmall (Q := Q) ρ replacement cap' scale' pos' cs rs
    rw [same]
    exact physical_driver_ancestry resource clock first ε hε ordinary gap floor
      (classRaise resource first ρ) replacement cap' scale' pos' Q cs rs
      (resourceBuilt.unique_requests inferInstance) (clockBuilt.unique_requests inferInstance)
      _ _ extra extraRoom localAncestry
      (clockBuilt.normalized_ancestry (by omega)) (resourceBuilt.normalized_ancestry (by omega))

end HirschJournal.Scheduler.Layout
