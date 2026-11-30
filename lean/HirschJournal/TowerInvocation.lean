import HirschJournal.CompiledInvocation
import HirschJournal.PanelRowAncestry
import HirschJournal.NumericalTowerDriver

/-!
# The finite compiled tower gives an actual polygon invocation (§§3–6)

The numerical tower certifies probe service on its real installed rows.
Its exact authored normals supply inherited ancestry. The same finite
row family is used for the driver's grouped raises and all probe slices.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout.Panel

variable {allowance : ℕ}

open StageBudget
open _root_.HirschJournal.Scheduler.Localization

variable {L C A T Probe Site Bundle : Type} [Fintype L] [DecidableEq L]
variable [Fintype C] [Nonempty C] [Fintype A] [Fintype T] [Fintype Probe] [Nonempty Probe]
variable {h H P Q extra signal ordinaryBudget : ℕ}
variable (resource : System (Letter L A) (h+2*H)) [DecidableEq resource.Coord]
variable (clock : System A H) (first : L)


variable [Nonempty (RepresentedClient (Mounted (C := C) resource first))]
variable {ownerHeight : resource.Coord → ℕ}
variable {shape : Layout.Panel (T := T) (P := Probe) (Mounted (C := C) resource first)}
variable (certified : NumericalPrefix Site Bundle shape first ownerHeight (h+1))

omit [Fintype Probe] in
set_option maxHeartbeats 700000 in
/-- A complete numerical tower, the per-probe band assignments, and
its authored row count determine the complete single-call geometry. -/
theorem invocation_of_certified_tower {n N D : ℕ} {clkShape resShape : Shape}
    (qpos : 0 < Q) (capPos : 1 ≤ P) (extraRoom : 8*Fintype.card L+4 ≤ extra)
    (clockBuilt : BuiltAt allowance (Fintype.card L) h extra signal (ordinaryBudget+2*Fintype.card L) P Q clkShape clock)
    (resourceBuilt : BuiltAt allowance (Fintype.card L) h extra signal (ordinaryBudget+2*Fintype.card L) P Q resShape resource)
    (colorCount : Fintype.card C = 4*Fintype.card L*Fintype.card resource.Coord+1)
    (count : Fintype.card certified.built.stage.stage.installed.Row ≤
      P*(Fintype.card C*Fintype.card resource.Coord *
        (signal+ordinaryBudget*(Fintype.card C*Fintype.card resource.Coord+2)^2)))
    (owner : ∀ m ∈ (Mounted (C := C) resource first), ownerHeight m.1 = m.2.height)
    (rootKnots : Blocks.knots certified.built.last.blocks = (∅ : Finset ℝ)) (rootFlat : certified.built.last.κ = 0)
    (slopeNonneg : 0 ≤ shape.slope)
    (sepColors : ∀ p c d, c ≠ d → 3 < shape.slope*|shape.probes p c-shape.probes p d|)
    (colorAt : Probe → C) (timeAt : ∀ p, shape.time p = shape.probes p (colorAt p))
    (loadColor : ∀ p m, m ∈ (Mounted (C := C) resource first) → (certified.built.load p m).data.color = colorAt p)
    (parents : Fin n → Episode) (separated : Episode.Separated parents) (capacity : n ≤ P)
    (probe : Fin n × C → ℚ) (distinct : Function.Injective probe)
    (inside : ∀ z : Fin n × C, (parents z.1).left < probe z ∧ probe z < (parents z.1).right)
    (retained : Fin n × C → Probe)
    (retainedTime : ∀ z, shape.time (retained z) = probe z)
    (retainedColor : ∀ z, colorAt (retained z) = z.2)
    {old : Fin N → Episode} (full : Episode.Separated old) (clockHard : clock.Hard old D allowance)
    (resHard : resource.Hard old D allowance) :
    Nonempty (Invocation (P := P) (Q := Q) (V := Fintype.card L) (h := h)
      (extra := extra) (signal := signal) (ordinary := ordinaryBudget+2*Fintype.card L)
      (fullCost := N*D) clock resource clkShape resShape parents allowance) := by
  classical
  let : Nonempty L := ⟨first⟩
  let ms := (Mounted (C := C) resource first)
  let built := certified.built
  let panel := shape.withLoad built.load
  let ordinary := built.stage.stage.installed.rows
  let gap := built.eta h
  let anchor : Probe := Classical.choice inferInstance
  have hLevels (m : ModulePlacement resource.Coord L C A) (hm : m ∈ ms) : m.2.height < h+1 :=
    Nat.lt_succ_of_le (modules_attach (h+2*H) resource.roots (Placement.initial h H) m hm).1
  have hnames : (ms.map Prod.fst).Nodup := by
    apply mounted_client_nodup
    rw [← Request.allNames_eq_layout]
    exact resourceBuilt.unique_requests inferInstance
  let roots := reaches_root (Color := C) first h H resource.roots
  let floors : ∀ i : Declared (entries ms), ∃ r : built.stage.stage.installed.Row, ∃ w : ℝ, 0 < w ∧
    (ordinary r).normal = w • (LinearMap.proj i : (Declared (entries ms) → ℝ) →ₗ[ℝ] ℝ) := by
      intro i
      obtain ⟨r,hr⟩ := built.stage.individual_floors panel first anchor hLevels i
      exact ⟨r,1,zero_lt_one,by simpa using hr⟩
  let dummy : C → Bool → ClockFloors.Jumps (Fin P × Bool) := fun _ _ =>
    ⟨fun _ => 0,fun _ => 0,fun _ => le_rfl⟩
  obtain ⟨_,_,_,scale,_,_,pos,_,_,_,_,_,cs,rs,_,_,_,_,_⟩ :=
    FixedPolygon.choose_driver_scale clock.normalized resource.normalized Q qpos 1 1 1 one_pos one_pos
  have ln : 5 ≤ extra := by
    have Vp : 1 ≤ Fintype.card L := Fintype.card_pos_iff.mpr inferInstance
    omega
  have localAncestry (r : built.stage.stage.installed.Row) :
    ((ordinarySystem ms (physicalOutputs (C := C) resource first built.ε built.eps_pos) H
      ordinary gap floors).rowAncestry (.inl r)).card ≤ 2*h+6*H+extra := by
    have bound := installed_ordinary_ancestry first h H resource.roots panel built.ε built.eps_pos
      (fun p m hm hp => (built.measured p m hm hp (hLevels m hm)).1)
      hnames built.stage.stage gap floors r
    exact bound.trans (by omega)
  apply invocation_of_compiled_scheduler resource clock first built.ε built.eps_pos ordinary gap floors
    dummy 1 scale pos cs rs qpos capPos ln clockBuilt resourceBuilt colorCount count localAncestry
    parents separated capacity probe distinct inside full clockHard resHard (built.eta_pos h)
    (θ := gap) (built.eta_pos h)
  intro ρ small i c
  let raises := classRaise resource first ρ
  have lower (k : ProducedClass ms) (c : C) : 0 ≤ raises k c := (small _).1.le
  have upper (k : ProducedClass ms) (c : C) : raises k c ≤ built.eta h := (small _).2.le
  let ready := certified.conditions resource.normalized first hnames roots owner rootKnots rootFlat
    slopeNonneg sepColors raises lower upper colorAt timeAt loadColor
  have atProbe := ready.serves clock.normalized anchor (retained (i,c)) dummy 1 scale pos Q cs rs
  change (ready.driver clock.normalized anchor dummy 1 scale pos Q cs rs).ServesVertices
    (shape.time (retained (i,c))) (colorAt (retained (i,c))) at atProbe
  rw [retainedTime (i,c),retainedColor (i,c)] at atProbe
  have raised := compiled_raised_polygon resource clock first built.ε built.eps_pos ordinary gap floors
    dummy 1 scale pos cs rs (Q := Q) ρ dummy 1 scale pos cs rs
  change (((initialDriver resource clock first built.ε built.eps_pos ordinary gap floors
    dummy 1 scale pos cs rs Q).raiseBy ρ).setPolygon dummy 1 scale pos Q cs rs).ServesVertices (probe (i,c)) c
  rw [raised]
  exact atProbe

end HirschJournal.Scheduler.Layout.Panel
