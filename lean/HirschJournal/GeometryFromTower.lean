import HirschJournal.AccuracyGeometry
import HirschJournal.OrderedDriver
import HirschJournal.MountedAvailability
import HirschJournal.TowerInvocation

/-!
# The numerical scheduler and its full recursive geometry (§§3–6)

The completed scheduler is built on the padded parent queries. Each
un-padded query keeps its own rational time and color. The driver
on those probes uses exactly the modules of the previous resource
input and its inherited bound, even at a different request signature.
-/

noncomputable section

namespace HirschJournal.StageBudget

variable {allowance : ℕ}

open NativeStates
open Scheduler Layout
open _root_.HirschJournal.Scheduler.Layout.Panel
open _root_.HirschJournal.Scheduler.Localization

variable {r h : ℕ} (numbers : AccuracyNumbers r) (hr : 2 ≤ r)

private theorem stateSupply {layers : ℕ} (grid : OrderedGrid numbers.L layers) :
    Nonempty (OrderedStates (n := layers) (T := numbers.T) numbers.Index
      (grid.microSite (by have := numbers.large; omega)) numbers.code) :=
  numbers.states layers grid

/-- The row condition is on the actual output of the numerical tower
compiler. The compiler is already determined by its fixed state supplier. -/
def QueryRowCount : Prop :=
  ∀ {A : Type} [Fintype A] {H : ℕ}
    (resource : System (Letter numbers.labels A) (h+2*H)) [DecidableEq resource.Coord]
    [DecidableEq numbers.labels] (first : numbers.labels)
    (q : QueryGeometry numbers.L h (Fin (4*Fintype.card numbers.labels*Fintype.card resource.Coord+1))),
    let Color := Fin (4*Fintype.card numbers.labels*Fintype.card resource.Coord+1)
    let ms := Mounted (C := Color) resource first
    ∀ owner : ∀ m ∈ ms, ownerHeightOf ms m.1 = m.2.height,
      resource.UniqueRequests → 1 ≤ Fintype.card resource.Coord →
      let built := q.completed (budget := numbers.T) (ms := ms) first (ownerHeightOf ms) owner
        (stateSupply numbers) hr
      Fintype.card built.data.built.stage.stage.installed.Row ≤
        numbers.L^h*(Fintype.card Color*Fintype.card resource.Coord *
          (numbers.signalBudget+numbers.ordinaryBudget*(Fintype.card Color*Fintype.card resource.Coord+2)^2))

set_option maxHeartbeats 650000 in
/-- Construct the scheduler, all local geometry, and the actual
invocation from the common state supplier and the authored count. -/
theorem geometry_from_numerical_queries {Q N : ℕ} (qpos : 0 < Q)
    (count : QueryRowCount (h := h) numbers hr)
    (full : Fin N → Episode) (separated : Episode.Separated full) :
    Geometry numbers.labels (numbers.L^h) Q h numbers.extraBudget numbers.signalBudget
      (numbers.ordinaryBudget+2*Fintype.card numbers.labels) full allowance := by
  classical
  intro A finiteA H clock resource clkShape resShape clockBuilt resourceBuilt D
    clockHard resHard n parents parentSep capacity
  let B := 4*Fintype.card numbers.labels*Fintype.card resource.Coord+1
  let Color := Fin B
  let : Nonempty Color := ⟨⟨0,by dsimp only [B]; omega⟩⟩
  let first : numbers.labels := Classical.choice inferInstance
  let ms := Mounted (C := Color) resource first
  let : Nonempty (RepresentedClient ms) := represented_nonempty_of_moreThan resource first resourceBuilt.moreThan
  have mPos : 1 ≤ Fintype.card resource.Coord :=
    Fintype.card_pos_iff.mpr (Nonempty.map (clientIn ms) inferInstance)
  have unique : resource.UniqueRequests := resourceBuilt.unique_requests inferInstance
  have names : (ms.map Prod.fst).Nodup := by
    apply mounted_client_nodup
    rw [← Request.allNames_eq_layout]
    exact unique
  let owner := ownerHeightOf_eq ms names
  have Lpos : 0 < numbers.L := by have := numbers.large; omega
  obtain ⟨q,embed,original⟩ := QueryGeometry.ofParents (C := Color) (top := h)
    Lpos parents parentSep capacity
  let completed := q.completed (budget := numbers.T) (ms := ms) first (ownerHeightOf ms) owner
    (stateSupply numbers) hr
  have budget := count resource first q owner unique mPos
  have rootKnots : Blocks.knots completed.data.built.last.blocks = ∅ := by
    have equal := congrArg (fun d : TimePartition _ => d.blocks.knots) completed.partition
    change completed.data.built.last.blocks.knots = (q.partition h).blocks.knots at equal
    exact equal.trans (root_knots_empty q.base q.episode q.sorted q.inside)
  have flat : completed.data.built.last.κ = 0 := by
    have curvature := completed.curvature
    split at curvature
    · exact curvature
    · contradiction
  let placedProbe (z : Fin n × Color) := (embed z.1,z.2)
  let probe (z : Fin n × Color) := q.probe (placedProbe z)
  have probeInjective : Function.Injective probe := by
    intro x y eq
    have same := q.distinct eq
    exact Prod.ext (embed.injective (congrArg Prod.fst same)) (congrArg (fun p : Fin (numbers.L^h) × Color => p.2) same)
  have inside (z : Fin n × Color) : (parents z.1).left < probe z ∧ probe z < (parents z.1).right := by
    have actual := q.inside (embed z.1) z.2
    rwa [original] at actual
  have measure : Fintype.card Color = B := Fintype.card_fin B
  have capPositive : 1 ≤ numbers.L^h := Nat.pow_pos Lpos
  let : Nonempty (ProbeIndex numbers.L h Color) :=
    ⟨(⟨0,capPositive⟩,Classical.choice inferInstance)⟩
  exact invocation_of_certified_tower resource clock first completed.data
    qpos capPositive le_rfl clockBuilt resourceBuilt measure budget owner rootKnots flat
    q.slope_pos.le q.slope_separates Prod.snd (fun _ => rfl)
    (fun p m hm => completed.colors p m hm (modules_attach (h+2*H) resource.roots (Placement.initial h H) m hm).1)
    parents parentSep capacity probe probeInjective inside placedProbe (fun _ => rfl) (fun _ => rfl)
    separated clockHard resHard

/-- Fixed numerical parameters and the actual installed row budget give
the input of the exact main theorem, for one accuracy. -/
theorem exact_geometry_at_accuracy {k : ℕ} (count : ∀ h, QueryRowCount (h := h) numbers hr) :
    Nonempty (GeometryAtAccuracy k r) :=
  geometry_at_accuracy numbers (fun h _ _q qpos _ full sep =>
    geometry_from_numerical_queries numbers hr qpos (count h) full sep)

end HirschJournal.StageBudget
