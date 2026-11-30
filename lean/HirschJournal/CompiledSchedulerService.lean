import HirschJournal.JointProbe
import HirschJournal.CompleteProbeService

/-! Service of the actual finite time-indexed scheduler rows at a probe. -/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout.Panel

variable {Client L C Alpha T P Site Bundle : Type} [DecidableEq Client] [DecidableEq L]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype Alpha] [Fintype T] [Fintype P]

variable (first : L) (h H : ℕ) (roots : List (ResourceRequest Client L Alpha (h+2*H)))
local notation "M" => placed (C := C) first roots

variable (panel : Layout.Panel (T := T) (P := P) (placed (C := C) (h := h) (H := H) first roots))
variable (stage : ExactStage panel first (h+1)) (p : P)
variable (d : RootReadData first (placed (C := C) (h := h) (H := H) first roots)
  (panel.time p) panel.slope (panel.probes p) (panel.load p))

local notation "Aux" => panel.time p
local notation "Load" => panel.load p

omit [Fintype P] in
/-- A vertex of the compiled ordinary and raised red rows serves the
original resource requests by actual tight red representatives. -/
theorem compiled_vertex_service
    (offset : stage.stage.installed.offset p = d.offset)
    (gap : ℝ)
    (pairGaps : ∀ a : Roots (M),
      (rootChild first (M) (Aux) panel.slope (panel.probes p) (Load) a).PairGap gap)
    (raise : ProducedClass (M) → C → ℝ) (hnonneg : ∀ k c, 0 ≤ raise k c)
    (allowance : ModulePlacement Client L C Alpha → ℝ)
    (probe : C) (probeTime : (Aux) = panel.probes p probe)
    (probeColor : ∀ m ∈ (M), ((Load) m).data.color = probe)
    (margin : ∀ m ∈ (M), 0 < m.2.height →
      allowance m = ((Load) m).data.ε * ((Load) m).data.lambda / 4)
    (numbers : ∀ height m, m ∈ (M) → m.2.height = height+1 → ∀ raises,
      PositiveParameters (Site := Site) (Bundle := Bundle)
        (nodeData first (M) (Aux) panel.slope (panel.probes p) (Load) m height raises))
    (pairGap : ∀ height m, m ∈ (M) → m.2.height = height+1 → ∀ j : kids (M) m height,
      (childSlice first (M) (Aux) panel.slope (panel.probes p) (Load) m height j).PairGap
        (16 * ((Load) m).data.δ))
    (cap : ∀ height m, m ∈ (M) → m.2.height = height+1 → ∀ j : kids (M) m height,
      2 * ((Load) m).data.δ ≤ allowance (childAt (M) m height j))
    (ranges : ∀ (a : Roots (M)) (k : (rootChild first (M) (Aux) panel.slope (panel.probes p) (Load) a).Class) c,
      raise (d.classId a k) c ≤ allowance a.val)
    (U : Set (PointCoord (ms := (M)))) (y : PointCoord (ms := (M)) → ℝ)
    (viable : Viable (declaredList (entries (M)) H .root) U)
    (feasible : ∀ r, (panel.probeRows first stage p d gap raise r).SupportedOn U →
      0 ≤ (panel.probeRows first stage p d gap raise r).slack (Aux,y))
    (noMotion : ∀ v : PointCoord (ms := (M)) → ℝ, (∀ i ∉ U, v i = 0) →
      (∀ r, (panel.probeRows first stage p d gap raise r).SupportedOn U →
        (panel.probeRows first stage p d gap raise r).slack (Aux,y) = 0 →
          (panel.probeRows first stage p d gap raise r).normal v = 0) → v = 0) :
    Viable roots (tightClients (M) d.outputs U (Aux,y) raise probe) := by
  apply service_from_exact_rows first h H roots (Aux) panel.slope (panel.probes p) (Load)
    d.distinct d.offset d.outputs raise (d.raises raise) allowance probe probeTime
    probeColor margin numbers pairGap cap (fun a k c => ⟨hnonneg (d.classId a k) c, ranges a k c⟩)
    (panel.probeRows first stage p d gap raise) U y viable ?_ feasible noMotion
    (fun a k => panel.exhibit_native_output first p d raise U y a k probe)
  intro native
  let chart := compiledChart first h H roots (Aux) panel.slope (panel.probes p) (Load) d.distinct
  let physical := chartPoint chart d.offset native
  have hPoint : (physical-d.offset) ∘ productNames first (M) (Aux) panel.slope (panel.probes p) (Load) =
      native := by
    funext i
    change native (chart.symm (chart i)) + d.offset (chart i) - d.offset (chart i) = native i
    rw [chart.symm_apply_apply, add_sub_cancel_right]
  have hHeight (m : ModulePlacement Client L C Alpha) (hm : m ∈ (M)) : m.2.height < h+1 := by
    exact Nat.lt_succ_of_le (modules_attach (h+2*H) roots (Placement.initial h H) m hm).1
  have he := panel.native_probe_eq first stage p d hHeight offset gap pairGaps raise hnonneg U physical
  rwa [hPoint] at he

end HirschJournal.Scheduler.Layout.Panel
