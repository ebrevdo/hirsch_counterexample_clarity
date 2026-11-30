import HirschJournal.InitialAttachment
import HirschJournal.HeightPanel

/-!
# Probe service from exact compiled native slices

The actual physical no-motion criterion is transferred to the raised
native root product. Its live witnesses then serve all resource roots
with the set of supported tight physical red output clients.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha T S Site Bundle R : Type} [DecidableEq Client] [DecidableEq L]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype Alpha] [Fintype T] [Fintype S]

abbrev placed {h H : ℕ} (first : L) (roots : List (ResourceRequest Client L Alpha (h+2*H))) :
    List (ModulePlacement Client L C Alpha) :=
  modules first (h+2*H) roots (Placement.initial h H)

variable (first : L) (h H : ℕ) (roots : List (ResourceRequest Client L Alpha (h + 2*H)))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C Alpha → LevelSlice L C T S)

local notation "M" => placed (C := C) first roots
local notation "Native" => nativeSlice first (M) time slope probes load
local notation "Product" => nativeProduct first (M) time slope probes load
local notation "Name" => productNames first (M) time slope probes load

def compiledChart (distinct : ((M).map Prod.fst).Nodup) :
    (Product).Coord ≃ Declared (entries (M)) :=
  rootChartEquiv first (M) time slope probes load distinct
    (reaches_root (Color := C) first h H roots)
    (fun a b => (roots_have_initial_height first h H roots a).trans
      (roots_have_initial_height first h H roots b).symm)

local notation "Chart" => compiledChart first h H roots time slope probes load

/-- Once the affine compiler gives the exact simultaneous supported
ordinary and red slice, its actual probe vertices serve the original
resource requests. All output evidence is read in declared coordinates. -/
theorem service_from_exact_rows
    (distinct : ((M).map Prod.fst).Nodup)
    (shift : Declared (entries (M)) → ℝ)
    (output : Outputs (Declared (entries (M))) (ProducedClass (M)) C)
    (physicalRaise : ProducedClass (M) → C → ℝ)
    (raise : (Product).Class → C → ℝ)
    (allowance : ModulePlacement Client L C Alpha → ℝ)
    (probe : C) (probeTime : time = probes probe)
    (probeColor : ∀ m ∈ (M), (load m).data.color = probe)
    (margin : ∀ m ∈ (M), 0 < m.2.height →
      allowance m = (load m).data.ε * (load m).data.lambda / 4)
    (numbers : ∀ height m, m ∈ (M) → m.2.height = height+1 → ∀ raises,
      PositiveParameters (Site := Site) (Bundle := Bundle)
        (nodeData first (M) time slope probes load m height raises))
    (pairGap : ∀ height m, m ∈ (M) → m.2.height = height+1 → ∀ j : kids (M) m height,
      (childSlice first (M) time slope probes load m height j).PairGap (16 * (load m).data.δ))
    (cap : ∀ height m, m ∈ (M) → m.2.height = height+1 → ∀ j : kids (M) m height,
      2 * (load m).data.δ ≤ allowance (childAt (M) m height j))
    (ranges : ∀ (a : Roots (M)) (k : (rootChild first (M) time slope probes load a).Class) c,
      0 ≤ raise ⟨a,k⟩ c ∧ raise ⟨a,k⟩ c ≤ allowance a.val)
    (physicalRows : R → BlockingRow (Declared (entries (M))))
    (U : Set (Declared (entries (M)))) (y : Declared (entries (M)) → ℝ)
    (viable : Viable (declaredList (entries (M)) H .root) U)
    (exactRows : ∀ z, (Product).RaisedFeasible ((Chart) distinct ⁻¹' U) z raise ↔
        ∀ r, (physicalRows r).SupportedOn U →
          0 ≤ (physicalRows r).slack (time,chartPoint ((Chart) distinct) shift z))
    (feasible : ∀ r, (physicalRows r).SupportedOn U → 0 ≤ (physicalRows r).slack (time,y))
    (noMotion : ∀ d : Declared (entries (M)) → ℝ, (∀ i ∉ U, d i = 0) →
      (∀ r, (physicalRows r).SupportedOn U → (physicalRows r).slack (time,y) = 0 →
        (physicalRows r).normal d = 0) → d = 0)
    (exhibit : ∀ (a : Roots (M)) (k : (rootChild first (M) time slope probes load a).Class),
      let names := declaredNames first (M) time slope probes load a.property.1 rfl
      let s := (Native) a.val.2.height a.val
      Supported (names ⁻¹' U) (s.output k probe) →
      s.output k probe ((y-shift) ∘ names) + s.offset k probe = raise ⟨a,k⟩ probe →
      (classRoute first (M) time slope probes load a.val.2.height a.val k).client ∈
        tightClients (M) output U (time,y) physicalRaise probe) :
    Viable roots (tightClients (M) output U (time,y) physicalRaise probe) := by
  let chart := (Chart) distinct
  let native := (y-shift) ∘ chart
  have hy : chartPoint chart shift native = y := by
    funext i
    change y (chart (chart.symm i)) - shift (chart (chart.symm i)) + shift i = y i
    rw [chart.apply_symm_apply, sub_add_cancel]
  have geo := native_root_vertex physicalRows time U (Product) chart shift raise native exactRows
    (fun r hr => by rw [hy]; exact feasible r hr)
    (by rw [hy]; exact noMotion)
  have initial := live_roots_of_product first (M) time slope probes load U (y-shift) probe _
    allowance (height := h) raise ranges geo.1 geo.2 exhibit
  let geom := toVertexData first (M) time slope probes load U (y-shift) probe
    (tightClients (M) output U (time,y) physicalRaise probe) allowance
    probeTime probeColor margin numbers pairGap cap
  exact viable_from_attachments first h H roots output U (time,y) physicalRaise probe viable geom initial

end HirschJournal.Scheduler.Layout
