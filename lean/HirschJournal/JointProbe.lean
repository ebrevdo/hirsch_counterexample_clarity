import HirschJournal.NativeHeightEquality
import HirschJournal.RedSliceEquality
import HirschJournal.SchedulerInterface

/-!
# The joint ordinary, color-pair, and raised red probe slice

The rows of the finite time-indexed compiler have the same supported
feasibility as the actual native root product. Red rows and pair rows are
included exactly in their physical reading roles.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout.Panel

variable {Client L C Alpha T P : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype P]
variable {ms : List (ModulePlacement Client L C Alpha)}
variable (panel : Panel (T := T) (P := P) ms) (fallback : L)

abbrev RootAt (p : P) := nativeProduct fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p)

variable {depth : ℕ} (stage : ExactStage panel fallback depth) (p : P)
variable (d : RootReadData fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p))

/-- Rows of the probe before projection to a supported set. The ordinary
part is the time-indexed stage plus the root's all-time pair rows. -/
def probeRows (gap : ℝ) (raise : ProducedClass ms → C → ℝ) :
    (stage.stage.installed.Row ⊕ (ProducedClass ms × ColorPair C)) ⊕ (ProducedClass ms × C) →
      BlockingRow (PointCoord (ms := ms))
  | .inl r => ordinaryRows ms d.outputs stage.stage.installed.rows gap r
  | .inr (k,c) => d.outputs.red k c (raise k c)

omit [Fintype P] in
/-- Exact ordinary and raised native feasibility on every restriction
of the actual time-indexed scheduler at its probe. -/
theorem native_probe_eq
    (heightBound : ∀ m ∈ ms, m.2.height < depth)
    (offset : stage.stage.installed.offset p = d.offset)
    (gap : ℝ)
    (pairGaps : ∀ a : Roots ms,
      (rootChild fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) a).PairGap gap)
    (raise : ProducedClass ms → C → ℝ) (nonnegative : ∀ k c, 0 ≤ raise k c)
    (U : Set (PointCoord (ms := ms))) (y : PointCoord (ms := ms) → ℝ) :
    (panel.RootAt fallback p).RaisedFeasible
      ((productNames fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p)) ⁻¹' U)
      ((y-d.offset) ∘ productNames fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p))
      (d.raises raise) ↔
    ∀ r, (panel.probeRows fallback stage p d gap raise r).SupportedOn U →
      0 ≤ (panel.probeRows fallback stage p d gap raise r).slack (panel.time p,y) := by
  have ordinary := panel.ordinary_exact_from_compiler fallback stage heightBound d.distinct p U (y-d.offset)
  rw [offset, sub_add_cancel] at ordinary
  have flatten := root_product_iff_flat fallback ms (panel.time p) panel.slope (panel.probes p)
    (panel.load p) U (y-d.offset) d.attach (d.raises raise) (fun k c => nonnegative (d.classId k.1 k.2) c)
  have red := d.red_exact (fallback := fallback) (slope := panel.slope)
    (probes := panel.probes p) (time := panel.time p) raise U y
  constructor
  · intro native
    obtain ⟨ordinaryNative, redNative⟩ := flatten.mp native
    rintro ((r | ⟨k,q⟩) | ⟨k,c⟩) support
    · exact (ordinary.mp ordinaryNative) r support
    · exact d.pair_redundant raise gap pairGaps U y native k q support
    · exact (red.mp redNative) k c support
  · intro physical
    apply flatten.mpr
    refine ⟨ordinary.mpr fun r support => physical (.inl (.inl r)) support,
      red.mpr fun k c support => physical (.inr (k,c)) support⟩

omit [Fintype P] in
/-- A retained tight native output gives exactly a retained tight
physical red row of its originating client. -/
theorem exhibit_native_output (raise : ProducedClass ms → C → ℝ)
    (U : Set (PointCoord (ms := ms))) (y : PointCoord (ms := ms) → ℝ)
    (a : Roots ms) (k : (rootChild fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) a).Class)
    (c : C) :
    let names := declaredNames fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p)
      a.property.1 rfl
    let s := rootChild fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) a
    Supported (names ⁻¹' U) (s.output k c) →
    s.output k c ((y-d.offset) ∘ names) + s.offset k c = d.raises raise ⟨a,k⟩ c →
    (classRoute fallback ms (panel.time p) panel.slope (panel.probes p)
      (panel.load p) a.val.2.height a.val k).client ∈ tightClients ms d.outputs U (panel.time p,y) raise c := by
  dsimp only
  intro hsupport he
  refine ⟨d.classId a k, d.origin_eq a k, (d.red_supported a k c raise U).mpr hsupport, ?_⟩
  rw [d.outputs.red_slack, d.reading]
  exact sub_eq_zero.mpr he

end HirschJournal.Scheduler.Layout.Panel
