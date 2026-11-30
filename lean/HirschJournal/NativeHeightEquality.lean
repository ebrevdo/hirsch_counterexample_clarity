import HirschJournal.HeightExactness
import HirschJournal.NativeOrdinarySlice

/-! The compiled authored rows have exactly the native ordinary slice. -/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout.Panel

open _root_.HirschJournal.Scheduler.Localization

variable {Client L C Alpha T P : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype P]
variable {ms : List (ModulePlacement Client L C Alpha)}
variable (panel : Panel (T := T) (P := P) ms) (fallback : L)

omit [Fintype P] in
/-- The order and indexing of authored rows do not change membership in
the full native ordinary system on a restriction. -/
theorem flattened_eq_native {depth : ℕ} (heightBound : ∀ m ∈ ms, m.2.height < depth)
    (distinct : (ms.map Prod.fst).Nodup)
    (p : P) (U : Set (PointCoord (ms := ms))) (y : PointCoord (ms := ms) → ℝ) :
    panel.flattenedOrdinary fallback depth p U y ↔
      Layout.OrdinaryFeasible fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) U y := by
  constructor
  · intro h height m hm hh r owns kept
    obtain ⟨j,hj⟩ := List.get_of_mem hm
    change ms[j] = m at hj
    have cast : ∀ n (he : ms[j] = n) (hn : n ∈ ms) (hh : n.2.height = height)
        (r : (nativeSlice fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p)
          height n).Row),
        introduced fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) height n r →
        Supported ((declaredNames fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p)
          hn hh) ⁻¹' U)
          ((nativeSlice fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p)
            height n).normal r) →
        (nativeSlice fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p)
          height n).bound r ≤
        (nativeSlice fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p)
          height n).normal r (y ∘ declaredNames fallback ms (panel.time p) panel.slope
            (panel.probes p) (panel.load p) hn hh) := by
      intro n he hn hh r owns kept
      cases he
      let a : AtHeight (ms := ms) height := ⟨j,hh⟩
      let author : panel.Authored fallback height := ⟨p,a,⟨r,owns⟩⟩
      have ht : height < depth := hh ▸ heightBound ms[j] hn
      have he := h height ht author rfl
      have hk := (physicalNormal_retained_iff fallback ms (panel.time p) panel.slope
        (panel.probes p) (panel.load p) distinct hn hh r U).mpr kept
      exact he hk
    exact cast m hj hm hh r owns kept
  · intro h height hHeight
    rintro ⟨q,j,r⟩ qp kept
    change q = p at qp
    subst q
    let m := ms[j.val]
    have hm : m ∈ ms := List.get_mem ms j.val
    have hk := (physicalNormal_retained_iff fallback ms (panel.time p) panel.slope
      (panel.probes p) (panel.load p) distinct hm j.property r.val U).mp kept
    exact h height m hm j.property r.val r.property hk

omit [Fintype P] in
/-- At a probe, the exact installed ordinary feasibility is tested on
the native owned rows of the full placed hierarchy. -/
theorem ordinary_exact_from_compiler {depth : ℕ} (s : ExactStage panel fallback depth)
    (heightBound : ∀ m ∈ ms, m.2.height < depth) (distinct : (ms.map Prod.fst).Nodup)
    (p : P) (U : Set (PointCoord (ms := ms))) (y : PointCoord (ms := ms) → ℝ) :
    Layout.OrdinaryFeasible fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) U y ↔
      ∀ r, (s.stage.installed.rows r).SupportedOn U →
        0 ≤ (s.stage.installed.rows r).slack (panel.time p, y + s.stage.installed.offset p) :=
  (panel.flattened_eq_native fallback heightBound distinct p U y).symm.trans
    (s.physical_eq panel fallback p U y)

end HirschJournal.Scheduler.Layout.Panel
