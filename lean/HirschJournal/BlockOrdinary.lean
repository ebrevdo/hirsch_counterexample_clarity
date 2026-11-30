import HirschJournal.TranslatedOrdinary

/-!
# Affine ordinary supports across a finite block

All probes of a block use the same ordinary scalar formulas and test
weights. The two curvature inequalities guarantee the lower supports
of price, F and G links even when the probe colors change. Y floors and
pairs use their physical normals and the exact descendant translations.
-/

noncomputable section

open Set AffineMap

namespace HirschJournal.Scheduler.Localization.OrdinaryData

variable {L C T : Type} [Fintype L]

/-- Reuse the same block data on any local child-class family. The native
ordinary floors are zero, so no propagated raise depends on the class. -/
def fromTags (data : OrdinaryData L C Unit T) (K : Type) :
    OrdinaryData L C K T :=
  { data with yRaise := fun _ c => data.yRaise () c }

theorem sample_fromTags (data : OrdinaryData L C Unit T) {K : Type}
    (x : ℝ) (color : C) (r : Row L C K T Empty Empty) :
    (data.fromTags K).sample x color r = data.sample x color (Layout.Panel.demandTag r) := by
  cases r <;> first | rfl | exact (nomatch ‹Empty›)

theorem support_fromTags (data : OrdinaryData L C Unit T) {K : Type}
    (x anchor : ℝ) (color : C) (r : Row L C K T Empty Empty) :
    (data.fromTags K).ordinarySupport x anchor color r =
      data.ordinarySupport x anchor color (Layout.Panel.demandTag r) := by
  cases r <;> first | rfl | exact (nomatch ‹Empty›)

end HirschJournal.Scheduler.Localization.OrdinaryData

namespace HirschJournal.Scheduler.Layout.Panel

open _root_.HirschJournal.Scheduler.Localization

variable {Client L C Alpha T P : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype P]
variable {ms : List (ModulePlacement Client L C Alpha)}
variable (panel : Panel (T := T) (P := P) ms) (fallback : L)

variable {blocksCount : ℕ}
variable (block : P → Fin blocksCount) (height : ℕ)
variable (prior : ExactStage panel fallback (height+1))

/-- Scalar data and exact local identities needed for the ordinary
row supports at this height. The affine estimates are derived below
from the scalar curvature margins. -/
structure OrdinaryPlan where
  data : Fin blocksCount → OrdinaryData L C Unit T
  color : P → C
  ownerHeight : Client → ℕ
  owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height
  trans : ℕ → ℝ → ℝ
  ledger : OffsetLedger panel fallback prior ownerHeight trans
  ε : ℕ → ℝ
  scale : ∀ p n, n ∈ ms → 0 < n.2.height → (panel.load p n).data.ε = ε n.2.height
  childShift : ∀ p n, n ∈ ms → 0 < n.2.height →
    (panel.load p n).data.childShift = trans (n.2.height-1) (panel.time p)
  agree : ∀ p (m : ModulePlacement Client L C Alpha), m ∈ ms → m.2.height = height+1 →
    ((data (block p)).fromTags _).Matches
      (nodeData fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) m height (fun _ _ => 0))
      (panel.time p) (color p)
  epsNonneg : ∀ b, 0 ≤ (data b).ε
  lambdaNonneg : ∀ b, 0 ≤ (data b).lambda
  childMultiplierNonneg : ∀ b, 0 ≤ (data b).childMultiplier
  baselineGap : ∀ p q, p ≠ q → block p = block q →
    1 ≤ (data (block p)).gCurvature * (panel.time q - panel.time p)^2
  childGap : ∀ p q, p ≠ q → block p = block q →
    4 * (data (block p)).lambda ≤ (data (block p)).childCurvature * (panel.time q - panel.time p)^2 / 2

variable {panel fallback block height prior}
variable (plan : OrdinaryPlan panel fallback block height prior)

def OrdinaryPlan.support (p : P) (tag : DemandTag (L := L) (C := C) (T := T)) : ℝ →ᵃ[ℝ] ℝ :=
  (plan.data (block p)).ordinarySupport (panel.time p) (panel.time p) (plan.color p) tag

omit [Fintype P] in
theorem OrdinaryPlan.exact_author (p : P)
    (m : ModulePlacement Client L C Alpha) (hm : m ∈ ms) (hh : m.2.height = height+1)
    (r : panel.OrdinaryLabel fallback p height m) :
    plan.support p (demandTag r) (panel.time p) =
      panel.translatedDemand fallback p height m prior hm hh r := by
  rw [panel.translated_demand_eq_sample fallback p height m prior hm hh r plan.ownerHeight plan.owner
    plan.trans plan.ledger plan.ε (plan.scale p) (plan.childShift p) _
    (plan.color p) (plan.agree p m hm hh)]
  rw [OrdinaryData.sample_fromTags]
  exact (plan.data (block p)).exact_at_author _ _ _ _ (fun _ _ => Iff.rfl)

omit [Fintype P] in
/-- At another probe of the same block the row is dominated by an
authored local row with precisely the same physical normal. -/
theorem OrdinaryPlan.domination (p q : P) (different : p ≠ q) (same : block p = block q)
    (m : ModulePlacement Client L C Alpha) (hm : m ∈ ms) (hh : m.2.height = height+1)
    (r : panel.OrdinaryLabel fallback p height m) (own : panel.demandOwned fallback p height m r) :
    ∃ s : panel.OrdinaryLabel fallback q height m,
      panel.demandOwned fallback q height m s ∧
      panel.demandNormal fallback p height m hm hh r =
        panel.demandNormal fallback q height m hm hh s ∧
      plan.support p (demandTag r) (panel.time q) ≤
        plan.support q (demandTag s) (panel.time q) := by
  have wp := (plan.agree p m hm hh).testWeight
  have wq := (plan.agree q m hm hh).testWeight
  change (panel.load p m).data.testWeight = (plan.data (block p)).testWeight at wp
  change (panel.load q m).data.testWeight = (plan.data (block q)).testWeight at wq
  have weights : (panel.load p m).data.testWeight = (panel.load q m).data.testWeight := by
    rw [wp, wq, same]
  obtain ⟨s,hs,hNormal,hOwn⟩ := panel.demand_copy fallback p q height m hm hh plan.ε
    (plan.scale p) (plan.scale q) weights r
  refine ⟨s,hOwn.mp own,hNormal,?_⟩
  change (plan.data (block p)).ordinarySupport (panel.time p) (panel.time p) (plan.color p)
      (demandTag r) (panel.time q) ≤
    (plan.data (block q)).ordinarySupport (panel.time q) (panel.time q) (plan.color q)
      (demandTag s) (panel.time q)
  rw [← same, ← hs, (plan.data (block p)).exact_at_author _ _ _ _ (fun _ _ => Iff.rfl)]
  exact (plan.data (block p)).support_below_samples _ _ _ _ _ (plan.epsNonneg _)
    (plan.lambdaNonneg _) (plan.baselineGap p q different same) (plan.childGap p q different same)
    (plan.childMultiplierNonneg _) _

end HirschJournal.Scheduler.Layout.Panel
