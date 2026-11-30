import HirschJournal.CrossProbeOrdinary
import HirschJournal.StageShift

/-!
# The ordinary demand after installing the lower heights

Coordinate translations vanish on the current owner's coordinates.
The contribution to each propagated Y output is exactly its recorded
offset. Thus each displayed ordinary support targets the true native
bound translated by the already installed physical coordinates.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout.Panel

open _root_.HirschJournal.Scheduler.Localization

variable {Client L C Alpha T P : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype P]
variable {ms : List (ModulePlacement Client L C Alpha)}
variable (panel : Panel (T := T) (P := P) ms) (fallback : L)
variable (p : P) (height : ℕ) (m : ModulePlacement Client L C Alpha)

local notation "Now" => panel.time p
local notation "Probes" => panel.probes p
local notation "Load" => panel.load p
local notation "Local" => nodeData fallback ms (Now) panel.slope (Probes) (Load) m height (fun _ _ => 0)

def translatedDemand (prior : ExactStage panel fallback (height+1))
    (hm : m ∈ ms) (hh : m.2.height = height+1) (r : panel.OrdinaryLabel fallback p height m) : ℝ :=
  (nativeSlice fallback ms (Now) panel.slope (Probes) (Load) (height+1) m).bound
    (panel.nativeTag fallback p height m r) +
  panel.demandNormal fallback p height m hm hh r (prior.stage.installed.offset p)

omit [Fintype P] in
theorem translated_demand_eq_sample (prior : ExactStage panel fallback (height+1))
    (hm : m ∈ ms) (hh : m.2.height = height+1) (r : panel.OrdinaryLabel fallback p height m)
    (ownerHeight : Client → ℕ) (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (trans : ℕ → ℝ → ℝ) (ledger : OffsetLedger panel fallback prior ownerHeight trans)
    (ε : ℕ → ℝ)
    (scale : ∀ n ∈ ms, 0 < n.2.height → ((Load) n).data.ε = ε n.2.height)
    (childShift : ∀ n ∈ ms, 0 < n.2.height → ((Load) n).data.childShift = trans (n.2.height-1) (Now))
    (d : OrdinaryData L C (ParentSlice.ChildClasses
      (childSlice fallback ms (Now) panel.slope (Probes) (Load) m height)) T)
    (probe : C) (agree : d.Matches (Local) (Now) probe) :
    panel.translatedDemand fallback p height m prior hm hh r = d.sample (Now) probe r := by
  let sh (j : ℕ) := trans j (Now)
  let cut := shiftVector (L := L) (C := C) ownerHeight (priorShift sh (height+1))
  let localCut := cut ∘ coordinateNames fallback ms (Now) panel.slope (Probes) (Load) (height+1) m
  have eq : (prior.stage.installed.offset p) ∘ declaredNames fallback ms (Now) panel.slope (Probes) (Load) hm hh =
      localCut := by
    funext i
    exact ledger p (declaredNames fallback ms (Now) panel.slope (Probes) (Load) hm hh i)
  change (Local).bound (OrdinaryData.liftRow r) + (Local).normal (OrdinaryData.liftRow r)
    (prior.stage.installed.offset p ∘ declaredNames fallback ms (Now) panel.slope (Probes) (Load) hm hh) = _
  trans (Local).bound (OrdinaryData.liftRow r) + (Local).normal (OrdinaryData.liftRow r) localCut
  · exact congrArg (fun v => (Local).bound (OrdinaryData.liftRow r) +
      (Local).normal (OrdinaryData.liftRow r) v) eq
  rw [d.sample_eq_native (Local) (Now) probe agree]
  apply congrArg ((Local).bound (OrdinaryData.liftRow r) + ·)
  apply OrdinaryData.lower_height_normal (Local) localCut
  · intro i
    change priorShift sh (height+1) (ownerHeight m.1) / 2 = 0
    simp [priorShift, owner m hm, hh]
  · intro i
    change priorShift sh (height+1) (ownerHeight m.1) / 2 = 0
    simp [priorShift, owner m hm, hh]
  · intro i c
    change priorShift sh (height+1) (ownerHeight m.1) / 2 = 0
    simp [priorShift, owner m hm, hh]
  · intro i c
    change priorShift sh (height+1) (ownerHeight m.1) / 2 = 0
    simp [priorShift, owner m hm, hh]
  · rintro ⟨j,k⟩ c
    exact lower_translation_y fallback ms (Now) panel.slope (Probes) (Load) height hm hh ε sh
      ownerHeight owner scale childShift j k c

end HirschJournal.Scheduler.Layout.Panel
