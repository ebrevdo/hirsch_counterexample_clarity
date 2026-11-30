import HirschJournal.FrozenChart
import HirschJournal.PositiveProbe

/-! Numerical vertex hypotheses persist in frozen, completed subtrees. -/

noncomputable section

namespace HirschJournal.Scheduler.Layout

variable {L C A T S Site Bundle : Type} [Fintype L]

/-- This is a property of the data and the finite family of actual
children, including arbitrary raises at their containing module. -/
def nodeHasNumbers (parent : ParentSlice L C T S) (children : A → ChildSlice C) (attached : A → L) : Prop :=
  ∀ raises, Nonempty (PositiveParameters (Site := Site) (Bundle := Bundle) (parent.install children attached raises))

variable {Client Alpha : Type} [DecidableEq Client]
variable [Fintype C] [Fintype T] [Fintype S]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load load' : ModulePlacement Client L C Alpha → LevelSlice L C T S)

theorem freeze_numbers (height : ℕ) (m : ModulePlacement Client L C Alpha) (hm : m ∈ ms)
    (hh : m.2.height = height+1)
    (agreement : ∀ n ∈ ms, n.2.height ≤ height+1 → load n = load' n) :
    (∀ raises, Nonempty (PositiveParameters (Site := Site) (Bundle := Bundle)
      (nodeData fallback ms time slope probes load m height raises))) ↔
    (∀ raises, Nonempty (PositiveParameters (Site := Site) (Bundle := Bundle)
      (nodeData fallback ms time slope probes load' m height raises))) := by
  have sameKids : childSlice fallback ms time slope probes load m height =
      childSlice fallback ms time slope probes load' m height := by
    funext j
    exact freeze_nativeSlice fallback ms time slope probes load load' height (childAt ms m height j)
      (child_at_mem ms m height j) (child_at_height ms m height j)
      (fun n hn h => agreement n hn (Nat.le_succ_of_le h))
  change nodeHasNumbers (Site := Site) (Bundle := Bundle) (load m).data
      (childSlice fallback ms time slope probes load m height) (childLabel fallback ms m height) ↔
    nodeHasNumbers (Site := Site) (Bundle := Bundle) (load' m).data
      (childSlice fallback ms time slope probes load' m height) (childLabel fallback ms m height)
  rw [agreement m hm hh.le, sameKids]

end HirschJournal.Scheduler.Layout
