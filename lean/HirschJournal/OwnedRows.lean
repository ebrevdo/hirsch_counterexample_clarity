import HirschJournal.ProbeRowSupports
import HirschJournal.TemporalInstallation

/-!
# Authoring each actual ordinary row once at its own height

The row labels record their probe and owning placed module. A module's
copied descendant rows are excluded. At roots the red output floors
are excluded as well; they are the representatives used by the driver.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha T S : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype S]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C Alpha → LevelSlice L C T S)

local notation "Native" => nativeSlice fallback ms time slope probes load

/-- Ordinary rows introduced at this module's height. Output floors
are ordinary in the descendants and separate red rows at the roots. -/
def introduced (height : ℕ) (m : ModulePlacement Client L C Alpha)
    (r : ((Native) height m).Row) : Prop := by
  cases height with
  | zero =>
    change C × Option Bool at r
    exact match r.2 with
      | none => m.2.parent ≠ none
      | some _ => True
  | succ n =>
    exact match r with
      | .child _ => False
      | .fFloor _ _ | .gFloor _ _ | .yFloor _ _ => m.2.parent ≠ none
      | _ => True

omit [Fintype Client] in
/-- The normals of all newly introduced rows have positive gain under
the height translation. Child rows have already been compiled. -/
theorem owned_gain (ownerHeight : Client → ℕ)
    (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (test : ∀ n ∈ ms, ∀ t, 0 < ∑ i, (load n).data.testWeight t i)
    (signal : ∀ n ∈ ms, ∀ t, 0 < ∑ i, (load n).data.signalWeight t i)
    (height : ℕ) {m : ModulePlacement Client L C Alpha} (hm : m ∈ ms)
    (hh : m.2.height = height) (r : ((Native) height m).Row)
    (newRow : introduced fallback ms time slope probes load height m r) :
    0 < physicalNormal fallback ms time slope probes load hm hh r
      (fun i => heightDirection ownerHeight height i.val) := by
  cases height with
  | zero =>
    change 0 < ((Native) 0 m).normal r
      (fun j => heightDirection ownerHeight 0 (coordinateNames fallback ms time slope probes load 0 m j))
    rw [own_leaf_shift fallback ms time slope probes load ownerHeight owner hm hh]
    exact zero_lt_one
  | succ height =>
    change 0 < ((Native) (height + 1) m).normal r
      (fun j => heightDirection ownerHeight (height + 1)
        (coordinateNames fallback ms time slope probes load (height + 1) m j))
    rw [own_positive_shift fallback ms time slope probes load ownerHeight owner height hm hh]
    let kids := children ms m.1 height
    let child (j : Fin kids.length) := (Native) height (kids.get j)
    let labels (j : Fin kids.length) := ((kids.get j).2.parent.map Prod.snd).getD fallback
    let data := (load m).data.install child labels (fun _ _ => 0)
    change 0 < data.normal r halfShift
    apply data.row_gain_positive r ?_ (test m hm) (signal m hm)
    intro b h
    change Row L C (ParentSlice.ChildClasses child) T S (ParentSlice.ChildRows child) at r
    subst r
    change False at newRow
    exact newRow

/-- Making the row normal does not depend on the affine rhs. -/
def authoredBlockingRow (ownerHeight : Client → ℕ)
    (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (test : ∀ n ∈ ms, ∀ t, 0 < ∑ i, (load n).data.testWeight t i)
    (signal : ∀ n ∈ ms, ∀ t, 0 < ∑ i, (load n).data.signalWeight t i)
    (height : ℕ) {m : ModulePlacement Client L C Alpha} (hm : m ∈ ms)
    (hh : m.2.height = height) (r : ((Native) height m).Row)
    (localRow : introduced fallback ms time slope probes load height m r)
    (rhs : ℝ →ᵃ[ℝ] ℝ) : BlockingRow (Declared (entries ms)) where
  coefficients := coefficient (physicalNormal fallback ms time slope probes load hm hh r)
  nonneg_coefficients := coefficient_nonnegative _ (fun _ hy =>
    ((Native) height m).ordinaryPositive r _ (fun _ => hy _))
  exists_pos_coefficient := coefficient_used_of_pos _
    (fun _ hy => ((Native) height m).ordinaryPositive r _ (fun _ => hy _))
    (owned_gain fallback ms time slope probes load ownerHeight owner test signal height hm hh r localRow)
  bound := rhs

end HirschJournal.Scheduler.Layout
