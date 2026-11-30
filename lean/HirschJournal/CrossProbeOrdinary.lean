import HirschJournal.CrossProbeOutputs
import HirschJournal.HeightPanel

/-!
# Within-block copies of the ordinary rows

The test weights are fixed in a block. The normal of a propagated
output is fixed by its physical path and the common height scales.
As a result every non-signal local row has a corresponding authored
row at the other probe, with the same normal and the same demand tag.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout.Panel

open _root_.HirschJournal.Scheduler.Localization

variable {Client L C Alpha T P : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype P]
variable {ms : List (ModulePlacement Client L C Alpha)}
variable (panel : Panel (T := T) (P := P) ms) (fallback : L)

abbrev DemandTag := Row L C Unit T Empty Empty

abbrev OrdinaryLabel (p : P) (height : ℕ) (m : ModulePlacement Client L C Alpha) :=
  Row L C (ParentSlice.ChildClasses
    (childSlice fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) m height)) T Empty Empty

def demandTag {K : Type} : Row L C K T Empty Empty → DemandTag (L := L) (C := C) (T := T)
  | .wFloor i => .wFloor i
  | .pFloor i => .pFloor i
  | .pLink i => .pLink i
  | .fLink i c => .fLink i c
  | .gLink i c => .gLink i c
  | .fFloor i c => .fFloor i c
  | .gFloor i c => .gFloor i c
  | .yFloor _ c => .yFloor () c
  | .fPair i p => .fPair i p
  | .gPair i p => .gPair i p
  | .yPair _ p => .yPair () p
  | .price t => .price t
  | .signal t | .child t => t.elim

variable (p q : P) (height : ℕ) (m : ModulePlacement Client L C Alpha)

def nativeTag (r : panel.OrdinaryLabel fallback p height m) :
    (nativeSlice fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) (height+1) m).Row :=
  OrdinaryData.liftRow (S := panel.S p) (B := ParentSlice.ChildRows
    (childSlice fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) m height)) r

def demandNormal (hm : m ∈ ms) (hh : m.2.height = height+1)
    (r : panel.OrdinaryLabel fallback p height m) :
    (PointCoord (ms := ms) → ℝ) →ₗ[ℝ] ℝ :=
  physicalNormal fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) hm hh
    (panel.nativeTag fallback p height m r)

def demandOwned (r : panel.OrdinaryLabel fallback p height m) : Prop :=
  introduced fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p)
    (height+1) m (panel.nativeTag fallback p height m r)

omit [Fintype Client] [Fintype P] in
/-- Changing the probe keeps the actual normals of ordinary rows,
including those containing an output of an arbitrary descendant. -/
theorem demand_copy (hm : m ∈ ms) (hh : m.2.height = height+1)
    (ε : ℕ → ℝ)
    (scale₁ : ∀ n ∈ ms, 0 < n.2.height → (panel.load p n).data.ε = ε n.2.height)
    (scale₂ : ∀ n ∈ ms, 0 < n.2.height → (panel.load q n).data.ε = ε n.2.height)
    (weights : (panel.load p m).data.testWeight = (panel.load q m).data.testWeight)
    (r : panel.OrdinaryLabel fallback p height m) :
    ∃ s : panel.OrdinaryLabel fallback q height m,
      demandTag r = demandTag s ∧
      panel.demandNormal fallback p height m hm hh r = panel.demandNormal fallback q height m hm hh s ∧
      (panel.demandOwned fallback p height m r ↔ panel.demandOwned fallback q height m s) := by
  have matching (k : ParentSlice.ChildClasses
      (childSlice fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) m height)) :
      ∃ j : ParentSlice.ChildClasses
        (childSlice fallback ms (panel.time q) panel.slope (panel.probes q) (panel.load q) m height),
        ∀ c (y : PointCoord (ms := ms) → ℝ),
          (nativeSlice fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p)
            (height+1) m).output (.inr k) c
              (y ∘ declaredNames fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) hm hh) =
          (nativeSlice fallback ms (panel.time q) panel.slope (panel.probes q) (panel.load q)
            (height+1) m).output (.inr j) c
              (y ∘ declaredNames fallback ms (panel.time q) panel.slope (panel.probes q) (panel.load q) hm hh) := by
    obtain ⟨j,hj⟩ := propagated_class_at_other_probe fallback ms (panel.time p) (panel.time q)
      panel.slope (panel.probes p) (panel.probes q) (panel.load p) (panel.load q) height m k
    exact ⟨j,fun c y => output_normal_of_equal_routes fallback ms (panel.time p) (panel.time q) panel.slope
      (panel.probes p) (panel.probes q) (panel.load p) (panel.load q) ε scale₁ scale₂
      (height+1) m hm hh _ _ hj c y⟩
  cases r with
  | wFloor i => exact ⟨.wFloor i,rfl,rfl,Iff.rfl⟩
  | pFloor i => exact ⟨.pFloor i,rfl,rfl,Iff.rfl⟩
  | pLink i => exact ⟨.pLink i,rfl,rfl,Iff.rfl⟩
  | fLink i c => exact ⟨.fLink i c,rfl,rfl,Iff.rfl⟩
  | gLink i c => exact ⟨.gLink i c,rfl,rfl,Iff.rfl⟩
  | fFloor i c => exact ⟨.fFloor i c,rfl,rfl,Iff.rfl⟩
  | gFloor i c => exact ⟨.gFloor i c,rfl,rfl,Iff.rfl⟩
  | fPair i pair => exact ⟨.fPair i pair,rfl,rfl,Iff.rfl⟩
  | gPair i pair => exact ⟨.gPair i pair,rfl,rfl,Iff.rfl⟩
  | yFloor k c =>
    obtain ⟨j,hj⟩ := matching k
    exact ⟨.yFloor j c,rfl,LinearMap.ext (hj c),Iff.rfl⟩
  | yPair k pair =>
    obtain ⟨j,hj⟩ := matching k
    refine ⟨.yPair j pair,rfl,LinearMap.ext fun y => ?_,Iff.rfl⟩
    exact congrArg₂ (· + ·) (hj pair.val.1 y) (hj pair.val.2 y)
  | price t =>
    refine ⟨.price t,rfl,LinearMap.ext fun y => ?_,Iff.rfl⟩
    change (∑ i, (panel.load p m).data.testWeight t i • Scheduler.P i)
      (y ∘ declaredNames fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) hm hh) =
      (∑ i, (panel.load q m).data.testWeight t i • Scheduler.P i)
      (y ∘ declaredNames fallback ms (panel.time q) panel.slope (panel.probes q) (panel.load q) hm hh)
    rw [weights]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  | signal s => exact s.elim
  | child s => exact s.elim

end HirschJournal.Scheduler.Layout.Panel
