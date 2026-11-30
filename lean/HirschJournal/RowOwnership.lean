import HirschJournal.PlacementAncestry
import HirschJournal.SchedulerNormals

/-!
# Which height a physical ordinary row can see

A row of a native subtree uses only that subtree's declared coordinates.
Every descendant is strictly lower than the owner, so installing a
higher height never changes any already installed row.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha T S : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype S]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C Alpha → LevelSlice L C T S)

local notation "Name" => coordinateNames fallback ms time slope probes load
local notation "Native" => nativeSlice fallback ms time slope probes load

/-- Physical translation by one unit at exactly a specified height. -/
def heightDirection (ownerHeight : Client → ℕ) (height : ℕ) :
    Coordinate Client L C → ℝ
  | (client, slot) =>
    if ownerHeight client = height then
      match slot with
      | .leaf _ => 1
      | _ => 1/2
    else 0

/-- Pull back a native row along the actual names of its declared
subtree variables. This uses the same normal at every physical time. -/
def physicalNormal
    {height : ℕ} {m : ModulePlacement Client L C Alpha} (hm : m ∈ ms)
    (hh : m.2.height = height) (r : ((Native) height m).Row) :
    (Declared (entries ms) → ℝ) →ₗ[ℝ] ℝ :=
  (((Native) height m).normal r).comp
    (LinearMap.pi fun i => LinearMap.proj (declaredNames fallback ms time slope probes load hm hh i))

omit [Fintype Client] in
/-- Every later-height translation fixes the normal reading of an
already installed row, including all of that row's child coordinates. -/
theorem higher_shift_invisible (ownerHeight : Client → ℕ)
    (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    {height target : ℕ} {m : ModulePlacement Client L C Alpha} (hm : m ∈ ms)
    (hh : m.2.height = height) (later : height < target) (r : ((Native) height m).Row) :
    physicalNormal fallback ms time slope probes load hm hh r
      (fun i => heightDirection ownerHeight target i.val) = 0 := by
  have hzero : (fun i : ((Native) height m).Coord =>
      heightDirection ownerHeight target ((Name) height m i)) = 0 := by
    funext i
    obtain ⟨n, hn, hname, depth, ha⟩ :=
      coordinate_names_owner fallback ms time slope probes load height m hm hh i
    have h := ha.height
    have he : ownerHeight (((Name) height m i).1) ≠ target := by
      rw [hname, owner n hn]
      omega
    simp [heightDirection, he]
  change ((Native) height m).normal r
    (fun i => heightDirection ownerHeight target ((Name) height m i)) = 0
  rw [hzero, map_zero]

/-- The compiled coefficients share the same immobility property. -/
theorem earlier_row_unchanged (ownerHeight : Client → ℕ)
    (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    {height target : ℕ} {m : ModulePlacement Client L C Alpha} (hm : m ∈ ms)
    (hh : m.2.height = height) (later : height < target) (r : ((Native) height m).Row) :
    Localization.evaluate
      (coefficient (physicalNormal fallback ms time slope probes load hm hh r))
      (fun i => heightDirection ownerHeight target i.val) = 0 := by
  rw [evaluate_coefficient]
  exact higher_shift_invisible fallback ms time slope probes load ownerHeight owner hm hh later r

omit [Fintype Client] in
/-- At its own positive height, the global height shift is exactly the
local half shift on these coordinates and fixes the children. -/
theorem own_positive_shift (ownerHeight : Client → ℕ)
    (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (height : ℕ) {m : ModulePlacement Client L C Alpha} (hm : m ∈ ms)
    (hh : m.2.height = height + 1) :
    (fun i : ((Native) (height + 1) m).Coord =>
      heightDirection ownerHeight (height + 1) ((Name) (height + 1) m i)) = halfShift := by
  have hmHeight : ownerHeight m.1 = height + 1 := (owner m hm).trans hh
  funext i
  rcases i with i | i | ⟨i,c⟩ | ⟨i,c⟩ | ⟨j,k⟩
  · change heightDirection ownerHeight (height + 1) (m.1,.common i false) = 1/2
    simp [heightDirection, hmHeight]
  · change heightDirection ownerHeight (height + 1) (m.1,.common i true) = 1/2
    simp [heightDirection, hmHeight]
  · change heightDirection ownerHeight (height + 1) (m.1,.color i false c) = 1/2
    simp [heightDirection, hmHeight]
  · change heightDirection ownerHeight (height + 1) (m.1,.color i true c) = 1/2
    simp [heightDirection, hmHeight]
  · let child := (children ms m.1 height).get j
    have hChild := mem_children_iff.mp (List.get_mem (children ms m.1 height) j)
    obtain ⟨n,hn,hname,nDepth,ha⟩ := coordinate_names_owner fallback ms time slope probes load
      height child hChild.1 hChild.2.1 k
    have hAncestor := ha.height
    have hChildHeight : child.2.height = height := hChild.2.1
    have h : ownerHeight (((Name) height child k).1) ≠ height + 1 := by
      rw [hname, owner n hn]
      omega
    change heightDirection ownerHeight (height + 1) ((Name) height child k) = 0
    simp [heightDirection, h]

omit [Fintype Client] in
/-- The global leaf translation is by one on the single coordinate of
each leaf output. -/
theorem own_leaf_shift (ownerHeight : Client → ℕ)
    (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    {m : ModulePlacement Client L C Alpha} (hm : m ∈ ms) (hh : m.2.height = 0) :
    (fun i : ((Native) 0 m).Coord =>
      heightDirection ownerHeight 0 ((Name) 0 m i)) = fun _ => 1 := by
  funext i
  change heightDirection ownerHeight 0 (m.1, .leaf i) = 1
  simp [heightDirection, owner m hm, hh]

end HirschJournal.Scheduler.Layout
