import HirschJournal.HeightExactness

/-! The actual compiled ordinary rows have an individual floor on every
declared coordinate of the resource-layout scheduler. -/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout.Panel

open _root_.HirschJournal.Scheduler.Localization

variable {Client L C Alpha T P : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype P]
variable {ms : List (ModulePlacement Client L C Alpha)}
variable (panel : Panel (T := T) (P := P) ms) (fallback : L)

variable (p : P)

local notation "Native" => nativeSlice fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p)
local notation "Name" => coordinateNames fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p)

omit [Fintype Client] [Fintype P] in
private theorem slot_floor (m : ModulePlacement Client L C Alpha) (slot : Slot L C)
    {key : ListKey Client L C Alpha} (declared : m.2.slotKey slot = some key) :
    ∃ (r : ((Native) m.2.height m).Row) (i : ((Native) m.2.height m).Coord),
      introduced fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) m.2.height m r ∧
      ((Native) m.2.height m).normal r = LinearMap.proj i ∧
      (Name) m.2.height m i = (m.1,slot) := by
  cases hh : m.2.height with
  | zero =>
    cases slot with
    | common i part => simp [Placement.slotKey, hh] at declared
    | color i part c => simp [Placement.slotKey, hh] at declared
    | leaf c => exact ⟨(c,some false),c,trivial,rfl,rfl⟩
  | succ height =>
    cases slot with
    | common i part =>
      cases part
      · exact ⟨.wFloor i,wCoord i,trivial,rfl,rfl⟩
      · exact ⟨.pLink i,pCoord i,trivial,rfl,rfl⟩
    | color i part c =>
      cases part
      · exact ⟨.fLink i c,fCoord i c,trivial,rfl,rfl⟩
      · exact ⟨.gLink i c,gCoord i c,trivial,rfl,rfl⟩
    | leaf c => simp [Placement.slotKey, hh] at declared

omit [Fintype Client] [Fintype P] in
include p in
/-- An individual floor is authored at the height of its true owner. -/
theorem authored_floor (i : PointCoord (ms := ms)) :
    ∃ h, (∃ m ∈ ms, m.1 = i.val.1 ∧ m.2.height = h) ∧
      ∃ r : panel.Authored fallback h, r.1 = p ∧ panel.normal fallback h r = LinearMap.proj i := by
  obtain ⟨originalKey,membership⟩ := i.property
  obtain ⟨⟨client,pos⟩,member,hslot⟩ := List.mem_flatMap.mp membership
  obtain ⟨slot, _, he⟩ := List.mem_filterMap.mp hslot
  cases hc : pos.slotKey slot with
  | none => simp [hc] at he
  | some key =>
    have hi : (client,slot) = i.val := by
      have hh : ((client,slot),key) = (i.val,originalKey) := by simpa [hc] using he
      exact congrArg Prod.fst hh
    let m : ModulePlacement Client L C Alpha := (client,pos)
    obtain ⟨j,hj⟩ := List.get_of_mem member
    change ms[j] = m at hj
    let h := m.2.height
    have hHeight : ms[j].2.height = h := congrArg (fun m => m.2.height) hj
    have hn : ms[j].2.slotKey slot = some key := by
      rw [hj]
      exact hc
    obtain ⟨r,v,hOwn,hNormal,hName⟩ := panel.slot_floor fallback p ms[j] slot hn
    have hCast : ∀ h' (he : ms[j].2.height = h'),
        ∃ (r : ((Native) h' ms[j]).Row) (v : ((Native) h' ms[j]).Coord),
        introduced fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) h' ms[j] r ∧
        ((Native) h' ms[j]).normal r = LinearMap.proj v ∧
        (Name) h' ms[j] v = (ms[j].1,slot) := by
      intro h' he
      subst h'
      exact ⟨r,v,hOwn,hNormal,hName⟩
    obtain ⟨r,v,hOwn,hNormal,hName⟩ := hCast h hHeight
    let source : panel.Authored fallback h := ⟨p,⟨j,hHeight⟩,⟨r,hOwn⟩⟩
    refine ⟨h,⟨m,member,congrArg Prod.fst hi,rfl⟩,source,rfl,?_⟩
    apply LinearMap.ext
    intro y
    change ((Native) h ms[j]).normal r
      (y ∘ declaredNames fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p)
        (List.get_mem ms j) hHeight) = y i
    rw [hNormal]
    have he :
        declaredNames fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p)
          (List.get_mem ms j) hHeight v = i := by
      apply Subtype.ext
      change (Name) h ms[j] v = i.val
      rw [hName, hj]
      exact hi
    change y (declaredNames fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p)
      (List.get_mem ms j) hHeight v) = y i
    rw [he]

omit [Fintype P] in
include p in
/-- Every declared coordinate is owned by an additional individual
floor row, beyond the class outputs. -/
theorem ExactStage.individual_floors {depth : ℕ} (stage : ExactStage panel fallback depth)
    (heightBound : ∀ m ∈ ms, m.2.height < depth) (i : PointCoord (ms := ms)) :
    ∃ r : stage.stage.installed.Row, (stage.stage.installed.rows r).normal = LinearMap.proj i := by
  obtain ⟨h,⟨m,hm,_,hh⟩,row,_,he⟩ := panel.authored_floor fallback p i
  obtain ⟨r,hr⟩ := stage.stage.present h (hh ▸ heightBound m hm) row
  refine ⟨r,?_⟩
  apply LinearMap.ext
  intro y
  simp only [BlockingRow.normal, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply]
  change evaluate (stage.stage.installed.rows r).coefficients y = y i
  rw [hr, evaluate_coefficient, he]
  rfl

end HirschJournal.Scheduler.Layout.Panel
