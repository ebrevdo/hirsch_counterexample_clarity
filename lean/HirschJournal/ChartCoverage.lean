import HirschJournal.PlacementAncestry

/-! The disjoint native charts cover every declared scheduler coordinate. -/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha T S : Type} [DecidableEq Client]
variable [Fintype L] [Fintype C] [Fintype T] [Fintype S]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C Alpha → LevelSlice L C T S)

local notation "Name" => coordinateNames fallback ms time slope probes load
local notation "Native" => nativeSlice fallback ms time slope probes load

private theorem local_slot (m : ModulePlacement Client L C Alpha) (slot : Slot L C)
    {key : ListKey Client L C Alpha} (declared : m.2.slotKey slot = some key) :
    ∃ j : ((Native) m.2.height m).Coord, ((Name) m.2.height m j) = (m.1, slot) := by
  cases hh : m.2.height with
  | zero =>
    cases slot with
    | common i part => simp [Placement.slotKey, hh] at declared
    | color i part c => simp [Placement.slotKey, hh] at declared
    | leaf c => exact ⟨c, rfl⟩
  | succ height =>
    have hp : 0 < m.2.height := by rw [hh]; exact Nat.succ_pos _
    cases slot with
    | common i part =>
      cases part
      · exact ⟨.inl i, rfl⟩
      · exact ⟨.inr (.inl i), rfl⟩
    | color i part c =>
      cases part
      · exact ⟨.inr (.inr (.inl (i,c))), rfl⟩
      · exact ⟨.inr (.inr (.inr (.inl (i,c)))), rfl⟩
    | leaf c => simp [Placement.slotKey, hh] at declared

private theorem at_owner (coord : Declared (entries ms)) :
    ∃ m ∈ ms, ∃ i : ((Native) m.2.height m).Coord, ((Name) m.2.height m i) = coord.val := by
  obtain ⟨coord, key, hentry⟩ := coord
  obtain ⟨⟨client,p⟩, hmem, hslot⟩ := List.mem_flatMap.mp hentry
  obtain ⟨slot, _, hs⟩ := List.mem_filterMap.mp hslot
  cases he : p.slotKey slot with
  | none => simp [he] at hs
  | some k =>
    have hk : ((client,slot),k) = (coord,key) := by simpa [he] using hs
    refine ⟨(client,p), hmem, ?_⟩
    obtain ⟨i, hi⟩ := local_slot fallback ms time slope probes load (client,p) slot he
    exact ⟨i, hi.trans (congrArg Prod.fst hk)⟩

private theorem step_cover {m parent : ModulePlacement Client L C Alpha}
    {label : L} (hm : m ∈ ms) (hattach : m.2.parent = some (parent.1,label))
    (hheight : m.2.height + 1 = parent.2.height)
    (i : ((Native) m.2.height m).Coord) :
    ∃ j : ((Native) parent.2.height parent).Coord,
      (Name) parent.2.height parent j = (Name) m.2.height m i := by
  let kids := children ms parent.1 m.2.height
  have hmem : m ∈ kids := mem_children_iff.mpr ⟨hm, rfl, label, hattach⟩
  obtain ⟨j,hj⟩ := List.get_of_mem hmem
  have hi : ∃ z : ((Native) m.2.height (kids.get j)).Coord,
      (Name) m.2.height (kids.get j) z = (Name) m.2.height m i := by
    rw [hj]
    exact ⟨i, rfl⟩
  obtain ⟨z,hz⟩ := hi
  have hSucc : ∃ y : ((Native) (m.2.height + 1) parent).Coord,
      (Name) (m.2.height + 1) parent y = (Name) m.2.height m i :=
    ⟨.inr (.inr (.inr (.inr ⟨j,z⟩))), hz⟩
  rwa [hheight] at hSucc

private theorem chain_cover {m root : ModulePlacement Client L C Alpha}
    {path : List (Client × L × ℕ)} (hChain : AttachmentChain ms m root path)
    (hm : m ∈ ms) (i : ((Native) m.2.height m).Coord) :
    ∃ j : ((Native) root.2.height root).Coord, (Name) root.2.height root j = (Name) m.2.height m i := by
  induction hChain with
  | root => exact ⟨i,rfl⟩
  | @step m parent root tail label hparent hattach hheight htail ih =>
    obtain ⟨j,hj⟩ := step_cover fallback ms time slope probes load hm hattach hheight i
    obtain ⟨k,hk⟩ := ih hparent j
    exact ⟨k,hk.trans hj⟩

/-- Every declared coordinate belongs to the native chart of a root
subtree; charts for distinct roots are disjoint. -/
theorem root_charts_cover
    (attached : ∀ m ∈ ms, ∃ root ∈ ms, ∃ path, AttachmentChain ms m root path)
    (coord : Declared (entries ms)) :
    ∃ root ∈ ms, root.2.parent = none ∧
      ∃ j : ((Native) root.2.height root).Coord, (Name) root.2.height root j = coord.val := by
  obtain ⟨m, hm, i, hi⟩ := at_owner fallback ms time slope probes load coord
  obtain ⟨root, hr, path, chain⟩ := attached m hm
  obtain ⟨j,hj⟩ := chain_cover fallback ms time slope probes load chain hm i
  exact ⟨root, hr, chain.ends_at_root, j, hj.trans hi⟩

/-- The root modules of the placed scheduler forest. -/
def Roots (ms : List (ModulePlacement Client L C Alpha)) :=
  {m : ModulePlacement Client L C Alpha // m ∈ ms ∧ m.2.parent = none}

/-- The fixed-time root product uses every declared coordinate exactly
once. This identifies the dependent native charts with the actual
transverse coordinate type. -/
def rootChartEquiv (distinct : (ms.map Prod.fst).Nodup)
    (attached : ∀ m ∈ ms, ∃ root ∈ ms, ∃ path, AttachmentChain ms m root path)
    (rootHeight : ∀ (a b : Roots ms), a.val.2.height = b.val.2.height) :
    (Σ a : Roots ms, ((Native) a.val.2.height a.val).Coord) ≃ Declared (entries ms) := by
  classical
  let name (a : Σ a : Roots ms, ((Native) a.val.2.height a.val).Coord) : Declared (entries ms) :=
    declaredNames fallback ms time slope probes load a.1.property.1 rfl a.2
  refine Equiv.ofBijective name ⟨?_,?_⟩
  · rintro ⟨a,x⟩ ⟨b,y⟩ hh
    have he : (Name) a.val.2.height a.val x = (Name) b.val.2.height b.val y :=
      congrArg Subtype.val hh
    by_cases hab : a = b
    · subst b
      have h := coordinateNames_injective fallback ms time slope probes load
        (distinct.of_map Prod.fst) (unique_client_of_nodup ms distinct)
        _ _ a.property.1 rfl he
      subst y
      rfl
    · have hdis : Disjoint (range ((Name) a.val.2.height a.val))
          (range ((Name) b.val.2.height b.val)) := by
        have hHeight := rootHeight a b
        rw [← hHeight]
        exact coordinateNames_disjoint_at_height fallback ms time slope probes load distinct
          a.property.1 b.property.1 rfl hHeight.symm (fun h => hab (Subtype.ext h))
      exact False.elim (disjoint_left.mp hdis ⟨x, rfl⟩ ⟨y, he.symm⟩)
  · intro coordinate
    obtain ⟨root, hroot, hparent, j, hj⟩ :=
      root_charts_cover fallback ms time slope probes load attached coordinate
    exact ⟨⟨⟨root,hroot,hparent⟩,j⟩, Subtype.ext hj⟩

variable [DecidableEq L] [Fintype Alpha]

omit [DecidableEq Client] [Fintype C] in
/-- Every top-level root has the initial module height. -/
theorem roots_have_initial_height (first : L) (h H : ℕ)
    (roots : List (ResourceRequest Client L Alpha (h + 2 * H)))
    (m : Roots (modules (Color := C) first (h + 2 * H) roots (Placement.initial h H))) :
    m.val.2.height = h := by
  rcases (modules_attach (h + 2 * H) roots (Placement.initial h H) m.val m.property.1).2
    with ⟨he, _⟩ | ⟨parent, _, i, _, hp⟩
  · exact he
  · have hn := m.property.2
    rw [hn] at hp
    cases hp

end HirschJournal.Scheduler.Layout
