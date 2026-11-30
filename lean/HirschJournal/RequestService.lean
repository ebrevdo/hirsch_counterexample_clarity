import HirschJournal.RequestLayout

/-!
# Service by the tight clients

This is the list induction in §4.5. A call may serve a client immediately,
advance a missing common or probed-color request in the scheduler forest,
or use the positive-height geometric descent at a price label.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout

variable {Client Label Color Alpha : Type}
variable [DecidableEq Label] [Fintype Label] [Fintype Alpha] [Fintype Color]

omit [DecidableEq Label] [Fintype Label] [Fintype Alpha] [Fintype Color] in
private theorem advance_at_missing {e : List (Entry Client Label Color Alpha)}
    {U : Set (Coordinate Client Label Color)} {key : ListKey Client Label Color Alpha}
    {coord : Coordinate Client Label Color} (hentry : (coord, key) ∈ e)
    {d : ℕ} (hv : Viable (schedulerList e d key) U) (hmiss : coord ∉ U) :
    0 < d ∧ ∃ a : Alpha, Viable (schedulerList e (d - 1) (.child coord a)) U := by
  cases d with
  | zero => exact False.elim (hmiss (coordinate_of_viable_list hentry hv))
  | succ d => exact ⟨Nat.succ_pos _, advance_of_viable_list hentry hv hmiss⟩

/-- Every retained common slot required by a positive-height module. -/
def CommonPresent (U : Set (Coordinate Client Label Color))
    (p : Placement Client Label Color Alpha) (client : Client) : Prop :=
  ∀ i part, 0 < p.height → (client, .common i part) ∈ U

/-- All slots of this color, with the single leaf slot at height zero. -/
def ColorPresent (U : Set (Coordinate Client Label Color))
    (p : Placement Client Label Color Alpha) (client : Client) (probe : Color) : Prop :=
  ∀ i part, (client, p.colorSlot i part probe) ∈ U

/-- The geometric interface consists of an invariant at each attachment
and the local vertex alternative. In particular the invariant depends on
the attachment and height alone, so list advances do not disturb it. -/
structure VertexData
    (global : List (ModulePlacement Client Label Color Alpha))
    (U : Set (Coordinate Client Label Color)) (probe : Color) (tight : Set Client) where
  good : ℕ → Option (Client × Label) → Prop
  next : ∀ client p, (client, p) ∈ global → good p.height p.parent →
    CommonPresent U p client → ColorPresent U p client probe →
    client ∈ tight ∨ ∃ i, 0 < p.height ∧ good (p.height - 1) (some (client, i))

/-- Every request read by a call is served by tight clients when both of
its required scheduler lists are served and its attachment has the
geometric invariant. Each descent serves an entire resource child list. -/
theorem viable_of_call {first : Label} {U : Set (Coordinate Client Label Color)}
    {probe : Color} {tight : Set Client}
    {global : List (ModulePlacement Client Label Color Alpha)}
    (geom : VertexData global U probe tight) :
    ∀ depth roots (p : Placement Client Label Color Alpha),
      p.cost ≤ depth → (∀ m ∈ modules first depth roots p, m ∈ global) →
      Viable (schedulerList (entries global) p.commonDepth p.commonList) U →
      Viable (schedulerList (entries global) p.colorDepth (p.colorList probe)) U →
      geom.good p.height p.parent → Viable roots tight := by
  classical
  intro depth
  induction depth with
  | zero =>
    intro roots p hcost hsub hcommon hcolor hgood node hn
    have hheight : p.height = 0 := by unfold Placement.cost at hcost; omega
    have hcolorDepth : p.colorDepth = 0 := by unfold Placement.cost at hcost; omega
    have hmodule := hsub _ (mem_modules hn)
    change (node, p) ∈ global at hmodule
    have hleaf := entry_of_module hmodule
      (slot := Slot.leaf probe) (key := p.colorList probe) (by simp [Placement.slotKey, hheight])
    have hp : ColorPresent U p node probe := by
      intro i part
      simp only [Placement.colorSlot, hheight, ite_true]
      apply coordinate_of_viable_list hleaf
      rwa [hcolorDepth] at hcolor
    have hc : CommonPresent U p node := by
      intro i part hi
      omega
    rcases geom.next node p hmodule hgood hc hp with h | ⟨i, hi, _⟩
    · exact h
    · omega
  | succ depth ih =>
    intro roots p hcost hsub hcommon hcolor hgood node hn
    have hmodule := hsub _ (mem_modules hn)
    change (node.1, p) ∈ global at hmodule
    change node.1 ∈ tight ∨ ∃ a, Viable (node.2 a) tight
    have descend {letter : Letter Label Alpha} {next : Placement Client Label Color Alpha}
        (hroute : p.route first node.1 letter = some next)
        (hC : Viable (schedulerList (entries global) next.commonDepth next.commonList) U)
        (hP : Viable (schedulerList (entries global) next.colorDepth (next.colorList probe)) U)
        (hG : geom.good next.height next.parent) : Viable (node.2 letter) tight := by
      have h := Placement.route_cost hroute
      exact ih (node.2 letter) next (by omega)
        (fun m hm => hsub m (modules_child_subset hn hroute m hm)) hC hP hG
    by_cases hC : CommonPresent U p node.1
    · by_cases hP : ColorPresent U p node.1 probe
      · rcases geom.next node.1 p hmodule hgood hC hP with htight | ⟨i, hi, hg⟩
        · exact Or.inl htight
        · refine Or.inr ⟨.price i, descend (next := p.down node.1 i) ?_ hcommon hcolor hg⟩
          simp [Placement.route, hi]
      · have hm : ∃ i part, (node.1, p.colorSlot i part probe) ∉ U := by
          simpa only [ColorPresent, not_forall] using hP
        obtain ⟨i, part, hmiss⟩ := hm
        let nextLabel := if p.height = 0 then first else i
        let nextPart := if p.height = 0 then false else part
        have hsame : p.colorSlot nextLabel nextPart probe = p.colorSlot i part probe := by
          by_cases h : p.height = 0 <;> simp [Placement.colorSlot, h, nextLabel, nextPart]
        have hok : 0 < p.height ∨ nextLabel = first ∧ nextPart = false := by
          by_cases h : p.height = 0
          · exact Or.inr (by simp [nextLabel, nextPart, h])
          · exact Or.inl (Nat.pos_of_ne_zero h)
        have hk : p.slotKey (p.colorSlot i part probe) = some (p.colorList probe) := by
          by_cases h : p.height = 0 <;> simp [Placement.slotKey, Placement.colorSlot, h,
            Nat.pos_of_ne_zero]
        obtain ⟨hdepth, a, hv⟩ := advance_at_missing (entry_of_module hmodule hk) hcolor hmiss
        refine Or.inr ⟨.color nextLabel nextPart a, descend
          (next := p.advanceColor node.1 nextLabel nextPart a) ?_ hcommon ?_ hgood⟩
        · simp [Placement.route, hdepth, hok]
        · simpa only [Placement.advanceColor, hsame] using hv
    · have hm : ∃ i part, 0 < p.height ∧ (node.1, Slot.common i part) ∉ U := by
        simpa only [CommonPresent, not_forall, not_imp, exists_prop] using hC
      obtain ⟨i, part, hheight, hmiss⟩ := hm
      have hk : p.slotKey (.common i part) = some p.commonList := by simp [Placement.slotKey, hheight]
      obtain ⟨hdepth, a, hv⟩ := advance_at_missing (entry_of_module hmodule hk) hcommon hmiss
      refine Or.inr ⟨.common i part a, descend (next := p.advanceCommon node.1 i part a) ?_
        hv hcolor hgood⟩
      simp [Placement.route, hheight, hdepth]

/-- At the initial call the common list and the probed color list are the
same scheduler root list. The full resource depth pays for all the routes. -/
theorem tight_clients_viable (first : Label) (h H : ℕ)
    (roots : List (ResourceRequest Client Label Alpha (h + 2 * H)))
    (U : Set (Coordinate Client Label Color)) (probe : Color) (tight : Set Client)
    (geom : VertexData (modules first (h + 2 * H) roots (Placement.initial h H)) U probe tight)
    (top_good : geom.good h none)
    (schedulerViable : Viable
      (schedulerList (entries (modules first (h + 2 * H) roots (Placement.initial h H))) H .root) U) :
    Viable roots tight := by
  apply viable_of_call geom (h + 2 * H) roots (Placement.initial h H)
  · simp [Placement.cost, Placement.initial]
    omega
  · exact fun _ h => h
  · exact schedulerViable
  · exact schedulerViable
  · exact top_good

end HirschJournal.Scheduler.Layout
