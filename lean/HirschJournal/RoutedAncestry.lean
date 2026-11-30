import HirschJournal.AttachmentSupport
import HirschJournal.PhysicalOutputs

/-!
# Tracing the actual routed request occurrences (§§4.5, 6)

The traversal records the incoming resource letter at each occurrence.
Dropping list advances from such a route gives exactly the price
attachment path read by the physical outputs.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

variable {Client L C A : Type}
variable [Fintype L] [Fintype A] [DecidableEq L]

/-- One genuine resource step from a parent's routed option to a child. -/
structure ResourceStep (Client L C A : Type) where
  child : Client
  parent : Client
  placement : Placement Client L C A
  option : Letter L A

abbrev TracedPlacement (Client L C A : Type) :=
  ModulePlacement Client L C A × List (ResourceStep Client L C A)

/-- The same traversal as the compiler with the resource edges retained.
The most recent edge is first. -/
def tracedModules (first : L) :
    (depth : ℕ) → List (ResourceRequest Client L A depth) →
      Placement Client L C A → (Client → List (ResourceStep Client L C A)) →
      List (TracedPlacement Client L C A)
  | 0, roots, p, before => roots.map fun i => ((i,p), before i)
  | depth+1, roots, p, before => roots.flatMap fun node =>
      ((node.1,p), before node.1) :: Finset.univ.toList.flatMap fun letter =>
        match p.route first node.1 letter with
        | none => []
        | some next => tracedModules first depth (node.2 letter) next
            (fun child => ⟨child,node.1,p,letter⟩ :: before node.1)

/-- Forgetting annotations gives the actual scheduler module list, in the
same occurrence order. -/
theorem traced_modules_project (first : L) :
    ∀ depth roots p before, (tracedModules (Client := Client) (L := L) (C := C) (A := A)
      first depth roots p before).map Prod.fst = modules first depth roots p := by
  intro depth
  induction depth with
  | zero =>
    intro roots p before
    change List Client at roots
    change (roots.map (fun i => ((i,p), before i))).map Prod.fst = roots.map (fun i => (i,p))
    rw [List.map_map]
    rfl
  | succ depth ih =>
    intro roots p before
    simp only [tracedModules, modules, List.map_flatMap]
    apply congrArg (List.flatMap · roots)
    funext node
    simp only [List.map_cons, List.map_flatMap]
    congr 1
    apply congrArg (List.flatMap · Finset.univ.toList)
    funext option
    cases p.route first node.1 option with
    | none => rfl
    | some next => exact ih _ _ _

/-- A traced occurrence takes at most one resource letter at each
remaining depth. -/
theorem traced_length (first : L) :
    ∀ depth (roots : List (ResourceRequest Client L A depth)) (p : Placement Client L C A)
      (before : Client → List (ResourceStep Client L C A)) bound,
      (∀ i, (before i).length ≤ bound) →
      ∀ item ∈ tracedModules first depth roots p before, item.2.length ≤ depth+bound := by
  intro depth
  induction depth with
  | zero =>
    intro roots p before bound bounded item found
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp found
    simpa only [Nat.zero_add] using bounded i
  | succ depth ih =>
    intro roots p before bound bounded item found
    obtain ⟨node,_,listed⟩ := List.mem_flatMap.mp found
    rcases List.mem_cons.mp listed with rfl | children
    · exact (bounded node.1).trans (Nat.le_add_left _ _)
    · obtain ⟨option,_,here⟩ := List.mem_flatMap.mp children
      cases next : p.route first node.1 option with
      | none => simp [next] at here
      | some placed =>
        rw [next] at here
        have hb (c : Client) :
            ((⟨c,node.1,p,option⟩ : ResourceStep Client L C A) :: before node.1).length ≤ bound+1 :=
          Nat.succ_le_succ (bounded _)
        exact (ih (node.2 option) placed _ _ hb item here).trans_eq (by omega)

/-- List advances add no material parent to a representative. -/
def priceTrail (steps : List (ResourceStep Client L C A)) : List (Client × L × ℕ) :=
  steps.filterMap fun s => match s.option with
    | .price label => some (s.parent,label,s.placement.height)
    | _ => none

omit [Fintype L] [Fintype A] [DecidableEq L] in
private theorem chain_retarget {global : List (ModulePlacement Client L C A)}
    {origin target root : ModulePlacement Client L C A} {path : List (Client × L × ℕ)}
    (chain : AttachmentChain global origin root path) (member : target ∈ global)
    (height : target.2.height = origin.2.height) (parent : target.2.parent = origin.2.parent)
    (rootMem : root ∈ global) :
    ∃ result ∈ global, AttachmentChain global target result path := by
  cases chain with
  | root hr => exact ⟨target, member, .root (parent.trans hr)⟩
  | step hm he hh rest => exact ⟨root, rootMem, .step hm (parent.trans he) (height ▸ hh) rest⟩

/-- The price subsequence of an annotated resource route is an actual
material attachment chain in the installed module list. -/
theorem traced_price_chain (first : L) (h H : ℕ)
    (roots : List (ResourceRequest Client L A (h+2*H))) :
    let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
    let global := modules first (h+2*H) roots p
    ∀ m route, (m,route) ∈ tracedModules first (h+2*H) roots p (fun _ => []) →
      ∃ root ∈ global, AttachmentChain global m root (priceTrail route) := by
  let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
  let global := modules first (h+2*H) roots p
  change ∀ m route, (m,route) ∈ tracedModules first _ roots p (fun _ => []) →
      ∃ root ∈ global, AttachmentChain global m root (priceTrail route)
  suffices walk : ∀ depth roots p before,
      (∀ m ∈ modules first depth roots p, m ∈ global) →
      (∀ client, (client,p) ∈ global →
        ∃ root ∈ global, AttachmentChain global (client,p) root (priceTrail (before client))) →
      ∀ m route, (m,route) ∈ tracedModules first depth roots p before →
        ∃ root ∈ global, AttachmentChain global m root (priceTrail route) by
    exact walk _ _ p _ (fun _ hm => hm)
      (fun client member => ⟨(client,p),member,.root rfl⟩)
  intro depth
  induction depth with
  | zero =>
    intro roots p before sub begin m route hm
    obtain ⟨c, hc, same⟩ := List.mem_map.mp hm
    cases same
    exact begin c (sub _ (mem_modules hc))
  | succ depth ih =>
    intro roots p before sub begin m route hm
    obtain ⟨node, hn, found⟩ := List.mem_flatMap.mp hm
    have current : (node.1,p) ∈ global := sub _ (mem_modules hn)
    rcases List.mem_cons.mp found with same | nested
    · cases same
      exact begin _ current
    obtain ⟨option, _, deeper⟩ := List.mem_flatMap.mp nested
    cases routeEq : p.route first node.1 option with
    | none => simp [routeEq] at deeper
    | some next =>
      rw [routeEq] at deeper
      apply ih _ next _ (fun m hm => sub m (modules_child_subset hn routeEq m hm)) ?_ _ _ deeper
      intro client member
      obtain ⟨root, rootMember, ancestor⟩ := begin _ current
      cases option with
      | price i =>
        by_cases height : 0 < p.height
        · have eq : p.down node.1 i = next := by simpa [Placement.route,height] using routeEq
          subst next
          have hh : (p.down node.1 i).height + 1 = p.height := by
            simp [Placement.down]
            omega
          exact ⟨root, rootMember, .step current rfl hh ancestor⟩
        · simp [Placement.route,height] at routeEq
      | common i part a =>
        by_cases height : 0 < p.height ∧ 0 < p.commonDepth
        · have eq : p.advanceCommon node.1 i part a = next := by simpa [Placement.route,height] using routeEq
          subst next
          exact chain_retarget ancestor member rfl rfl rootMember
        · simp [Placement.route,height] at routeEq
      | color i part a =>
        by_cases height : 0 < p.colorDepth ∧ (0 < p.height ∨ i = first ∧ part = false)
        · have eq : p.advanceColor node.1 i part a = next := by simpa [Placement.route,height] using routeEq
          subst next
          exact chain_retarget ancestor member rfl rfl rootMember
        · simp [Placement.route,height] at routeEq

/-- Each edge in a compiled route is the incoming edge at the named
child occurrence, which also appears in the same traced layout. -/
theorem traced_edge_at_child (first : L) (h H : ℕ)
    (roots : List (ResourceRequest Client L A (h+2*H))) :
    let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
    let global := tracedModules first (h+2*H) roots p (fun _ => [])
    ∀ item ∈ global, ∀ e ∈ item.2,
      ∃ p tail, ((e.child,p),e::tail) ∈ global := by
  let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
  let global := tracedModules first (h+2*H) roots p (fun _ => [])
  let witnessed (e : ResourceStep Client L C A) := ∃ p tail, ((e.child,p),e::tail) ∈ global
  suffices walk : ∀ depth roots p before,
      (∀ item ∈ tracedModules first depth roots p before, item ∈ global) →
      (∀ node ∈ roots, ∀ e ∈ before (clientOf depth node), witnessed e) →
      ∀ item ∈ tracedModules first depth roots p before, ∀ e ∈ item.2, witnessed e by
    exact walk _ _ p _ (fun _ hm => hm) (by simp)
  intro depth
  induction depth with
  | zero =>
    intro roots p before sub good item seen e incoming
    obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp seen
    exact good raw hraw e incoming
  | succ depth ih =>
    intro roots p before sub good item seen e incoming
    obtain ⟨raw, hraw, same⟩ := List.mem_flatMap.mp seen
    rcases List.mem_cons.mp same with rfl | nested
    · exact good raw hraw e incoming
    · obtain ⟨a, ha, next⟩ := List.mem_flatMap.mp nested
      cases hr : p.route first raw.1 a with
      | none => simp [hr] at next
      | some place =>
        rw [hr] at next
        let nextBefore (c : Client) := ⟨c,raw.1,p,a⟩ :: before raw.1
        have subset (result) (has : result ∈ tracedModules first depth (raw.2 a) place nextBefore) :
            result ∈ global := by
          apply sub
          exact List.mem_flatMap.mpr ⟨raw, hraw, List.mem_cons_of_mem _
            (List.mem_flatMap.mpr ⟨a,ha, by rwa [hr]⟩)⟩
        apply ih _ place nextBefore subset ?_ _ next _ incoming
        intro node nodeMem step stepMem
        rcases List.mem_cons.mp stepMem with rfl | old
        · refine ⟨place, before raw.1, subset _ ?_⟩
          cases depth with
          | zero => exact List.mem_map.mpr ⟨node,nodeMem,rfl⟩
          | succ depth => exact List.mem_flatMap.mpr ⟨node,nodeMem,List.mem_cons_self⟩
        · exact good raw hraw step old

/-- Two resource steps crossing the same child occurrence coincide under
the native duplicate-free layout invariant. -/
theorem traced_edges_injective (first : L) (h H : ℕ)
    (roots : List (ResourceRequest Client L A (h+2*H))) :
    let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
    let global := tracedModules first (h+2*H) roots p (fun _ => [])
    ((modules first (h+2*H) roots p).map Prod.fst).Nodup →
    ∀ {x y : ResourceStep Client L C A},
      (∃ item ∈ global, x ∈ item.2) →
      (∃ item ∈ global, y ∈ item.2) →
      x.child = y.child → x = y := by
  let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
  let global := tracedModules first (h+2*H) roots p (fun _ => [])
  dsimp only
  intro uniq x y xhave yhave he
  obtain ⟨a, ha, hax⟩ := xhave
  obtain ⟨b, hb, hby⟩ := yhave
  obtain ⟨px, tx, hx⟩ := traced_edge_at_child (C := C) first h H roots a ha x hax
  obtain ⟨py, ty, hy⟩ := traced_edge_at_child (C := C) first h H roots b hb y hby
  have nodup : (global.map (fun q => q.1.1)).Nodup := by
    rw [show (fun q : TracedPlacement Client L C A => q.1.1) = Prod.fst ∘ Prod.fst from rfl,
      ← List.map_map, traced_modules_project]
    exact uniq
  have same := List.inj_on_of_nodup_map nodup hx hy he
  exact (List.cons.inj (congrArg Prod.snd same)).1

/-- The tail beyond an incoming resource edge is the actual traced
route at its parent. -/
theorem traced_edge_at_parent (first : L) (h H : ℕ)
    (roots : List (ResourceRequest Client L A (h+2*H))) :
    let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
    let global := tracedModules first (h+2*H) roots p (fun _ => [])
    ∀ item ∈ global, ∀ front edge tail, item.2 = front ++ edge::tail →
      ((edge.parent,edge.placement),tail) ∈ global ∧
        ∃ next, edge.placement.route first edge.parent edge.option = some next := by
  let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
  let global := tracedModules first (h+2*H) roots p (fun _ => [])
  let witnessed (edge : ResourceStep Client L C A) (tail : List (ResourceStep Client L C A)) :=
    ((edge.parent,edge.placement),tail) ∈ global ∧
      ∃ next, edge.placement.route first edge.parent edge.option = some next
  suffices walk : ∀ depth roots p before,
      (∀ item ∈ tracedModules first depth roots p before, item ∈ global) →
      (∀ node ∈ roots, ∀ front edge tail, before (clientOf depth node) = front ++ edge::tail →
        witnessed edge tail) →
      ∀ item ∈ tracedModules first depth roots p before, ∀ front edge tail,
        item.2 = front ++ edge::tail → witnessed edge tail by
    exact walk _ _ p _ (fun _ hm => hm) (by simp)
  intro depth
  induction depth with
  | zero =>
    intro roots p before sub good item seen front edge tail incoming
    obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp seen
    exact good raw hraw front edge tail incoming
  | succ depth ih =>
    intro roots p before sub good item seen front edge tail incoming
    obtain ⟨raw, hraw, same⟩ := List.mem_flatMap.mp seen
    rcases List.mem_cons.mp same with rfl | nested
    · exact good raw hraw front edge tail incoming
    · obtain ⟨a, ha, next⟩ := List.mem_flatMap.mp nested
      cases hr : p.route first raw.1 a with
      | none => simp [hr] at next
      | some place =>
        rw [hr] at next
        let nextBefore (c : Client) := ⟨c,raw.1,p,a⟩ :: before raw.1
        have subset (result) (has : result ∈ tracedModules first depth (raw.2 a) place nextBefore) :
            result ∈ global := by
          apply sub
          exact List.mem_flatMap.mpr ⟨raw, hraw, List.mem_cons_of_mem _
            (List.mem_flatMap.mpr ⟨a,ha, by rwa [hr]⟩)⟩
        refine ih _ place nextBefore subset ?_ _ next _ _ _ incoming
        intro node nodeMem front edge tail incoming
        cases front with
        | nil =>
          have eq : (⟨clientOf depth node,raw.1,p,a⟩ : ResourceStep Client L C A) = edge ∧
              before raw.1 = tail := List.cons.inj incoming
          rw [← eq.1, ← eq.2]
          exact ⟨sub _ (List.mem_flatMap.mpr ⟨raw,hraw,List.mem_cons_self⟩), place,hr⟩
        | cons frontHead frontTail =>
          exact good raw hraw frontTail edge tail (List.cons.inj incoming).2

/-- The footprint at an actual resource step uses the corresponding
price coordinates or the corresponding request ancestor. -/
def stepCharge (ε : ℕ → ℝ) (step : ResourceStep Client L C A) :
    SupportCount.Advance (Coordinate Client L C) C :=
  match step.option with
  | .price i => chargedPrice ε (step.parent, i, step.placement.height)
  | .common i part _ => .common (step.parent, .common i part)
  | .color i part _ => .color (fun c => (step.parent, step.placement.colorSlot i part c))

omit [Fintype L] [Fintype A] [DecidableEq L] in
theorem charge_fold_eq (ε : ℕ → ℝ) (route : List (ResourceStep Client L C A))
    (base : SupportCount.Form (Coordinate Client L C)) :
    SupportCount.propagate (stepCharge ε) route base = propagatedNormal ε (priceTrail route) base := by
  induction route generalizing base with
  | nil => rfl
  | cons step tail ih =>
    obtain ⟨client, parent, placement, option⟩ := step
    cases option
    · exact ih _
    · exact ih _
    · exact ih _

end HirschJournal.Scheduler.Layout
