import HirschJournal.RequestNames

/-!
# Unique request names in the scheduler forest (§4.5)

An installed coordinate is inserted in one scheduler list. A nonroot list
is named by the parent coordinate and the chosen letter. The unique
insertion then gives each reachable list a unique route from the root.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

variable {Client Label Color Alpha : Type}

abbrev Entries (Client Label Color Alpha : Type) := List (Entry Client Label Color Alpha)

section Routing

variable {e : Entries Client Label Color Alpha}

private def atList (e : Entries Client Label Color Alpha) (key : ListKey Client Label Color Alpha) :
    Entries Client Label Color Alpha := by
  classical
  exact e.filter fun item => item.2 = key

private theorem mem_atList {item : Entry Client Label Color Alpha} {key : ListKey Client Label Color Alpha} :
    item ∈ atList e key ↔ item ∈ e ∧ item.2 = key := by
  classical
  simp [atList]

/-- Every produced entry has one list key, provided its coordinate is
inserted once. -/
private theorem same_key (unique : (e.map Prod.fst).Nodup)
    {c : Coordinate Client Label Color} {left right : ListKey Client Label Color Alpha}
    (hl : (c, left) ∈ e) (hr : (c, right) ∈ e) : left = right :=
  congrArg Prod.snd (List.inj_on_of_nodup_map unique hl hr rfl)

inductive ListRoute (e : Entries Client Label Color Alpha) :
    ListKey Client Label Color Alpha → List (ListKey Client Label Color Alpha) → Prop
  | root : ListRoute e .root [.root]
  | extend {key c a route} (placement : (c, key) ∈ e)
      (previous : ListRoute e key route) :
      ListRoute e (.child c a) (route ++ [.child c a])

theorem ListRoute.unique (unique : (e.map Prod.fst).Nodup)
    {key : ListKey Client Label Color Alpha} {l r : List (ListKey Client Label Color Alpha)}
    (hl : ListRoute e key l) (hr : ListRoute e key r) : l = r := by
  induction hl generalizing r with
  | root =>
    cases hr
    rfl
  | @extend key c a route hp hpath ih =>
    cases hr with
    | extend hp' hpath' =>
      have hsame := same_key unique hp hp'
      subst hsame
      exact congrArg (· ++ [.child c a]) (ih hpath')

variable [Fintype Alpha]

private theorem names_zero (e : Entries Client Label Color Alpha)
    (key : ListKey Client Label Color Alpha) :
    Request.allNames 0 (schedulerList e 0 key) = (atList e key).map Prod.fst := rfl

private theorem names_succ (e : Entries Client Label Color Alpha) (d : ℕ)
    (key : ListKey Client Label Color Alpha) :
    Request.allNames (d + 1) (schedulerList e (d + 1) key) =
      (atList e key).flatMap (fun item => item.1 :: Finset.univ.toList.flatMap (fun a : Alpha =>
        Request.allNames d (schedulerList e d (.child item.1 a)))) := by
  change ((atList e key).map (fun item =>
    (item.1, fun a : Alpha => schedulerList e d (.child item.1 a)))).flatMap
    (fun node : Coordinate Client Label Color × (Alpha → List (Request (Coordinate Client Label Color) Alpha d)) =>
      node.1 :: Finset.univ.toList.flatMap (fun a : Alpha => Request.allNames d (node.2 a))) = _
  rw [List.flatMap_map]

/-- A name found below an accessible list has a route extending the route
to that list. -/
private theorem member_route (e : Entries Client Label Color Alpha) :
    ∀ d {key route}, ListRoute e key route → ∀ c,
      c ∈ Request.allNames d (schedulerList e d key) →
      ∃ finish full, (c, finish) ∈ e ∧ ListRoute e finish full ∧ route.IsPrefix full := by
  intro d
  induction d with
  | zero =>
    intro key route path c hc
    rw [names_zero] at hc
    obtain ⟨item, hm, rfl⟩ := List.mem_map.mp hc
    obtain ⟨he, hk⟩ := mem_atList.mp hm
    exact ⟨key, route, hk ▸ he, path, List.prefix_refl _⟩
  | succ d ih =>
    intro key route path c hc
    rw [names_succ] at hc
    obtain ⟨item, hm, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨he, hk⟩ := mem_atList.mp hm
    have itemAt : (item.1, key) ∈ e := hk ▸ he
    rcases List.mem_cons.mp hc with eq | hm'
    · exact ⟨key, route, eq ▸ itemAt, path, List.prefix_refl _⟩
    · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hm'
      obtain ⟨finish, full, here, trail, hpref⟩ :=
        ih (ListRoute.extend (a := a) itemAt path) c ha
      exact ⟨finish, full, here, trail, (List.prefix_append _ _).trans hpref⟩

private theorem no_parent_name_in_children (unique : (e.map Prod.fst).Nodup)
    {key route} (path : ListRoute e key route) {owner child : Coordinate Client Label Color}
    (ownerAt : (owner, key) ∈ e) (childAt : (child, key) ∈ e) (a : Alpha) (d : ℕ) :
    owner ∉ Request.allNames d (schedulerList e d (.child child a)) := by
  intro ho
  obtain ⟨finish, full, there, trail, hpref⟩ := member_route e d (ListRoute.extend childAt path) owner ho
  have eq := same_key unique ownerAt there
  subst finish
  have hp := path.unique unique trail
  have len := hpref.length_le
  simp only [List.length_append, List.length_singleton, ← hp] at len
  omega

private theorem disjoint_children (unique : (e.map Prod.fst).Nodup)
    {key route} (path : ListRoute e key route) {left right : Coordinate Client Label Color}
    (leftAt : (left, key) ∈ e) (rightAt : (right, key) ∈ e)
    {a b : Alpha} (distinct : ListKey.child left a ≠ ListKey.child right b) (d : ℕ) :
    (Request.allNames d (schedulerList e d (.child left a))).Disjoint
      (Request.allNames d (schedulerList e d (.child right b))) := by
  apply List.disjoint_left.mpr
  intro c hl hr
  obtain ⟨finish, full, there, trail, lp⟩ :=
    member_route e d (ListRoute.extend leftAt path) c hl
  obtain ⟨other, alt, there', trail', rp⟩ :=
    member_route e d (ListRoute.extend rightAt path) c hr
  have key_eq := same_key unique there there'
  subst other
  have path_eq := trail.unique unique trail'
  subst alt
  rw [List.prefix_iff_eq_take] at lp rp
  have hlen : (route ++ [ListKey.child left a]).length =
      (route ++ [ListKey.child right b]).length := by simp
  rw [hlen] at lp
  exact distinct (List.singleton_inj.mp (List.append_cancel_left (lp.trans rp.symm)))

/-- A valid insertion list produces a scheduler request tree with no
duplicate coordinate names when read from its root list. -/
theorem scheduler_names_nodup (e : Entries Client Label Color Alpha)
    (unique : (e.map Prod.fst).Nodup) (d : ℕ) :
    (Request.allNames d (schedulerList e d .root)).Nodup := by
  suffices claim : ∀ d {key route}, ListRoute e key route →
      (Request.allNames d (schedulerList e d key)).Nodup from
    claim d ListRoute.root
  intro d
  induction d with
  | zero =>
    intro key route path
    rw [names_zero]
    unfold atList
    exact unique.sublist (List.filter_sublist.map _)
  | succ d ih =>
    intro key route path
    rw [names_succ]
    have placed (item : Entry Client Label Color Alpha) (hm : item ∈ atList e key) :
        (item.1, key) ∈ e := by
      obtain ⟨he, hk⟩ := mem_atList.mp hm
      exact hk ▸ he
    have nodupEntries : (atList e key).Nodup :=
      (unique.of_map Prod.fst).sublist List.filter_sublist
    apply List.nodup_flatMap.mpr
    constructor
    · intro item hm
      rw [List.nodup_cons]
      refine ⟨?_, List.nodup_flatMap.mpr ⟨?_, ?_⟩⟩
      · intro hhit
        obtain ⟨a, _, hit⟩ := List.mem_flatMap.mp hhit
        exact no_parent_name_in_children unique path (placed item hm) (placed item hm) a d hit
      · intro a _
        exact ih (ListRoute.extend (a := a) (placed item hm) path)
      · apply (Finset.nodup_toList _).imp
        intro a b neq
        exact disjoint_children unique path (placed item hm) (placed item hm)
          (fun he => neq (ListKey.child.inj he).2) d
    · apply nodupEntries.imp_of_mem
      intro left right hl hr neq
      apply List.disjoint_left.mpr
      intro c hc hc'
      have hclient : left.1 ≠ right.1 := fun he => neq
        (List.inj_on_of_nodup_map unique (mem_atList.mp hl).1 (mem_atList.mp hr).1 he)
      rcases List.mem_cons.mp hc with eq | hs <;> rcases List.mem_cons.mp hc' with eq' | ht
      · exact hclient (eq.symm.trans eq')
      · subst c
        obtain ⟨a, _, hit⟩ := List.mem_flatMap.mp ht
        exact no_parent_name_in_children unique path (placed left hl) (placed right hr) a d hit
      · subst c
        obtain ⟨a, _, hit⟩ := List.mem_flatMap.mp hs
        exact no_parent_name_in_children unique path (placed right hr) (placed left hl) a d hit
      · obtain ⟨a, _, hit⟩ := List.mem_flatMap.mp hs
        obtain ⟨b, _, hit'⟩ := List.mem_flatMap.mp ht
        exact List.disjoint_left.mp
          (disjoint_children unique path (placed left hl) (placed right hr)
            (fun he => hclient (ListKey.child.inj he).1) d) hit hit'

end Routing

variable [Fintype Label] [Fintype Color]

/-- A module list with unique client names inserts each physical coordinate
at most once. The routed lists share keys when intended, while each
coordinate position in the list retains its own name. -/
theorem entries_nodup {ms : List (ModulePlacement Client Label Color Alpha)}
    (unique : (ms.map Prod.fst).Nodup) : ((entries ms).map Prod.fst).Nodup := by
  classical
  simp only [entries, List.map_flatMap]
  apply List.nodup_flatMap.mpr
  constructor
  · rintro ⟨client, p⟩ _
    let storage (slot : Slot Label Color) :=
      (p.slotKey slot).map (fun key => ((client, slot), key))
    have independently : ∀ slots : List (Slot Label Color), slots.Nodup →
        ((slots.filterMap storage).map Prod.fst).Nodup := by
      intro slots
      induction slots with
      | nil => simp
      | cons slot tail ih =>
        intro noDup
        obtain ⟨hn, ht⟩ := List.nodup_cons.mp noDup
        cases he : p.slotKey slot with
        | none =>
          rw [List.filterMap_cons_none (by simp [storage, he])]
          exact ih ht
        | some key =>
          have hs : storage slot = some ((client, slot), key) := by simp [storage, he]
          rw [List.filterMap_cons_some hs, List.map_cons, List.nodup_cons]
          refine ⟨?_, ih ht⟩
          intro hmem
          obtain ⟨entry, hm, heq⟩ := List.mem_map.mp hmem
          obtain ⟨other, ho, hget⟩ := List.mem_filterMap.mp hm
          cases hother : p.slotKey other with
          | none => simp [storage, hother] at hget
          | some key' =>
            have hpair := Option.some.inj (by simpa only [storage, hother, Option.map_some] using hget)
            rw [← hpair] at heq
            exact hn ((Prod.mk.inj heq).2 ▸ ho)
    exact independently _ (Finset.nodup_toList _)
  · apply (unique.of_map Prod.fst).imp_of_mem
    intro left right hl hr neq
    apply List.disjoint_left.mpr
    intro coord hc hc'
    have hc1 : coord.1 = left.1 := by
      obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hc
      obtain ⟨slot, _, he⟩ := List.mem_filterMap.mp hm
      cases hk : left.2.slotKey slot with
      | none => simp [hk] at he
      | some key =>
        have heq := Option.some.inj (by simpa only [hk, Option.map_some] using he)
        exact congrArg (fun x : Entry Client Label Color Alpha => x.1.1) heq.symm
    have hc2 : coord.1 = right.1 := by
      obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨slot, _, he⟩ := List.mem_filterMap.mp hm
      cases hk : right.2.slotKey slot with
      | none => simp [hk] at he
      | some key =>
        have heq := Option.some.inj (by simpa only [hk, Option.map_some] using he)
        exact congrArg (fun x : Entry Client Label Color Alpha => x.1.1) heq.symm
    exact neq (List.inj_on_of_nodup_map unique hl hr (hc1.symm.trans hc2))

/-- The routed request compiler preserves unique names from a resource
forest to the actual scheduler root forest it produces. -/
theorem compiled_names_nodup [DecidableEq Label] [Fintype Alpha] (first : Label) (h H : ℕ)
    (roots : List (ResourceRequest Client Label Alpha (h + 2*H)))
    (unique : (Request.allNames (h + 2*H) roots).Nodup) :
    (Request.allNames H (schedulerList (entries (modules (Color := Color) first
      (h + 2*H) roots (Placement.initial h H))) H .root)).Nodup := by
  apply scheduler_names_nodup
  apply entries_nodup
  apply mounted_client_nodup
  rwa [← Request.allNames_eq_layout]

end HirschJournal.Scheduler.Layout
