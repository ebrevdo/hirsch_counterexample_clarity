import HirschJournal.SchedulerRouteCharges
import HirschJournal.JoinFootprints

/-!
# Scheduler request ancestors charged by a resource route (§6)

A key records the coordinate whose scheduler child list was selected.
The named paths of the compiled scheduler request tree consist of
exactly those parent coordinates and the active coordinate itself.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

open SupportCount

variable {Client L C A : Type}

/-- Coordinate ancestors read from a rooted list-key route, newest first. -/
def routeCoordinates (route : List (ListKey Client L C A)) : List (Coordinate Client L C) :=
  route.reverse.filterMap fun key => match key with
    | .root => none
    | .child coord _ => some coord

private theorem append_child_coordinates (prior : List (ListKey Client L C A))
    (c : Coordinate Client L C) (a : A) :
    routeCoordinates (prior ++ [.child c a]) = c :: routeCoordinates prior := by
  simp [routeCoordinates]

variable [Fintype A]

private def selected (e : Entries Client L C A) (key : ListKey Client L C A) :
    Entries Client L C A := by
  classical
  exact e.filter (fun item => item.2 = key)

omit [Fintype A] in
private theorem selected_mem {e : Entries Client L C A} {key : ListKey Client L C A} {item : Entry Client L C A}
    (used : item ∈ selected e key) : (item.1,key) ∈ e := by
  classical
  have h := List.mem_filter.mp used
  exact (of_decide_eq_true h.2) ▸ h.1

private theorem paths_zero (e : Entries Client L C A) (key : ListKey Client L C A)
    (trail : Coordinate Client L C → List (Coordinate Client L C)) :
    Request.namedPaths 0 (schedulerList e 0 key) trail =
      (selected e key).map (fun item => (item.1,trail item.1)) := by
  change ((selected e key).map Prod.fst).map (fun c => (c,trail c)) = _
  rw [List.map_map]
  rfl

private theorem paths_succ (e : Entries Client L C A) (d : ℕ) (key : ListKey Client L C A)
    (trail : Coordinate Client L C → List (Coordinate Client L C)) :
    Request.namedPaths (d+1) (schedulerList e (d+1) key) trail =
      (selected e key).flatMap (fun item => (item.1,trail item.1) ::
        Finset.univ.toList.flatMap (fun a : A =>
          Request.namedPaths d (schedulerList e d (.child item.1 a))
            (fun c => c :: trail item.1))) := by
  change ((selected e key).map
    (fun item => (item.1,fun a : A => schedulerList e d (.child item.1 a)))).flatMap
    (fun node : Coordinate Client L C × (A → List (Request (Coordinate Client L C) A d)) =>
      (node.1,trail node.1) :: Finset.univ.toList.flatMap
        (fun a : A => Request.namedPaths d (node.2 a) (fun c => c :: trail node.1))) = _
  rw [List.flatMap_map]

/-- An actual named ancestor path in the compiled scheduler comes from a
rooted key route, with precisely the key coordinates as its ancestors. -/
theorem scheduler_path_keys (e : Entries Client L C A) :
    ∀ d {c path},
      (c,path) ∈ Request.namedPaths d (schedulerList e d .root) (fun i => [i]) →
      ∃ key route, (c,key) ∈ e ∧ ListRoute e key route ∧ path = c :: routeCoordinates route := by
  suffices walk : ∀ d {key leading}, ListRoute e key leading → ∀ {c path},
      (c,path) ∈ Request.namedPaths d (schedulerList e d key)
        (fun i => i :: routeCoordinates leading) →
      ∃ key route, (c,key) ∈ e ∧ ListRoute e key route ∧ path = c :: routeCoordinates route by
    intro d c path hp
    exact walk d ListRoute.root hp
  intro d
  induction d with
  | zero =>
    intro key leading accessible c path present
    rw [paths_zero] at present
    obtain ⟨item, hi, eq⟩ := List.mem_map.mp present
    cases eq
    exact ⟨key,leading,selected_mem hi,accessible,rfl⟩
  | succ d ih =>
    intro key leading accessible c path present
    rw [paths_succ] at present
    obtain ⟨item, hi, visit⟩ := List.mem_flatMap.mp present
    rcases List.mem_cons.mp visit with eq | lower
    · cases eq
      exact ⟨key,leading,selected_mem hi,accessible,rfl⟩
    · obtain ⟨a, _, loc⟩ := List.mem_flatMap.mp lower
      have next := ListRoute.extend (a := a) (selected_mem hi) accessible
      apply ih next
      simpa only [append_child_coordinates] using loc

omit [Fintype A] in
private theorem same_placement_key {e : Entries Client L C A} (unique : (e.map Prod.fst).Nodup)
    {c : Coordinate Client L C} {k j : ListKey Client L C A}
    (one : (c,k) ∈ e) (two : (c,j) ∈ e) : k = j :=
  congrArg Prod.snd (List.inj_on_of_nodup_map unique one two rfl)

/-- Knowing the key route for one placed coordinate identifies all its
possible named scheduler ancestors. -/
theorem scheduler_path_of_placement {e : Entries Client L C A} (unique : (e.map Prod.fst).Nodup)
    {c : Coordinate Client L C} {key : ListKey Client L C A} {route : List (ListKey Client L C A)}
    (entry : (c,key) ∈ e) (scope : ListRoute e key route) {d : ℕ} {path : List (Coordinate Client L C)}
    (present : (c,path) ∈ Request.namedPaths d (schedulerList e d .root) (fun i => [i])) :
    path = c :: routeCoordinates route := by
  obtain ⟨other, branch, read, found, same⟩ := scheduler_path_keys e d present
  have key_eq := same_placement_key unique entry read
  subst other
  have route_eq := found.unique unique scope
  rw [route_eq] at same
  exact same

end HirschJournal.Scheduler.Layout

namespace HirschJournal.Scheduler.Layout

open SupportCount

variable {Client L C A : Type} [Fintype A]

omit [Fintype A] in
/-- The common list contributes its own parent coordinates, independently
of the color being read. -/
theorem common_route_charge (ε : ℕ → ℝ) (color : C) (trail : List (ResourceStep Client L C A))
    (coord : Coordinate Client L C) [DecidableEq (Coordinate Client L C)] :
    coord ∈ routeCoordinates (commonRoute trail) →
      ∃ step ∈ trail, coord ∈ (stepCharge ε step).charge color := by
  induction trail with
  | nil => simp [commonRoute, routeCoordinates]
  | cons step tail ih =>
    obtain ⟨child,parent,placement,opt⟩ := step
    cases opt with
    | price i =>
      intro before
      obtain ⟨edge,hm,hf⟩ := ih before
      exact ⟨edge,List.mem_cons_of_mem _ hm,hf⟩
    | common i part letter =>
      intro hi
      change coord ∈ routeCoordinates
        (commonRoute tail ++ [.child (parent,.common i part) letter]) at hi
      rw [append_child_coordinates] at hi
      rcases List.mem_cons.mp hi with eq | later
      · refine ⟨⟨child,parent,placement,.common i part letter⟩,List.mem_cons_self,?_⟩
        simp [stepCharge, Advance.charge, eq]
      · obtain ⟨edge,hm,hf⟩ := ih later
        exact ⟨edge,List.mem_cons_of_mem _ hm,hf⟩
    | color i part letter =>
      intro before
      obtain ⟨edge,hm,hf⟩ := ih before
      exact ⟨edge,List.mem_cons_of_mem _ hm,hf⟩

omit [Fintype A] in
/-- The color list contributes at most the one parent of its own color
at each color advance. -/
theorem color_route_charge (ε : ℕ → ℝ) (color : C) (trail : List (ResourceStep Client L C A))
    (coord : Coordinate Client L C) [DecidableEq (Coordinate Client L C)] :
    coord ∈ routeCoordinates (colorRoute color trail) →
      ∃ step ∈ trail, coord ∈ (stepCharge ε step).charge color := by
  induction trail with
  | nil => simp [colorRoute, routeCoordinates]
  | cons step tail ih =>
    obtain ⟨child,parent,placement,opt⟩ := step
    cases opt with
    | price i =>
      intro before
      obtain ⟨edge,hm,hf⟩ := ih before
      exact ⟨edge,List.mem_cons_of_mem _ hm,hf⟩
    | common i part letter =>
      intro before
      obtain ⟨edge,hm,hf⟩ := ih before
      exact ⟨edge,List.mem_cons_of_mem _ hm,hf⟩
    | color i part letter =>
      intro hi
      change coord ∈ routeCoordinates (colorRoute color tail ++
        [.child (parent,placement.colorSlot i part color) letter]) at hi
      rw [append_child_coordinates] at hi
      rcases List.mem_cons.mp hi with eq | later
      · refine ⟨⟨child,parent,placement,.color i part letter⟩,List.mem_cons_self,?_⟩
        simp [stepCharge, Advance.charge, eq]
      · obtain ⟨edge,hm,hf⟩ := ih later
        exact ⟨edge,List.mem_cons_of_mem _ hm,hf⟩

/-- A module's common slot may be read in every color, while the colored
slots belong to their declared color. -/
def Slot.readable (slot : Slot L C) (color : C) : Prop :=
  match slot with
  | .common _ _ => True
  | .color _ _ c | .leaf c => c = color

/-- Every scheduler request ancestor of a slot is already among the
charges of that slot's actual module route. -/
theorem scheduler_ancestors_charged {e : Entries Client L C A} (unique : (e.map Prod.fst).Nodup)
    {p : Placement Client L C A} {client : Client}
    {trail : List (ResourceStep Client L C A)}
    (scopes : HasScopes e p trail) (slot : Slot L C) (color : C) (reads : slot.readable color)
    {key : ListKey Client L C A} (keyEq : p.slotKey slot = some key) (entry : ((client,slot),key) ∈ e)
    {d : ℕ} {path : List (Coordinate Client L C)}
    (named : ((client,slot),path) ∈ Request.namedPaths d (schedulerList e d .root) (fun i => [i]))
    (ancestor : Coordinate Client L C) (belongs : ancestor ∈ path) (ε : ℕ → ℝ)
    [DecidableEq (Coordinate Client L C)] :
    ancestor = (client,slot) ∨ ∃ step ∈ trail, ancestor ∈ (stepCharge ε step).charge color := by
  have use (keys : List (ListKey Client L C A)) (route : ListRoute e key keys)
      (account : ancestor ∈ routeCoordinates keys →
        ∃ step ∈ trail, ancestor ∈ (stepCharge ε step).charge color) :
      ancestor = (client,slot) ∨ ∃ step ∈ trail, ancestor ∈ (stepCharge ε step).charge color := by
    rw [scheduler_path_of_placement unique entry route named] at belongs
    exact (List.mem_cons.mp belongs).imp_right account
  cases slot with
  | common i part =>
    apply use (commonRoute trail) ?_ (common_route_charge _ color trail ancestor)
    by_cases hh : 0 < p.height
    · simp [Placement.slotKey,hh] at keyEq
      exact keyEq ▸ scopes.common
    · simp [Placement.slotKey,hh] at keyEq
  | color i part co =>
    change co = color at reads
    subst co
    apply use (colorRoute color trail) ?_ (color_route_charge _ color trail ancestor)
    by_cases hh : 0 < p.height
    · simp [Placement.slotKey,hh] at keyEq
      exact keyEq ▸ scopes.color color
    · simp [Placement.slotKey,hh] at keyEq
  | leaf co =>
    change co = color at reads
    subst co
    apply use (colorRoute color trail) ?_ (color_route_charge _ color trail ancestor)
    by_cases hh : p.height = 0
    · simp [Placement.slotKey,hh] at keyEq
      exact keyEq ▸ scopes.color color
    · simp [Placement.slotKey,hh] at keyEq

end HirschJournal.Scheduler.Layout
