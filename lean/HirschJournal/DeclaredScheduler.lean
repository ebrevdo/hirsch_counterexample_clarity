import HirschJournal.RequestService
import HirschJournal.Join
import HirschJournal.Systems

/-!
# The actual scheduler coordinate type

Only coordinates declared by the request traversal are installed. The
subtype below removes unused ambient slots, and the resulting request
forest has exactly the same service behavior.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout

variable {Client Label Color Alpha : Type}

abbrev Declared (entries : List (Entry Client Label Color Alpha)) :=
  {coord : Coordinate Client Label Color // ∃ key, (coord,key) ∈ entries}

def declaredIn (e : List (Entry Client Label Color Alpha)) :
    Declared e ↪ Coordinate Client Label Color :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- The exact scheduler request lists on the installed coordinates. -/
def declaredList (e : List (Entry Client Label Color Alpha)) :
    (depth : ℕ) → ListKey Client Label Color Alpha → List (Request (Declared e) Alpha depth)
  | 0, key => by
    classical
    exact (e.filter (fun item => item.2 = key)).attach.map fun item =>
      ⟨item.val.1, item.val.2, (List.mem_filter.mp item.property).1⟩
  | d + 1, key => by
    classical
    exact (e.filter (fun item => item.2 = key)).attach.map fun item =>
      (⟨item.val.1, item.val.2, (List.mem_filter.mp item.property).1⟩,
         fun a => declaredList e d (.child item.val.1 a))

theorem rename_declaredList (e : List (Entry Client Label Color Alpha)) :
    ∀ depth key, (declaredList e depth key).map (Request.rename (declaredIn e)) =
      schedulerList e depth key := by
  classical
  intro depth
  induction depth with
  | zero =>
    intro key
    let selected := e.filter fun item => item.2 = key
    let liftItem (i : {item // item ∈ selected}) : Declared e :=
      ⟨i.val.1, i.val.2, (List.mem_filter.mp i.property).1⟩
    change (selected.attach.map liftItem).map (fun i : Declared e => i.val) =
      selected.map Prod.fst
    rw [List.map_map]
    change (selected.attach.map fun item => item.val.1) = selected.map Prod.fst
    have he := congrArg (List.map (Prod.fst : Entry Client Label Color Alpha → _))
      (List.attach_map_subtype_val selected)
    rw [List.map_map] at he
    exact he
  | succ depth ih =>
    intro key
    let selected := e.filter fun item => item.2 = key
    let liftItem (i : {item // item ∈ selected}) : Declared e :=
      ⟨i.val.1, i.val.2, (List.mem_filter.mp i.property).1⟩
    let renameItem (node : Declared e × (Alpha → List (Request (Declared e) Alpha depth))) :=
      (node.1.val, fun a => (node.2 a).map (Request.rename (declaredIn e)))
    change (selected.attach.map fun item => (liftItem item,
      fun a => declaredList e depth (.child item.val.1 a))).map renameItem =
      (selected.map fun item => (item.1, fun a => schedulerList e depth (.child item.1 a)))
    rw [List.map_map]
    change (selected.attach.map fun item =>
      (item.val.1, fun a => (declaredList e depth (.child item.val.1 a)).map
        (Request.rename (declaredIn e)))) =
      (selected.map fun item => (item.1, fun a => schedulerList e depth (.child item.1 a)))
    simp_rw [ih]
    have he := congrArg (List.map fun (item : Entry Client Label Color Alpha) =>
      (item.1, fun a => schedulerList e depth (.child item.1 a)))
      (List.attach_map_subtype_val selected)
    rw [List.map_map] at he
    exact he

/-- Service of the declared roots is exactly ambient service on the
image of the retained declared coordinates. -/
theorem declaredList_viable_iff (e : List (Entry Client Label Color Alpha))
    (depth : ℕ) (key : ListKey Client Label Color Alpha) (U : Set (Declared e)) :
    Viable (declaredList e depth key) U ↔
      Viable (schedulerList e depth key) ((declaredIn e) '' U) := by
  rw [← rename_declaredList]
  constructor
  · rintro h _ hm
    obtain ⟨node, hn, rfl⟩ := List.mem_map.mp hm
    apply (Request.serves_rename _ _ node).mpr
    simpa only [Set.preimage_image_eq _ (declaredIn e).injective] using h node hn
  · intro h node hn
    have he := (Request.serves_rename (declaredIn e) ((declaredIn e) '' U) node).mp
      (h _ (List.mem_map_of_mem hn))
    simpa only [Set.preimage_image_eq _ (declaredIn e).injective] using he

variable [Fintype Client] [Fintype Label] [Fintype Color]

noncomputable instance (e : List (Entry Client Label Color Alpha)) : Fintype (Declared e) := by
  unfold Declared
  exact Fintype.ofFinite _

/-- The system seen by the driver has exactly the coordinates from the
layout, and the actual request signature. -/
def schedulerSystem (e : List (Entry Client Label Color Alpha)) (H : ℕ)
    {R : Type} [Fintype R] (rows : R → BlockingRow (Declared e))
    (floor : ∀ i, ∃ r, ∃ w : ℝ, 0 < w ∧ (rows r).normal = w • LinearMap.proj i) :
    System Alpha H where
  Coord := Declared e
  Row := R
  rows := rows
  roots := declaredList e H .root
  floors := floor

end HirschJournal.Scheduler.Layout
