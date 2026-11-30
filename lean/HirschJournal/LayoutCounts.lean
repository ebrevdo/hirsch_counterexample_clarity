import HirschJournal.RequestLayout
import HirschJournal.NativeSupport
import Mathlib.Data.List.Flatten

/-!
# Counting the mounted request occurrences (§§4.5, 6)

The compiler reads a list for each legal letter. The list of mounted clients
is a sublist of the full resource occurrence list. Keeping occurrences
distinct preserves the bound when equal coordinates appear twice.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

variable {Client Label Color Alpha : Type}
variable [DecidableEq Label] [Fintype Label] [Fintype Alpha]

/-- The complete resource forest in the same letter order used by the
compiler. Each occurrence appears once, even if two have the same name. -/
def allClients : (depth : ℕ) → List (ResourceRequest Client Label Alpha depth) → List Client
  | 0, roots => roots
  | depth + 1, roots => roots.flatMap fun node =>
      node.1 :: Finset.univ.toList.flatMap fun letter => allClients depth (node.2 letter)

/-- Reading the permitted options removes whole subtrees of occurrences from
the complete list. -/
theorem mounted_clients_sublist (first : Label) :
    ∀ depth roots (p : Placement Client Label Color Alpha),
      ((modules first depth roots p).map Prod.fst).Sublist (allClients depth roots) := by
  intro depth
  induction depth with
  | zero =>
    intro roots p
    change List Client at roots
    change (roots.map (fun i : Client => (i, p)) |>.map Prod.fst).Sublist roots
    rw [List.map_map, show Prod.fst ∘ (fun i : Client => (i, p)) = id from rfl, List.map_id]
  | succ depth ih =>
    intro roots p
    simp only [modules, allClients, List.map_flatMap]
    apply List.Sublist.flatMap_right
    intro node _
    simp only [List.map_cons]
    apply List.Sublist.cons_cons
    simp only [List.map_flatMap]
    apply List.Sublist.flatMap_right
    intro letter _
    split
    · simp
    · exact ih _ _

/-- Module occurrences are actual positions in the produced finite list. -/
abbrev ModuleIndex (ms : List (ModulePlacement Client Label Color Alpha)) :=
  Fin ms.length

/-- Number of placed modules, retaining all repeated list entries. -/
theorem mounted_module_count (first : Label) (depth : ℕ)
    (roots : List (ResourceRequest Client Label Alpha depth))
    (p : Placement Client Label Color Alpha) :
    Fintype.card (ModuleIndex (modules first depth roots p)) ≤ (allClients depth roots).length := by
  simpa using (mounted_clients_sublist first depth roots p).length_le

/-- Distinct client names in the complete tree imply at most one actual module
placement for a given client in the routed layout. -/
theorem mounted_client_nodup (first : Label) (depth : ℕ)
    (roots : List (ResourceRequest Client Label Alpha depth))
    (p : Placement Client Label Color Alpha) (distinct : (allClients depth roots).Nodup) :
    ((modules first depth roots p).map Prod.fst).Nodup :=
  distinct.sublist (mounted_clients_sublist first depth roots p)

/-- When resource coordinates are unique in the full request forest, its
actual module count is at most the number of resource coordinates. -/
theorem mounted_module_count_by_coordinates [Fintype Client] (first : Label) (depth : ℕ)
    (roots : List (ResourceRequest Client Label Alpha depth))
    (p : Placement Client Label Color Alpha) (distinct : (allClients depth roots).Nodup) :
    Fintype.card (ModuleIndex (modules first depth roots p)) ≤ Fintype.card Client := by
  classical
  apply (mounted_module_count first depth roots p).trans
  rw [← List.toFinset_card_of_nodup distinct]
  exact Finset.card_le_univ _

variable [Nonempty Label]

/-- A propagated class retains the module occurrence where it originated and
its local class label. A root or a module attachment uses a subtype of these
originating identifiers. -/
abbrev ProducedClass (ms : List (ModulePlacement Client Label Color Alpha)) :=
  SupportCount.Classes Label (fun i : ModuleIndex ms => ms[i].2.height)

omit [DecidableEq Label] [Fintype Alpha] in
theorem produced_class_count (ms : List (ModulePlacement Client Label Color Alpha)) :
    Fintype.card (ProducedClass ms) ≤ 2 * Fintype.card Label * ms.length := by
  simpa using (SupportCount.total_class_count (Label := Label) (fun i : ModuleIndex ms => ms[i].2.height))

omit [DecidableEq Label] [Fintype Alpha] in
theorem produced_output_count [Fintype Color] (ms : List (ModulePlacement Client Label Color Alpha)) :
    Fintype.card (ProducedClass ms × Color) ≤ 2 * Fintype.card Label * ms.length * Fintype.card Color := by
  simpa using (SupportCount.output_count (Label := Label) (Color := Color)
    (fun i : ModuleIndex ms => ms[i].2.height))

omit [DecidableEq Label] [Fintype Alpha] in
theorem produced_pair_count [Fintype Color] (ms : List (ModulePlacement Client Label Color Alpha)) :
    Fintype.card (ProducedClass ms × SupportCount.DistinctColors Color) ≤
      2 * Fintype.card Label * ms.length * (Fintype.card Color)^2 := by
  simpa using (SupportCount.pair_row_count (Label := Label) (Color := Color)
    (fun i : ModuleIndex ms => ms[i].2.height))

end HirschJournal.Scheduler.Layout
