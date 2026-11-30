import HirschJournal.RoutedSupport
import HirschJournal.RequestNames

/-!
# Relating routed support to the full input request forest (§6)

The full request traversal records every possible letter-list ancestor.
The deterministic scheduler reads only some of those lists. A routed
ancestor is therefore chargeable to an actual input request occurrence.
-/

noncomputable section

namespace HirschJournal.Request

variable {I A : Type} [Fintype A]

/-- The full ancestry paths, including unchosen letter lists. -/
def namedPaths : (depth : ℕ) → List (Request I A depth) → (I → List I) → List (I × List I)
  | 0, roots, trailing => roots.map fun i => (i,trailing i)
  | depth+1, roots, trailing => roots.flatMap fun node =>
      (node.1, trailing node.1) :: Finset.univ.toList.flatMap fun letter =>
        namedPaths depth (node.2 letter) (fun child => child :: trailing node.1)

/-- The input support and all its ancestor names, with shared ancestors
counted once. Coordinates without requests still count in the support. -/
def ancestorNames [DecidableEq I] (depth : ℕ) (roots : List (Request I A depth))
    (used : Finset I) : Finset I :=
  used ∪ ((namedPaths depth roots (fun i => [i])).toFinset.filter fun a => a.1 ∈ used).biUnion
    (fun a => a.2.toFinset)

theorem named_paths_names :
    ∀ depth (roots : List (Request I A depth)) trailing,
      (namedPaths depth roots trailing).map Prod.fst = allNames depth roots := by
  intro depth
  induction depth with
  | zero =>
    intro roots trailing
    change List I at roots
    change (roots.map (fun i => (i,trailing i))).map Prod.fst = roots
    rw [List.map_map, show Prod.fst ∘ (fun i : I => (i,trailing i)) = id from rfl, List.map_id]
  | succ depth ih =>
    intro roots trailing
    simp only [namedPaths, allNames, List.map_flatMap]
    apply congrArg (List.flatMap · roots)
    funext node
    simp only [List.map_cons, List.map_flatMap, ih]

theorem named_path_length :
    ∀ depth (roots : List (Request I A depth)) (trailing : I → List I) b,
      (∀ i, (trailing i).length ≤ b) →
      ∀ item ∈ namedPaths depth roots trailing, item.2.length ≤ depth+b := by
  intro depth
  induction depth with
  | zero =>
    intro roots trailing b hb item hm
    obtain ⟨i, _, same⟩ := List.mem_map.mp hm
    cases same
    simpa only [Nat.zero_add] using hb i
  | succ depth ih =>
    intro roots trailing b hb item hm
    obtain ⟨node, _, hnode⟩ := List.mem_flatMap.mp hm
    rcases List.mem_cons.mp hnode with rfl | below
    · exact (hb node.1).trans (Nat.le_add_left _ _)
    · obtain ⟨letter, _, sub⟩ := List.mem_flatMap.mp below
      have bound (i : I) : (i :: trailing node.1).length ≤ b+1 := Nat.succ_le_succ (hb _)
      exact (ih (node.2 letter) _ (b+1) bound item sub).trans_eq (by omega)

theorem named_path_contains_self :
    ∀ depth (roots : List (Request I A depth)) (trailing : I → List I),
      (∀ i, i ∈ trailing i) → ∀ item ∈ namedPaths depth roots trailing, item.1 ∈ item.2 := by
  intro depth
  induction depth with
  | zero =>
    intro roots trailing self item hm
    obtain ⟨i, _, same⟩ := List.mem_map.mp hm
    cases same
    exact self i
  | succ depth ih =>
    intro roots trailing self item hm
    obtain ⟨node, _, hnode⟩ := List.mem_flatMap.mp hm
    rcases List.mem_cons.mp hnode with rfl | below
    · exact self node.1
    · obtain ⟨letter, _, sub⟩ := List.mem_flatMap.mp below
      exact ih (node.2 letter) _ (fun _ => List.mem_cons_self) item sub

/-- A single clock coordinate charges its unique request ancestry, with
one node per depth and the root. -/
theorem singleton_ancestor_count [DecidableEq I] (depth : ℕ) (roots : List (Request I A depth))
    (unique : (allNames depth roots).Nodup) (i : I) :
    (ancestorNames depth roots {i}).card ≤ depth+1 := by
  let paths := namedPaths depth roots (fun j => [j])
  have hu : (paths.map Prod.fst).Nodup := by
    change ((namedPaths depth roots (fun j => [j])).map Prod.fst).Nodup
    rwa [named_paths_names]
  by_cases present : ∃ path, (i,path) ∈ paths
  · obtain ⟨path, member⟩ := present
    have self : i ∈ path := named_path_contains_self depth roots _ (by simp) _ member
    have included : ancestorNames depth roots {i} ⊆ path.toFinset := by
      intro j hj
      rcases Finset.mem_union.mp hj with one | below
      · obtain rfl := Finset.mem_singleton.mp one
        exact List.mem_toFinset.mpr self
      · obtain ⟨item, itemMem, inPath⟩ := Finset.mem_biUnion.mp below
        obtain ⟨member', used⟩ := Finset.mem_filter.mp itemMem
        have same : item = (i,path) := List.inj_on_of_nodup_map hu (List.mem_toFinset.mp member')
          member (Finset.mem_singleton.mp used)
        rwa [same] at inPath
    exact (Finset.card_le_card included).trans ((List.toFinset_card_le path).trans
      (named_path_length depth roots _ 1 (by simp) _ member))
  · have included : ancestorNames depth roots {i} ⊆ {i} := by
      intro j hj
      rcases Finset.mem_union.mp hj with one | below
      · exact one
      · obtain ⟨⟨target,path⟩, itemMem, _⟩ := Finset.mem_biUnion.mp below
        obtain ⟨member, used⟩ := Finset.mem_filter.mp itemMem
        change target ∈ ({i} : Finset I) at used
        have same := Finset.mem_singleton.mp used
        subst target
        exact (present ⟨path,List.mem_toFinset.mp member⟩).elim
    exact (Finset.card_le_card included).trans (by simp)

end HirschJournal.Request

namespace HirschJournal.Scheduler.Layout

open SupportCount

variable {Client L C A : Type} [Fintype L] [Fintype A] [DecidableEq L]

/-- The full input forest contains every ancestor step taken by the routed
layout. No uniqueness premise is needed for this inclusion. -/
theorem traced_path_in_input (first : L) (depth : ℕ) (roots : List (ResourceRequest Client L A depth))
    (place : Placement Client L C A) :
    ∀ m trace, (m,trace) ∈ tracedModules first depth roots place (fun _ => []) →
      ∃ path, (m.1,path) ∈ Request.namedPaths depth roots (fun c => [c]) ∧
        ∀ edge ∈ trace, edge.child ∈ path := by
  suffices walk : ∀ depth roots place (trailing : Client → List Client)
      (before : Client → List (ResourceStep Client L C A)),
      (∀ client edge, edge ∈ before client → edge.child ∈ trailing client) →
      ∀ m trace, (m,trace) ∈ tracedModules first depth roots place before →
        ∃ path, (m.1,path) ∈ Request.namedPaths depth roots trailing ∧
          ∀ edge ∈ trace, edge.child ∈ path by
    exact walk depth roots place _ _ (by simp)
  intro depth
  induction depth with
  | zero =>
    intro roots place trailing before compatible m trace present
    obtain ⟨c,hc,same⟩ := List.mem_map.mp present
    cases same
    exact ⟨trailing c, List.mem_map.mpr ⟨c,hc,rfl⟩, compatible c⟩
  | succ depth ih =>
    intro roots place trailing before compatible m trace present
    obtain ⟨node,nodeMem,has⟩ := List.mem_flatMap.mp present
    rcases List.mem_cons.mp has with same | child
    · cases same
      exact ⟨trailing node.1, List.mem_flatMap.mpr ⟨node,nodeMem,List.mem_cons_self⟩,
        compatible node.1⟩
    · obtain ⟨option,optionMem,next⟩ := List.mem_flatMap.mp child
      cases selected : place.route first node.1 option with
      | none => simp [selected] at next
      | some placement =>
        rw [selected] at next
        have align (c : Client) (step : ResourceStep Client L C A)
            (inRoute : step ∈ ⟨c,node.1,place,option⟩ :: before node.1) :
            step.child ∈ c :: trailing node.1 := by
          rcases List.mem_cons.mp inRoute with rfl | old
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (compatible _ _ old)
        obtain ⟨path, pathMem, all⟩ := ih (node.2 option) placement _ _ align m trace next
        refine ⟨path, List.mem_flatMap.mpr ⟨node, nodeMem, List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨option,optionMem,pathMem⟩)⟩, all⟩

variable [Fintype Client] [Fintype C]

/-- The five-per-node estimate now uses the ancestors of the original
resource row. It includes the enclosing full request forest rather than
an independent bound for each representative. -/
theorem resource_footprint_from_input (first : L) (h H : ℕ)
    (roots : List (ResourceRequest Client L A (h+2*H)))
    (row : Finset Client) (weight : Client → ℝ)
    (place : Client → Placement Client L C A) (route : Client → List (ResourceStep Client L C A))
    (classes : Client → DirectClass L) (color : C) (ε : ℕ → ℝ)
    (hunique : ((modules first (h+2*H) roots (Placement.initial (Color := C) h H)).map Prod.fst).Nodup)
    (valid : ∀ c ∈ row, ((c,place c),route c) ∈
      tracedModules first (h+2*H) roots (Placement.initial h H) (fun _ => [])) :
    let _ : DecidableEq Client := Classical.decEq _
    let _ : DecidableEq (ResourceStep Client L C A) := Classical.decEq _
    let _ : DecidableEq (Coordinate Client L C) := Classical.decEq _
    ∃ footprint : Finset (Coordinate Client L C),
      footprint = (row.biUnion (fun c => (route c).toFinset)).biUnion
        (fun e => (stepCharge ε e).charge color) ∪
        row.biUnion (fun c => (chargedOrigin c (classes c)).charge color) ∧
      support (∑ c ∈ row, weight c • propagatedNormal ε (priceTrail (route c))
        (directNormal c color (classes c))) ⊆ footprint ∧
      (∀ c ∈ row, support (propagatedNormal ε (priceTrail (route c))
        (directNormal c color (classes c))) ⊆ footprint) ∧
      footprint.card ≤ 5*(Request.ancestorNames (h+2*H) roots row).card := by
  dsimp only
  let : DecidableEq Client := Classical.decEq _
  let : DecidableEq (ResourceStep Client L C A) := Classical.decEq _
  let steps := row.biUnion (fun c => (route c).toFinset)
  have subset : row ∪ steps.image ResourceStep.child ⊆ Request.ancestorNames (h+2*H) roots row := by
    intro i hi
    apply Finset.mem_union.mpr
    rcases Finset.mem_union.mp hi with inside | ancestor
    · exact Or.inl inside
    · obtain ⟨edge,he,rfl⟩ := Finset.mem_image.mp ancestor
      obtain ⟨c,hc,hroute⟩ := Finset.mem_biUnion.mp he
      obtain ⟨path,found,all⟩ := traced_path_in_input first (h+2*H) roots
        (Placement.initial h H) (c,place c) (route c) (valid c hc)
      exact Or.inr (Finset.mem_biUnion.mpr ⟨(c,path),
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr found,hc⟩,
        List.mem_toFinset.mpr (all edge (List.mem_toFinset.mp hroute))⟩)
  obtain ⟨footprint,hFootprint,inside,individual,edges,count⟩ := routed_joint_support first h H roots row weight place route
    classes color ε hunique valid
  exact ⟨footprint,hFootprint,inside,individual,count.trans (Nat.mul_le_mul_left _ (Finset.card_le_card subset))⟩

end HirschJournal.Scheduler.Layout

namespace HirschJournal.BlockingRow

/-- The strictly positive coefficients of an installed blocking row. -/
def positiveNames {I : Type} [Fintype I] (row : BlockingRow I) : Finset I :=
  Finset.univ.filter (fun i => 0 < row.coefficients i)

theorem positive_name_count {I : Type} [Fintype I] (row : BlockingRow I) :
    Fintype.card {i // 0 < row.coefficients i} = row.positiveNames.card := by
  classical
  let rename : {i // 0 < row.coefficients i} ≃ ↥row.positiveNames :=
    Equiv.subtypeEquivProp (funext fun i => propext (by simp [positiveNames]))
  rw [Fintype.card_congr rename, Fintype.card_coe]

theorem resituate_positiveNames {I : Type} [Fintype I] (row : BlockingRow I) (shift : I → ℝ) :
    (row.resituate shift).positiveNames = row.positiveNames := by
  ext i
  simp [positiveNames, resituate, mul_pos_iff_of_pos_left (inv_pos.mpr row.totalWeight_pos)]

theorem zeroFloor_positiveNames {I : Type} [Fintype I] (i : I) :
    (zeroFloor i).positiveNames = {i} := by
  classical
  ext j
  simp only [positiveNames, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases eq : i = j
  · subst j
    simp [zeroFloor]
  · simp [zeroFloor, eq, Ne.symm eq]

end HirschJournal.BlockingRow

namespace HirschJournal.System

/-- Count each actual positive coordinate and each request ancestor once. -/
def rowAncestry {Γ : Type} [Fintype Γ] {H : ℕ} (s : System Γ H) (row : s.Row) : Finset s.Coord := by
  classical
  exact Request.ancestorNames H s.roots (s.rows row).positiveNames

/-- This inherited ancestry bound in particular bounds the number of
representative choices in a projected resource row. -/
theorem positive_count_le_ancestry {Γ : Type} [Fintype Γ] {H : ℕ}
    (s : System Γ H) (r : s.Row) :
    Fintype.card {i // 0 < (s.rows r).coefficients i} ≤ (s.rowAncestry r).card := by
  classical
  rw [BlockingRow.positive_name_count]
  exact Finset.card_le_card Finset.subset_union_left

/-- Existing rows retain their ancestors under normalization. The added
floor of a coordinate has at most one path and one charge per depth. -/
theorem normalized_ancestry_count {Γ : Type} [Fintype Γ] {H b : ℕ}
    (s : System Γ H) (unique : s.UniqueRequests)
    (old : ∀ r, (s.rowAncestry r).card ≤ b) (capacity : H+1 ≤ b)
    (r : s.normalized.Row) : (s.normalized.rowAncestry r).card ≤ b := by
  classical
  cases r with
  | inl r =>
    change (Request.ancestorNames H s.roots ((s.rows r).resituate s.shift).positiveNames).card ≤ b
    rw [BlockingRow.resituate_positiveNames]
    exact old r
  | inr i =>
    change (Request.ancestorNames H s.roots (BlockingRow.zeroFloor i).positiveNames).card ≤ b
    rw [BlockingRow.zeroFloor_positiveNames]
    exact (Request.singleton_ancestor_count H s.roots unique i).trans capacity

/-- Each actual initial floor row has only its named coordinate and the
ancestry of that coordinate in one of the three word trees. -/
theorem initial_ancestry_count (Γ : Type) [Fintype Γ] (H : ℕ) (marks : Finset ℝ)
    (r : (System.initial Γ H marks).Row) : ((System.initial Γ H marks).rowAncestry r).card ≤ H+1 := by
  classical
  let system := System.initial Γ H marks
  have one : (system.rows r).positiveNames = {r.1} := by
    change (Fin 3 × InitialFloor.Word Γ H) × Option (↑marks) at r
    change (InitialFloor.row marks r).positiveNames = {r.1}
    ext i
    simp only [BlockingRow.positiveNames, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases he : i = r.1 <;> simp [InitialFloor.row, he]
  change (Request.ancestorNames H system.roots (system.rows r).positiveNames).card ≤ H+1
  rw [one]
  exact Request.singleton_ancestor_count H system.roots (System.initial_unique_requests Γ H marks) r.1

end HirschJournal.System
