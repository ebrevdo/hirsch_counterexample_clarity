import HirschJournal.Normalize
import HirschJournal.LayoutCounts

/-!
# Unique coordinate names in the initial forest and physical join (§§2, 6)

The full occurrence list reads all letter choices. Its nodup invariant
concerns occurrences, including choices never explored by the scheduler.
-/

noncomputable section

namespace HirschJournal.Request

variable {I J Γ : Type} [Fintype Γ]

/-- The names of all request occurrences, traversing all letter options. -/
def allNames : (depth : ℕ) → List (Request I Γ depth) → List I
  | 0, roots => roots
  | depth + 1, roots => roots.flatMap fun node =>
      node.1 :: Finset.univ.toList.flatMap fun letter => allNames depth (node.2 letter)

theorem allNames_singleton_succ {d : ℕ} (node : Request I Γ (d + 1)) :
    allNames (d + 1) [node] = node.1 :: Finset.univ.toList.flatMap (fun a => allNames d (node.2 a)) := by
  rw [allNames, List.flatMap_singleton]

theorem allNames_append {depth : ℕ} (left right : List (Request I Γ depth)) :
    allNames depth (left ++ right) = allNames depth left ++ allNames depth right := by
  cases depth with
  | zero => rfl
  | succ depth => exact List.flatMap_append

theorem allNames_rename (e : I → J) :
    ∀ depth (roots : List (Request I Γ depth)),
      allNames depth (roots.map (Request.rename e)) = (allNames depth roots).map e := by
  intro depth
  induction depth with
  | zero =>
    intro roots
    change List I at roots
    rfl
  | succ depth ih =>
    intro roots
    simp only [allNames, List.flatMap_map, List.map_flatMap]
    apply congrArg (List.flatMap · roots)
    funext node
    change e node.1 :: Finset.univ.toList.flatMap
      (fun letter : Γ => allNames depth ((node.2 letter).map (Request.rename e))) =
      e node.1 :: (Finset.univ.toList.flatMap (fun letter : Γ => allNames depth (node.2 letter))).map e
    simp only [List.map_flatMap, ih]

/-- The ordinary, unrouted occurrence list used by the scheduler is this
same traversal specialized to its resource alphabet. -/
theorem allNames_eq_layout {L A : Type} [Fintype L] [Fintype A] :
    ∀ depth (roots : List (Scheduler.Layout.ResourceRequest I L A depth)),
      allNames depth roots = Scheduler.Layout.allClients depth roots := by
  intro depth
  induction depth with
  | zero => intro roots; rfl
  | succ depth ih =>
    intro roots
    simp only [allNames, Scheduler.Layout.allClients, ih]

end HirschJournal.Request

namespace HirschJournal.InitialFloor

variable {Γ I : Type} [Fintype Γ]

private def words : (h : ℕ) → List (Word Γ h)
  | 0 => [PUnit.unit]
  | h + 1 => none :: Finset.univ.toList.flatMap fun letter : Γ =>
      (words h).map (fun child => some (letter, child))

private theorem words_nodup (h : ℕ) : (words (Γ := Γ) h).Nodup := by
  induction h with
  | zero =>
    change ([PUnit.unit] : List PUnit).Nodup
    exact List.nodup_singleton _
  | succ h ih =>
    change (none :: Finset.univ.toList.flatMap fun letter : Γ =>
      (words h).map (fun child => some (letter, child))).Nodup
    rw [List.nodup_cons]
    refine ⟨?_, List.nodup_flatMap.mpr ⟨?_, ?_⟩⟩
    · simp
    · intro letter _
      exact ih.map fun _ _ eq => (Prod.mk.inj (Option.some.inj eq)).2
    · apply (Finset.nodup_toList _).imp
      intro x y hne
      apply List.disjoint_left.mpr
      intro w hx hy
      obtain ⟨wx, _, he⟩ := List.mem_map.mp hx
      obtain ⟨wy, _, he'⟩ := List.mem_map.mp hy
      exact hne (Prod.mk.inj (Option.some.inj (he.trans he'.symm))).1

private theorem allNames_tree : ∀ h (name : Word Γ h → I),
    Request.allNames h ([tree name] : List (Request I Γ h)) = (words h).map name := by
  intro h
  induction h with
  | zero => intro name; rfl
  | succ h ih =>
    intro name
    rw [Request.allNames_singleton_succ]
    change Option (Γ × Word Γ h) → I at name
    change (name none :: Finset.univ.toList.flatMap (fun letter : Γ =>
      Request.allNames h [tree (fun w => name (some (letter, w)))])) =
      (none :: Finset.univ.toList.flatMap (fun letter : Γ =>
        (words h).map (fun child => some (letter, child)))).map name
    rw [List.map_cons, List.map_flatMap]
    congr 1
    apply congrArg (List.flatMap · Finset.univ.toList)
    funext letter
    rw [List.map_map]
    exact ih fun w => name (some (letter, w))

/-- Appendix B. Every bounded word occurs once in each tree, and different
trees have disjoint names for any number of initial roots. -/
theorem rootsWithCount_unique (count : ℕ) (Γ : Type) [Fintype Γ] (h : ℕ) :
    (Request.allNames h (rootsWithCount count Γ h)).Nodup := by
  have unfold_roots : Request.allNames h (rootsWithCount count Γ h) =
      (List.finRange count).flatMap (fun r => (words h).map (fun w => (r, w))) := by
    induction h with
    | zero =>
      change (List.ofFn (fun j : Fin count => (j, (PUnit.unit : PUnit)))) = _
      rw [List.ofFn_eq_map]
      exact List.map_eq_flatMap
    | succ height ih =>
      rw [rootsWithCount, Request.allNames, List.ofFn_eq_map, List.flatMap_map]
      apply congrArg (List.flatMap · (List.finRange count))
      funext root
      rw [← Request.allNames_singleton_succ]
      exact allNames_tree (Γ := Γ) (height + 1) (fun w => (root, w))
  rw [unfold_roots]
  exact List.nodup_flatMap.mpr ⟨fun r _ => (words_nodup h).map (fun _ _ h => (Prod.mk.inj h).2),
    (List.nodup_finRange count).imp (fun hne => List.disjoint_left.mpr (fun x hx hy => by
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hx
      obtain ⟨b, _, hb⟩ := List.mem_map.mp hy
      exact hne (Prod.mk.inj (ha.trans hb.symm)).1))⟩

/-- The specialization to the three initial roots in §2. -/
theorem roots_unique (Γ : Type) [Fintype Γ] (h : ℕ) :
    (Request.allNames h (roots Γ h)).Nodup := rootsWithCount_unique 3 Γ h

end HirschJournal.InitialFloor

namespace HirschJournal.System

variable {Γ : Type} [Fintype Γ] {h : ℕ}

/-- Each coordinate is the name of at most one request occurrence. -/
def UniqueRequests (s : System Γ h) : Prop := (Request.allNames h s.roots).Nodup

theorem initial_unique_requests (Γ : Type) [Fintype Γ] (h : ℕ) (marks : Finset ℝ) :
    (initial Γ h marks).UniqueRequests :=
  InitialFloor.roots_unique Γ h

/-- The physical join renames the two forests into disjoint coordinate
summands, so their uniqueness invariants compose. -/
theorem join_unique_requests {driver physical : System Γ h}
    (hl : driver.UniqueRequests) (hr : physical.UniqueRequests) : (driver.join physical).UniqueRequests := by
  change (Request.allNames h
    ((driver.roots.map (Request.rename (Sum.inl : driver.Coord → driver.Coord ⊕ physical.Coord))) ++
      physical.roots.map (Request.rename (Sum.inr : physical.Coord → driver.Coord ⊕ physical.Coord)))).Nodup
  rw [Request.allNames_append, Request.allNames_rename, Request.allNames_rename]
  exact (hl.map Sum.inl_injective).append (hr.map Sum.inr_injective)
    (List.disjoint_left.mpr (fun _ hx hy => by
      obtain ⟨left, _, he⟩ := List.mem_map.mp hx
      obtain ⟨right, _, he'⟩ := List.mem_map.mp hy
      have impossible := he.trans he'.symm
      cases impossible))

/-- Row normalization retains the same actual request forest. -/
theorem normalized_unique_requests (s : System Γ h) :
    s.normalized.UniqueRequests ↔ s.UniqueRequests := Iff.rfl

end HirschJournal.System
