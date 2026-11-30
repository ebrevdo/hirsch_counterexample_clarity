import HirschJournal.HierarchyNames
import HirschJournal.ModuleHierarchy

/-!
# The owner of a native coordinate

Following actual price attachments by a given number of levels is
single-valued for a request forest with unique client occurrences.
Each native coordinate has an owner in the subtree where it is read.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha : Type}

inductive AncestorAt (ms : List (ModulePlacement Client L C Alpha))
    (origin : ModulePlacement Client L C Alpha) :
    ℕ → ModulePlacement Client L C Alpha → Prop
  | self : AncestorAt ms origin 0 origin
  | up {n current parent i} (prior : AncestorAt ms origin n current)
      (parentMember : parent ∈ ms) (attached : current.2.parent = some (parent.1, i))
      (height : current.2.height + 1 = parent.2.height) :
      AncestorAt ms origin (n + 1) parent

namespace AncestorAt

variable {ms : List (ModulePlacement Client L C Alpha)}
variable {origin target : ModulePlacement Client L C Alpha} {n : ℕ}

theorem height (h : AncestorAt ms origin n target) :
    target.2.height = origin.2.height + n := by
  induction h with
  | self => omega
  | up _ _ _ hh ih => omega

/-- The ancestor at a specified distance is unique. -/
theorem unique
    (uniqueClient : ∀ m ∈ ms, ∀ p ∈ ms, m.1 = p.1 → m = p)
    {left right : ModulePlacement Client L C Alpha}
    (hl : AncestorAt ms origin n left) (hr : AncestorAt ms origin n right) :
    left = right := by
  induction n generalizing left right with
  | zero =>
    cases hl
    cases hr
    rfl
  | succ n ih =>
    cases hl with
    | up lh lm la _ =>
      cases hr with
      | up rh rm ra _ =>
        have h := ih lh rh
        cases h
        exact uniqueClient _ lm _ rm (Prod.mk.inj (Option.some.inj (la.symm.trans ra))).1

/-- The ancestor at a specified height is unique as well. -/
theorem unique_of_height
    (uniqueClient : ∀ m ∈ ms, ∀ p ∈ ms, m.1 = p.1 → m = p)
    {left right : ModulePlacement Client L C Alpha} {n k : ℕ}
    (hl : AncestorAt ms origin n left) (hr : AncestorAt ms origin k right)
    (hh : left.2.height = right.2.height) : left = right := by
  have hn := hl.height
  have hk := hr.height
  have h : n = k := by omega
  subst k
  exact unique uniqueClient hl hr

end AncestorAt

variable {T S : Type} [DecidableEq Client]
variable [Fintype L] [Fintype C] [Fintype T] [Fintype S]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C Alpha → LevelSlice L C T S)

local notation "Name" => coordinateNames fallback ms time slope probes load

/-- The name's client is the owner module of the native coordinate. -/
theorem coordinate_names_owner :
    ∀ height (m : ModulePlacement Client L C Alpha), m ∈ ms → m.2.height = height →
      ∀ j : (nativeSlice fallback ms time slope probes load height m).Coord,
        ∃ owner ∈ ms, ((Name) height m j).1 = owner.1 ∧ ∃ n, AncestorAt ms owner n m := by
  intro height
  induction height with
  | zero =>
    intro m hm _ c
    exact ⟨m, hm, rfl, 0, .self⟩
  | succ height ih =>
    intro m hm hh j
    rcases j with i | i
    · exact ⟨m, hm, rfl, 0, .self⟩
    rcases i with i | i
    · exact ⟨m, hm, rfl, 0, .self⟩
    rcases i with ⟨i,c⟩ | i
    · exact ⟨m, hm, rfl, 0, .self⟩
    rcases i with ⟨i,c⟩ | ⟨j,k⟩
    · exact ⟨m, hm, rfl, 0, .self⟩
    let child := (children ms m.1 height).get j
    obtain ⟨hChild, childHeight, label, attachment⟩ :=
      mem_children_iff.mp (List.get_mem (children ms m.1 height) j)
    obtain ⟨owner, howner, hname, n, hou⟩ := ih child hChild childHeight k
    change child.2.height = height at childHeight
    have hstep : child.2.height + 1 = m.2.height := by omega
    exact ⟨owner, howner, hname, n + 1, .up hou hm attachment hstep⟩

/-- The coordinates of every actual subtree embed in the physical
coordinate names of a forest with distinct client occurrences. -/
theorem coordinateNames_injective (distinct : ms.Nodup)
    (uniqueClient : ∀ m ∈ ms, ∀ n ∈ ms, m.1 = n.1 → m = n) :
    ∀ height (m : ModulePlacement Client L C Alpha), m ∈ ms → m.2.height = height →
      Function.Injective ((Name) height m) := by
  intro height
  induction height with
  | zero =>
    intro m hm hh i j he
    exact Slot.leaf.inj (congrArg Prod.snd he)
  | succ height ih =>
    intro m hm hh
    let childrenAt := children ms m.1 height
    have childFacts (j : Fin childrenAt.length) :=
      mem_children_iff.mp (List.get_mem childrenAt j)
    have childOwner (j : Fin childrenAt.length)
        (k : (nativeSlice fallback ms time slope probes load height (childrenAt.get j)).Coord) :=
      coordinate_names_owner fallback ms time slope probes load height (childrenAt.get j)
        (childFacts j).1 (childFacts j).2.1 k
    have notParent (j : Fin childrenAt.length)
        (k : (nativeSlice fallback ms time slope probes load height (childrenAt.get j)).Coord) :
        ((Name) height (childrenAt.get j) k).1 ≠ m.1 := by
      obtain ⟨owner, hOn, hOeq, n, hAnc⟩ := childOwner j k
      intro he
      have he' := uniqueClient _ hOn _ hm (hOeq.symm.trans he)
      subst owner
      have hn := hAnc.height
      have hc := (childFacts j).2.1
      omega
    have sameChild (j k : Fin childrenAt.length)
        (x : (nativeSlice fallback ms time slope probes load height (childrenAt.get j)).Coord)
        (y : (nativeSlice fallback ms time slope probes load height (childrenAt.get k)).Coord)
        (he : (Name) height (childrenAt.get j) x = (Name) height (childrenAt.get k) y) : j = k := by
      obtain ⟨a, ha, han, n, hax⟩ := childOwner j x
      obtain ⟨b, hb, hbn, m, hby⟩ := childOwner k y
      have hab := uniqueClient a ha b hb (han.symm.trans ((congrArg Prod.fst he).trans hbn))
      subst b
      have he := AncestorAt.unique_of_height uniqueClient hax hby
        ((childFacts j).2.1.trans (childFacts k).2.1.symm)
      exact (distinct.filter _).injective_get he
    rintro (j | j | ⟨j,c⟩ | ⟨j,c⟩ | ⟨j,x⟩)
      (k | k | ⟨k,d⟩ | ⟨k,d⟩ | ⟨k,y⟩) h
    all_goals try solve
      | exact False.elim (notParent k y (congrArg Prod.fst h).symm)
      | exact False.elim (notParent j x (congrArg Prod.fst h))
      | (have hs := congrArg Prod.snd h
         cases hs
         all_goals rfl)
    have hid := sameChild j k x y h
    subst k
    have hz := ih _ (childFacts j).1 (childFacts j).2.1 h
    subst y
    rfl

omit [DecidableEq Client] [Fintype L] [Fintype C] [Fintype T] [Fintype S] in
theorem unique_client_of_nodup (ms : List (ModulePlacement Client L C Alpha))
    (distinct : (ms.map Prod.fst).Nodup) :
    ∀ m ∈ ms, ∀ n ∈ ms, m.1 = n.1 → m = n := by
  induction ms with
  | nil => simp
  | cons head tail ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    intro m hm n hn he
    rcases List.mem_cons.mp hm with rfl | hmTail
    · rcases List.mem_cons.mp hn with rfl | hnTail
      · rfl
      · have h : n.1 ∈ tail.map Prod.fst := List.mem_map.mpr ⟨n, hnTail, rfl⟩
        rw [← he] at h
        exact False.elim (distinct.1 h)
    · rcases List.mem_cons.mp hn with rfl | hnTail
      · have h : m.1 ∈ tail.map Prod.fst := List.mem_map.mpr ⟨m, hmTail, rfl⟩
        rw [he] at h
        exact False.elim (distinct.1 h)
      · exact ih distinct.2 _ hmTail _ hnTail he

/-- A declared coordinate chart for any installed module's subtree. -/
def declaredEmbedding (distinct : (ms.map Prod.fst).Nodup)
    {height : ℕ} {m : ModulePlacement Client L C Alpha} (hm : m ∈ ms) (hh : m.2.height = height) :
    (nativeSlice fallback ms time slope probes load height m).Coord ↪ Declared (entries ms) where
  toFun := declaredNames fallback ms time slope probes load hm hh
  inj' := fun _ _ he => coordinateNames_injective fallback ms time slope probes load
    (distinct.of_map _) (unique_client_of_nodup ms distinct) height m hm hh (congrArg Subtype.val he)

/-- Distinct placed subtrees of the same height have disjoint coordinate
charts. The unique height ancestor is their respective root module. -/
theorem coordinateNames_disjoint_at_height
    {height : ℕ} {left right : ModulePlacement Client L C Alpha}
    (distinct : (ms.map Prod.fst).Nodup)
    (hl : left ∈ ms) (hr : right ∈ ms) (hHl : left.2.height = height)
    (hHr : right.2.height = height) (hne : left ≠ right) :
    Disjoint (Set.range ((Name) height left)) (Set.range ((Name) height right)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  have hunique := unique_client_of_nodup ms distinct
  obtain ⟨a,ha,hn,n,hla⟩ := coordinate_names_owner fallback ms time slope probes load height left hl hHl x
  obtain ⟨b,hb,hm,k,hrb⟩ := coordinate_names_owner fallback ms time slope probes load height right hr hHr y
  have h := hunique a ha b hb (hn.symm.trans ((congrArg Prod.fst he).symm.trans hm))
  subst b
  exact hne (AncestorAt.unique_of_height hunique hla hrb (hHl.trans hHr.symm))

end HirschJournal.Scheduler.Layout
