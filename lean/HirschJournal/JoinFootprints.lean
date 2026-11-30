import HirschJournal.RequestFootprints

/-!
# Ancestry under disjoint installation (§6)

Joining the physical input adds a disjoint request forest. A row installed
in one coordinate block keeps exactly the ancestor names of that block.
-/

noncomputable section

namespace HirschJournal.Request

variable {I J A : Type} [Fintype A]

theorem namedPaths_append {depth : ℕ} (left right : List (Request I A depth)) (trail : I → List I) :
    namedPaths depth (left ++ right) trail = namedPaths depth left trail ++ namedPaths depth right trail := by
  cases depth with
  | zero => exact List.map_append
  | succ d => exact List.flatMap_append

/-- Renaming a request preserves its named ancestry paths. -/
theorem namedPaths_rename (e : I → J) :
    ∀ depth (roots : List (Request I A depth)) (trail : I → List I) (new : J → List J),
      (∀ i, new (e i) = (trail i).map e) →
      namedPaths depth (roots.map (Request.rename e)) new =
        (namedPaths depth roots trail).map (fun x => (e x.1, x.2.map e)) := by
  intro depth
  induction depth with
  | zero =>
    intro roots trail new aligns
    change List I at roots
    change (roots.map e |>.map (fun j => (j,new j))) =
      (roots.map (fun i => (i,trail i))).map (fun x => (e x.1,x.2.map e))
    simp only [List.map_map]
    exact congrArg (List.map · roots) (funext fun i => by simp [Function.comp_apply, aligns])
  | succ d ih =>
    intro roots trail new aligns
    simp only [namedPaths, List.flatMap_map, List.map_flatMap]
    apply congrArg (List.flatMap · roots)
    funext node
    change (e node.1, new (e node.1)) ::
        Finset.univ.toList.flatMap (fun letter => namedPaths d ((node.2 letter).map (Request.rename e))
          (fun child => child :: new (e node.1))) =
      ((node.1,trail node.1) :: Finset.univ.toList.flatMap (fun letter =>
        namedPaths d (node.2 letter) (fun child => child :: trail node.1))).map
          (fun x => (e x.1,x.2.map e))
    simp only [List.map_cons, List.map_flatMap, aligns]
    congr 1
    apply congrArg (List.flatMap · Finset.univ.toList)
    funext letter
    simpa only [Function.comp_apply] using ih (node.2 letter)
      (fun child => child :: trail node.1) (fun child => child :: (trail node.1).map e) (fun _ => rfl)

theorem mem_ancestorNames [DecidableEq I] {depth : ℕ} {roots : List (Request I A depth)}
    {used : Finset I} {i : I} :
    i ∈ ancestorNames depth roots used ↔ i ∈ used ∨
      ∃ c path, (c,path) ∈ namedPaths depth roots (fun j => [j]) ∧ c ∈ used ∧ i ∈ path := by
  unfold ancestorNames
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro (here | ⟨⟨c,path⟩, declared, there⟩)
    · exact Or.inl here
    · exact Or.inr ⟨c,path,declared.1,declared.2,there⟩
  · rintro (here | ⟨c,path,declared,found,there⟩)
    · exact Or.inl here
    · exact Or.inr ⟨(c,path), ⟨declared,found⟩,there⟩

/-- The same row read in a renamed forest has precisely its renamed
coordinate and request ancestry. -/
theorem ancestorNames_embed [DecidableEq I] [DecidableEq J] (e : I ↪ J)
    {depth : ℕ} (roots : List (Request I A depth)) (used : Finset I) :
    ancestorNames depth (roots.map (Request.rename e)) (used.image e) =
      (ancestorNames depth roots used).image e := by
  ext j
  rw [mem_ancestorNames, namedPaths_rename e depth roots (fun i => [i]) (fun j => [j]) (fun _ => rfl)]
  constructor
  · rintro (direct | ⟨c,path,declared,active,belongs⟩)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp direct
      exact Finset.mem_image.mpr ⟨i, mem_ancestorNames.mpr (Or.inl hi), rfl⟩
    · obtain ⟨⟨a, trail⟩, htrail, he⟩ := List.mem_map.mp declared
      change (e a, trail.map e) = (c,path) at he
      cases he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp belongs
      obtain ⟨activeOrig, hactive, eq⟩ := Finset.mem_image.mp active
      have same : activeOrig = a := e.injective eq
      subst activeOrig
      exact Finset.mem_image.mpr ⟨i, mem_ancestorNames.mpr (Or.inr ⟨a, trail, htrail, hactive, hi⟩), rfl⟩
  · intro earlier
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp earlier
    rcases mem_ancestorNames.mp hi with h | ⟨c,path,declared,active,belongs⟩
    · exact Or.inl (Finset.mem_image_of_mem _ h)
    · exact Or.inr ⟨e c,path.map e,List.mem_map.mpr ⟨(c,path),declared,rfl⟩,
        Finset.mem_image_of_mem _ active,List.mem_map_of_mem belongs⟩

theorem ancestorNames_append [DecidableEq I] {depth : ℕ}
    (left right : List (Request I A depth)) (used : Finset I) :
    ancestorNames depth (left ++ right) used = ancestorNames depth left used ∪ ancestorNames depth right used := by
  ext i
  simp only [Finset.mem_union, mem_ancestorNames, namedPaths_append, List.mem_append]
  aesop

/-- If a block contains no active coordinate, its requests contribute only
the already counted positive support. -/
theorem ancestorNames_no_new [DecidableEq I] {depth : ℕ}
    (roots : List (Request I A depth)) (used : Finset I)
    (none : ∀ item ∈ namedPaths depth roots (fun i => [i]), item.1 ∉ used) :
    ancestorNames depth roots used = used := by
  ext i
  rw [mem_ancestorNames]
  exact or_iff_left (by rintro ⟨c,path,found,active,_⟩; exact none _ found active)

end HirschJournal.Request

namespace HirschJournal.BlockingRow

/-- The support of a row copied into disjoint coordinates is its
coefficient support under that same coordinate embedding. -/
theorem positiveNames_embed {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (r : BlockingRow I) (e : I ↪ J) :
    (r.embed e).positiveNames = r.positiveNames.image e := by
  classical
  ext j
  by_cases h : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := h
    have coeff : (r.embed e).coefficients (e i) = r.coefficients i := Coordinate.extend_at _ _ _
    constructor
    · intro hi
      have hp : 0 < (r.embed e).coefficients (e i) := (Finset.mem_filter.mp hi).2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, coeff ▸ hp⟩, rfl⟩
    · intro hi
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
      have hs : j = i := e.injective he
      subst j
      have hpos : 0 < r.coefficients i := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, coeff.symm ▸ hpos⟩
  · have hz : (r.embed e).coefficients j = 0 := Coordinate.extend_outside _ _ h
    simp only [positiveNames, Finset.mem_filter, Finset.mem_univ, true_and, hz, lt_self_iff_false,
      Finset.mem_image, false_iff]
    rintro ⟨i, _, eq⟩
    exact h ⟨i,eq⟩

end HirschJournal.BlockingRow

namespace HirschJournal.Request

variable {I J B A : Type} [Fintype A] [DecidableEq I] [DecidableEq B]

theorem ancestorNames_disjoint_embedding {depth : ℕ}
    (e : I ↪ B) (f : J ↪ B) (disjoint : ∀ i j, e i ≠ f j)
    (left : List (Request I A depth)) (right : List (Request J A depth)) (used : Finset I) :
    ancestorNames depth (left.map (Request.rename e) ++ right.map (Request.rename f)) (used.image e) =
      (ancestorNames depth left used).image e := by
  have missing : ∀ item ∈ namedPaths depth (right.map (Request.rename f)) (fun i => [i]),
      item.1 ∉ used.image e := by
    rw [namedPaths_rename f depth right (fun j => [j]) (fun j => [j]) (fun _ => rfl)]
    intro item inPath positive
    obtain ⟨⟨r, path⟩, _, same⟩ := List.mem_map.mp inPath
    have atRight : f r = item.1 := congrArg Prod.fst same
    obtain ⟨l, _, atLeft⟩ := Finset.mem_image.mp positive
    exact disjoint l r (atLeft.trans atRight.symm)
  rw [ancestorNames_append, ancestorNames_no_new _ _ missing]
  have contained : used.image e ⊆ ancestorNames depth (left.map (Request.rename e)) (used.image e) := by
    intro i hi
    exact mem_ancestorNames.mpr (Or.inl hi)
  rw [Finset.union_eq_left.mpr contained, ancestorNames_embed]

end HirschJournal.Request

namespace HirschJournal.System

/-- An embedded row in either component of a physical join keeps its
entire named ancestry, with the same cardinal. -/
theorem join_ancestry_count {Γ : Type} [Fintype Γ] {H : ℕ}
    (driver physical : System Γ H) (r : (driver.join physical).Row) :
    ((driver.join physical).rowAncestry r).card =
      match r with
      | .inl r => (driver.rowAncestry r).card
      | .inr r => (physical.rowAncestry r).card := by
  classical
  let : DecidableEq (driver.Coord ⊕ physical.Coord) := Classical.decEq _
  let left : driver.Coord ↪ driver.Coord ⊕ physical.Coord := ⟨Sum.inl, Sum.inl_injective⟩
  let right : physical.Coord ↪ driver.Coord ⊕ physical.Coord := ⟨Sum.inr, Sum.inr_injective⟩
  cases r with
  | inl r =>
    change (Request.ancestorNames H (driver.roots.map (Request.rename left) ++
      physical.roots.map (Request.rename right)) (((driver.rows r).embed left).positiveNames)).card =
      (Request.ancestorNames H driver.roots (driver.rows r).positiveNames).card
    rw [BlockingRow.positiveNames_embed, Request.ancestorNames_disjoint_embedding left right
      (fun i j e => by cases e), Finset.card_image_of_injective _ left.injective]
  | inr r =>
    change (Request.ancestorNames H (driver.roots.map (Request.rename left) ++
      physical.roots.map (Request.rename right)) (((physical.rows r).embed right).positiveNames)).card =
      (Request.ancestorNames H physical.roots (physical.rows r).positiveNames).card
    rw [BlockingRow.positiveNames_embed, Request.ancestorNames_append, Finset.union_comm,
      ← Request.ancestorNames_append, Request.ancestorNames_disjoint_embedding right left
        (fun i j e => by cases e), Finset.card_image_of_injective _ right.injective]

end HirschJournal.System
