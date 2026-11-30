import HirschJournal.ObservedSlots

/-!
# The completed board realizes the observations at a good depth (Appendix A.5)

A word of actual slots reaches a recorded occurrence; self slots leave it
where it was. Two extra levels in the inspection suffice to compare both
directional keys of every candidate jump. Thus the finite completion is
a common interpretation for every query inside the observed radius.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking.Board

open HirschJournal.FiniteNames

variable {V : Type} [Fintype V] {slots sites : ℕ} (G : Board V slots) (root : V) (radius cap : ℕ)
  (layers : ∀ u, G.layer u < 3*sites) (d : Fin (4*cap))

/-- The actual key-name table address at one structural depth. -/
def tag (u : V) : Table sites slots cap :=
  .inl ⟨d,describe (G.boundedLabel sites cap layers) G.testSlot (d.val+1) u⟩

theorem tag_project (p : G.Inspected root radius) :
    G.tableEmbedding root radius cap layers d (.inl (G.projectName root radius cap (d.val+1) p)) =
      G.tag cap layers d p.vertex := by
  change Sum.inl (⟨d,G.tableName root radius cap layers (d.val+1) _⟩ : KeyName sites (TestSlot slots) cap) = _
  rw [G.tableName_project]; rfl

omit [Fintype V] in
theorem occurrence_near {k : ℕ} {u v : V} (path : G.Near G k u v) (p : G.Inspected root radius)
    (start : p.vertex = u) (room : p.val.length+k ≤ radius) :
    ∃ q : G.Inspected root radius, q.vertex = v ∧ q.val.length ≤ p.val.length+k := by
  induction path generalizing p with
  | here => exact ⟨p,start,by omega⟩
  | @step r u w z a edge _ ih =>
    have move : G.testSlot p.vertex a = some w := by rw [start]; exact edge.elim id id
    by_cases self : w = p.vertex
    · obtain ⟨q,eq,small⟩ := ih p self.symm (by omega)
      exact ⟨q,eq,by omega⟩
    · obtain ⟨p',extend,raw⟩ := p.expose (by omega) ((strictSlot_some _).2 ⟨move,self⟩)
      have length : p'.val.length = p.val.length+1 := by simp [extend]
      obtain ⟨q,eq,small⟩ := ih p' raw (by omega)
      exact ⟨q,eq,by omega⟩

variable (good : G.Stable root radius cap (d.val+1)) (count : (inspected G.testSlot root radius).card ≤ cap)
  (keys : G.HasShoreKeys)

abbrev interpretation : AtLayer (@tableLayer sites slots cap) slots where
  raw := G.tableBoard root radius cap layers d good count
  prescribed _ := rfl

include keys in
theorem projected_slot (p : G.Inspected root radius) (room : p.val.length+1 < radius) (a : TestSlot slots) :
    (G.interpretation root radius cap layers d good count).board.testSlot (G.tag cap layers d p.vertex) a =
      (G.testSlot p.vertex a).map (G.tag cap layers d) := by
  let C := G.complete root radius cap (d.val+1) good count
  let z : G.CompletedVertex root radius cap (d.val+1) := Sum.inl (G.projectName root radius cap (d.val+1) p)
  let emb := G.tableEmbedding root radius cap layers d
  have installed :
      (G.interpretation root radius cap layers d good count).board.testSlot (emb z) a =
        (C.testSlot z a).map emb := by
    cases a with
    | inl dir => exact C.padded_basic emb tableLayer (G.tableEmbedding_layer root radius cap layers d) _ _
    | inr entry => exact C.padded_slot emb tableLayer (G.tableEmbedding_layer root radius cap layers d) _ entry.1 entry.2
  rw [←G.tag_project root radius cap layers d p,installed]
  cases e : G.testSlot p.vertex a with
  | none =>
    have absent := G.completed_missing root radius cap (d.val+1) good count keys p (by omega) a e
    change C.testSlot z a = none at absent
    rw [absent]; rfl
  | some v =>
    by_cases self : v = p.vertex
    · subst v
      cases a with
      | inl dir => exact False.elim ((G.basic_rank (show G.basic p.vertex dir = _ from e)).false)
      | inr entry =>
        obtain ⟨dir,k⟩ := entry
        have same := G.completed_self_at root radius cap (d.val+1) p (d := dir) (k := k) e
        change C.testSlot z (.inr (dir,k)) = some z at same
        rw [same]; exact congrArg some (G.tag_project root radius cap layers d p)
    · obtain ⟨q,_,vertex,strict⟩ := G.completed_strict root radius cap (d.val+1) good count keys p room a
        ((strictSlot_some G.testSlot).2 ⟨e,self⟩)
      have raw := ((strictSlot_some _).1 strict).1
      change C.testSlot z a = _ at raw
      rw [raw,Option.map_some,Option.map_some,←vertex]
      exact congrArg some (G.tag_project root radius cap layers d q)

include keys in
theorem realizes_good {room : ℕ} (enough : room+2 ≤ radius) :
    G.Realizes (G.tag cap layers d) root room (G.interpretation root radius cap layers d good count) := by
  intro v near slot
  let p : G.Inspected root radius := rootOccurrence
  have start : p.vertex = root := by simp [p]
  obtain ⟨q,eq,small⟩ := G.occurrence_near root radius near p start (by change 0+room ≤ radius; omega)
  have small' : q.val.length ≤ room := by simpa [p,rootOccurrence] using small
  rw [←eq]
  exact G.projected_slot root radius cap layers d good count keys q (by omega) slot

end HirschJournal.Marking.Board
