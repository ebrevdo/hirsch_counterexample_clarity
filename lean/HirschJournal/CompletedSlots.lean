import HirschJournal.BoardCompletion
import HirschJournal.PhysicalEscape

/-!
# The slots read by an inspected test (Appendix A.5)

At a good depth the completed board agrees with every slot read at an
interior occurrence of the inspection. Observing one further level records
the directional key shared by the endpoints of a jump. Absent and self
slots are covered as well as strict moves.
-/

noncomputable section
open Classical
open HirschJournal.FiniteNames

namespace HirschJournal.Marking.Board

variable {V : Type} [Fintype V] {slots : ℕ} (G : Board V slots)
  (root : V) (radius cap depth : ℕ)

private theorem missing_exposed (good : G.Stable root radius cap depth)
    {p : G.Inspected root radius} (room : p.val.length < radius) {a : TestSlot slots}
    (empty : G.testSlot p.vertex a = none) :
    G.exposedSlot root radius cap depth (G.projectName root radius cap depth p) a = none := by
  unfold exposedSlot
  split
  · rename_i h
    obtain ⟨v,hv⟩ := h
    obtain ⟨q,hq,_⟩ := (namedEdge_iff (G.boardLabel cap) depth good room a v.val).1 hv
    obtain ⟨move,_⟩ := (strictSlot_some G.testSlot).1 hq.2
    rw [empty] at move
    cases move
  · rfl

/-- Middle-layer vertices of a physical board always have both shore keys,
including the two temporary keys at a genuine micro leaf. -/
def HasShoreKeys : Prop := ∀ u, G.interior u → ∀ d, ∃ g, G.basic u d = some g

theorem completed_missing (good : G.Stable root radius cap depth)
    (count : (inspected G.testSlot root radius).card ≤ cap) (keys : G.HasShoreKeys)
    (p : G.Inspected root radius) (room : p.val.length < radius) (a : TestSlot slots)
    (empty : G.testSlot p.vertex a = none) :
    (G.complete root radius cap depth good count).testSlot (.inl (G.projectName root radius cap depth p)) a = none := by
  have gap := G.missing_exposed root radius cap depth good room empty
  cases a with
  | inl d =>
    have noInterior : ¬G.interior p.vertex := by
      intro h; obtain ⟨g,hg⟩ := keys p.vertex h d
      change G.basic p.vertex d = none at empty
      rw [hg] at empty; cases empty
    change G.layer p.vertex % 3 ≠ 1 at noInterior
    simp [testSlot,complete,completedBasic,gap,projectedLayer,noInterior]
  | inr s =>
    obtain ⟨d,k⟩ := s
    have noSelf : ¬G.selfCandidate root radius cap depth (G.projectName root radius cap depth p) d k := by
      rintro ⟨q,eq,self⟩
      have same := (same_self_slot (G.boardLabel cap) G.testSlot depth (.inr (d,k))
        (congrArg Subtype.val eq)).1 self
      rw [empty] at same; cases same
    simp [testSlot,complete,completedCandidate,noSelf,gap]

/-- Exact successor at all nonempty strict slots within the two-level
margin needed for jumps. The returned occurrence is the actual slot word. -/
theorem completed_strict (good : G.Stable root radius cap depth)
    (count : (inspected G.testSlot root radius).card ≤ cap) (keys : G.HasShoreKeys)
    (p : G.Inspected root radius) (room : p.val.length+1 < radius)
    (a : TestSlot slots) {v : V} (raw : strictSlot G.testSlot p.vertex a = some v) :
    ∃ q : G.Inspected root radius, q.val = p.val ++ [a] ∧ q.vertex = v ∧
      strictSlot (G.complete root radius cap depth good count).testSlot
        (.inl (G.projectName root radius cap depth p)) a = some (.inl (G.projectName root radius cap depth q)) := by
  obtain ⟨q,word,vertex⟩ := p.expose (by omega) raw
  have actual := (strictSlot_some G.testSlot).1 raw
  have move : Exposed p a q := ⟨word,vertex ▸ raw⟩
  have next : (G.complete root radius cap depth good count).testSlot
      (.inl (G.projectName root radius cap depth p)) a = some (.inl (G.projectName root radius cap depth q)) := by
    cases a with
    | inl d =>
      obtain ⟨u,hu,seen⟩ := G.completed_basic_at root radius cap depth good p (by omega) actual.1
      simp only [testSlot,complete]
      rw [seen,G.projectName_eq_of_vertex_eq root radius cap depth (hu.trans vertex.symm)]
    | inr s =>
      obtain ⟨d,k⟩ := s
      have entry : G.candidate p.vertex d k = some v := actual.1
      obtain ⟨g,key⟩ := keys _ (G.candidate_shape entry).1 d
      exact G.completed_jump_at root radius cap depth good p q (by omega)
        (by rw [word]; simp; omega) move key
  refine ⟨q,word,vertex,(strictSlot_some _).2 ⟨next,?_⟩⟩
  have e : G.exposedEdge root radius cap depth (G.projectName root radius cap depth p) a
      (G.projectName root radius cap depth q) := ⟨p,q,move,rfl,rfl⟩
  exact fun eq => G.exposed_distinct root radius cap depth count e (Sum.inl.inj eq)

end HirschJournal.Marking.Board
