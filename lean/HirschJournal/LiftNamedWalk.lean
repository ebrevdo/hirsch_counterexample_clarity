import HirschJournal.TipQueries

/-!
# Lifting a path read on finite names (Appendix A.5)

Each move of the table path specifies a direction and an actual slot. Read
that slot at the current physical vertex to lift the path. The naming map
can identify distinct vertices. A strict jump in the table still lifts to
a strict jump since its two names differ. The same slot comparison also
recovers every flag along the path.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking.Board

variable {V W : Type} {slots : ℕ} {level : W → ℕ} (G : Board V slots) (T : AtLayer level slots)
  (name : V → W) (live : V → Prop) (alive : W → Prop)

def namedStep (f : V → W) (s : Step V) : Step W := ⟨f s.source,s.direction,f s.destination⟩

/-- The part of a term and its completed table needed to lift an observed walk. -/
structure Reading (r : ℕ) (u : V) : Prop where
  slotsAgree : G.Realizes name u r T
  layers : ∀ v, level (name v) = G.layer v
  survival : ∀ v, G.Near G r u v → (live v ↔ alive (name v))

namespace Reading

variable {G T name live alive} {r : ℕ} {u : V}

theorem shrink (R : G.Reading T name live alive r u) {s : ℕ} (small : s ≤ r) : G.Reading T name live alive s u :=
  ⟨Realizes.shrink _ _ R.slotsAgree small,R.layers,fun v path => R.survival v (Near.widen G G path small)⟩

theorem from_near (R : G.Reading T name live alive r u) {v : V} {k s : ℕ}
    (path : G.Near G k u v) (small : k+s ≤ r) : G.Reading T name live alive s v :=
  ⟨Realizes.from_near _ _ R.slotsAgree path small,R.layers,
   fun z p => R.survival z (Near.widen G G (Near.trans G G path p) small)⟩

theorem flag (R : G.Reading T name live alive (r+1) u) (d : Bool) : G.flagged live u d ↔ T.board.flagged alive (name u) d := by
  constructor
  · rintro ⟨k,v,edge,yes⟩
    have step := R.slotsAgree _ (.here _ _) (.inr (d,k))
    change T.board.candidate (name u) d k = (G.candidate u d k).map name at step
    exact ⟨k,name v,by rw [step,edge]; rfl,(R.survival v (.step (s:=.inr (d,k)) (Or.inl edge) (.here _ _))).mp yes⟩
  · rintro ⟨k,z,step,yes⟩
    have e := R.slotsAgree _ (.here _ _) (.inr (d,k))
    change T.board.candidate (name u) d k = (G.candidate u d k).map name at e
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp (e.symm.trans step)
    exact ⟨k,v,hv,(R.survival v (.step (s:=.inr (d,k)) (Or.inl hv) (.here _ _))).mpr yes⟩

theorem charge {s : Step V} (R : G.Reading T name live alive (r+1) s.source) :
    T.board.charge alive (namedStep name s) = (G.charge live s).map name := by
  unfold Board.charge namedStep
  rw [←R.flag]
  split
  · exact R.slotsAgree _ (.here _ _) (.inl s.direction)
  · rfl

theorem site (R : G.Reading T name live alive r u) (v : V) : T.board.site (name v) = G.site v :=
  congrArg (· / 3) (R.layers v)

theorem map_cost (R : G.Reading T name live alive r u) (s : ℕ) (p : List (Step V)) :
    T.board.cost s (p.map (namedStep name)) = G.cost s p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    have same : T.raw.site (name m.source) = G.site m.source := by rw [← T.same_board]; exact R.site _
    by_cases atSite : G.site m.source = s <;> simp_all [Board.cost,namedStep]

/-- Lift one valid slot of a table path. -/
theorem move (R : G.Reading T name live alive r u) {d : Bool} {z : W}
    (ok : T.board.valid ⟨name u,d,z⟩) : ∃ v, name v = z ∧ G.valid ⟨u,d,v⟩ := by
  rcases ok with key|⟨ne,k,jump⟩
  · have s := R.slotsAgree _ (.here _ _) (.inl d)
    obtain ⟨v,hv,hz⟩ := Option.map_eq_some_iff.mp (s.symm.trans key)
    exact ⟨v,hz,Or.inl hv⟩
  · have s := R.slotsAgree _ (.here _ _) (.inr (d,k))
    obtain ⟨v,hv,hz⟩ := Option.map_eq_some_iff.mp (s.symm.trans jump)
    exact ⟨v,hz,Or.inr ⟨fun eq => ne (hz ▸ congrArg name eq),k,hv⟩⟩

/-- Lift a whole walk, preserving the list of charges, its final name and
every step of the original named walk. -/
theorem lift_walk {area : Set ℕ} {start last : W} {ms : List (Step W)}
    (path : T.board.Walk area start ms last) (root : name u = start)
    (R : G.Reading T name live alive ms.length u) :
    ∃ v p, name v = last ∧ p.map (namedStep name) = ms ∧ G.Walk area u p v ∧
      G.Near G p.length u v ∧ (G.charges live p).map name = T.board.charges alive ms := by
  induction path generalizing u with
  | stop z => exact ⟨u,[],root,rfl,.stop _,.here _ _,rfl⟩
  | @next m tail last inside ok _ ih =>
    have valid : T.board.valid ⟨name u,m.direction,m.destination⟩ := root.symm ▸ ok
    obtain ⟨v,hv,step⟩ := R.move valid
    let s : Step V := ⟨u,m.direction,v⟩
    have named : namedStep name s = m := by cases m; simp_all [namedStep,s]
    obtain ⟨k,edge⟩ := G.valid_has_slot step
    have near : G.Near G 1 u v := .step (s:=k) (Or.inl edge) (.here _ _)
    obtain ⟨z,p,hz,trace,w,seen,charges⟩ := ih hv (R.from_near near (by simp; omega))
    have here : G.site u ∈ area := by rw [← R.site u,root]; exact inside
    refine ⟨z,s::p,hz,by simp [named,trace],.next here step w,.step (Or.inl edge) seen,?_⟩
    have head := R.charge (s:=s)
    rw [named] at head
    simp only [Board.charges,List.filterMap_cons] at charges ⊢
    cases e : G.charge live s <;> simp_all

end Reading
end HirschJournal.Marking.Board
