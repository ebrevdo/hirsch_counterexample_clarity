import HirschJournal.LiftNamedWalk

/-!
# The final escape test on contiguous physical slots (Appendix A.5)

Lift the opposite-direction spine first. Its endpoint determines which
physical vertex starts the paid part of the test. The two lifted pieces
have the same per-site costs and the same named charges as the table path.
Consequently an escaping final key of the common table gives a genuine
escaping key at the physical root.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking.Board.Reading

open HirschJournal.Marking.Board

variable {V W : Type} {slots : ℕ} {level : W → ℕ} {G : Board V slots} {T : AtLayer level slots}
  {name : V → W} {live : V → Prop} {alive : W → Prop} {u : V}

/-- The lift of a spine follows its prescribed basic slots. -/
theorem lift_spine {area : Set ℕ} {start last : W} {d : Bool} {ms : List (Step W)}
    (path : T.board.Spine area d start ms last) (root : name u = start)
    (R : G.Reading T name live alive ms.length u) :
    ∃ v p, name v = last ∧ p.map (namedStep name) = ms ∧ G.Spine area d u p v ∧
      G.Near G p.length u v ∧ (G.charges live p).map name = T.board.charges alive ms := by
  induction path generalizing u with
  | stop z => exact ⟨u,[],root,rfl,.stop _,.here _ _,rfl⟩
  | @next m tail last inside dir basic _ ih =>
    have slot := R.slotsAgree _ (.here _ _) (.inl d)
    have e : (G.basic u d).map name = some m.destination := slot.symm.trans (root.symm ▸ basic)
    obtain ⟨v,hv,namedV⟩ := Option.map_eq_some_iff.mp e
    let s : Step V := ⟨u,m.direction,v⟩
    have named : namedStep name s = m := by cases m; simp_all [namedStep,s]
    have near : G.Near G 1 u v := .step (s:=.inl d) (Or.inl hv) (.here _ _)
    obtain ⟨z,p,hz,trace,w,seen,charges⟩ := ih namedV (R.from_near near (by simp; omega))
    have here : G.site u ∈ area := by rw [←R.site u,root]; exact inside
    refine ⟨z,s::p,hz,by simp [named,trace],.next (m:=s) here dir hv w,.step (s:=.inl d) (Or.inl hv) seen,?_⟩
    have head := R.charge (s:=s)
    rw [named] at head
    simp only [Board.charges,List.filterMap_cons] at charges ⊢
    cases e : G.charge live s <;> simp_all

theorem lift_test {area : Set ℕ} {d : Bool} {E : ℕ} {ms : List (Step W)}
    (test : T.board.DirectionalTest area d E (name u) ms)
    (R : G.Reading T name live alive ms.length u) :
    ∃ p, p.map (namedStep name) = ms ∧ G.DirectionalTest area d E u p ∧
      (G.charges live p).map name = T.board.charges alive ms := by
  obtain ⟨mid,last,pre,paid,rfl,sp,walk,finish,budget⟩ := test
  obtain ⟨m,l,left,tl,spine,near,charges⟩ := lift_spine sp rfl (R.shrink (by simp))
  have lsize : l.length = pre.length := by simpa using congrArg List.length tl
  have room := R.from_near near (s:=paid.length) (by simp [lsize])
  obtain ⟨z,r,right,tr,path,reached,paidCharges⟩ := lift_walk walk left room
  have rsize : r.length = paid.length := by simpa using congrArg List.length tr
  have all := R.from_near (Near.trans G G near reached) (s:=0) (by simp [lsize,rsize])
  have endpoint : G.Ends area d z := by
    rw [←right] at finish
    have site := R.site z
    have levelEq := R.layers z
    have leaf : T.board.leaf (name z) ↔ G.leaf z := by
      have slot := all.slotsAgree _ (.here _ _) (.inl true)
      change T.board.basic (name z) true = (G.basic z true).map name at slot
      change T.board.basic (name z) true = none ↔ G.basic z true = none
      rw [slot]; exact Option.map_eq_none_iff
    unfold Board.Ends Board.shore at finish ⊢
    change (_ ∧ _) ∨ (_ ∧ level (name z) % 3 = _) at finish
    simpa only [site,leaf,levelEq] using finish
  refine ⟨l++r,by simp [tl,tr],⟨m,z,l,r,rfl,spine,path,endpoint,fun s => ?_⟩,?_⟩
  · rw [←R.map_cost s r,tr]; exact budget s
  · simp [charges,paidCharges]

/-- Transfer final openings back to the physical board by lifting the
particular path that escaped the old keys. -/
theorem lift_final {area : Set ℕ} {d : Bool} {E sites : ℕ} (bounded : ∀ z, T.board.site z < sites)
    (R : G.Reading T name live alive (sites*(E+3)) u) {old : Finset V} {found : Finset W}
    (previous : ∀ v, G.Near G (sites*(E+3)) u v → (v ∈ old ↔ name v ∈ found))
    [Fintype V] [Fintype W]
    (opened : name u ∈ T.board.finalOpen area alive found d E) :
    u ∈ G.finalOpen area live old d E := by
  have parts := Finset.mem_filter.mp opened
  refine Finset.mem_filter.mpr ⟨(previous u (.here _ _)).mpr parts.1,fun covered => parts.2 ?_⟩
  intro ms test
  have size := T.board.test_length test bounded
  obtain ⟨p,steps,physical,charges⟩ := lift_test test (R.shrink size)
  obtain ⟨k,charged,hit⟩ := covered p physical
  obtain ⟨v,z,pre,paid,e,sp,w,_,_⟩ := physical
  have path : G.Walk area u p z := e ▸ sp.walk.append w
  have psize : p.length = ms.length := by simpa using congrArg List.length steps
  have seen := Near.widen G G (Walk.charge_near G G path charged) (psize ▸ size)
  have foundK := (previous k seen).mp (Finset.mem_filter.mp hit).1
  exact ⟨name k,charges ▸ List.mem_map.mpr ⟨k,charged,rfl⟩,
    Finset.mem_filter.mpr ⟨foundK,by rw [R.site k,R.site u]; exact (Finset.mem_filter.mp hit).2⟩⟩

end HirschJournal.Marking.Board.Reading
