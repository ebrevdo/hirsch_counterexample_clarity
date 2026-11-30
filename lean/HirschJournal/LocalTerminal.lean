import HirschJournal.LocalCuts
import HirschJournal.LexicographicCut
import HirschJournal.TwoSpineLaw

/-!
# Terminal and tie-breaking words are local (Appendix A.4)

The free east spine uses at most three moves per site. Its last east key
and the words obtained by redirecting a charged test prefix therefore agree
in two completions that agree on these finite neighborhoods.
-/

noncomputable section
open Classical
open HirschJournal.FiniteNames
open scoped BigOperators

namespace HirschJournal.Marking.Board

variable {V : Type} {slots : ℕ} (G H : Board V slots) {sites : ℕ}
  (gb : ∀ v, G.site v < sites) (hb : ∀ v, H.site v < sites)

include gb in
theorem east_length {area : Set ℕ} {u v : V} {ms} (sp : G.Spine area true u ms v) : ms.length ≤ sites*3 := by
  rw [← NativeStates.TermLegs.Representation.count_moves G (Finset.range sites) (fun v => Finset.mem_range.mpr (gb v))]
  calc
    _ ≤ ∑ _s ∈ Finset.range sites,3 := Finset.sum_le_sum (fun s _ => sp.east_cost s)
    _ = _ := by simp

include gb in
theorem east_near {area : Set ℕ} {u v : V} (e : G.EastReach area u v) : G.Near H (sites*3) u v := by
  obtain ⟨ms,sp⟩ := e.spine
  exact Near.widen G H (Walk.near G H sp.walk) (G.east_length gb sp)

include gb hb in
theorem east_reach_local {live other : V → Prop} {area : Set ℕ} {u v : V}
    (same : G.SameThrough H live other (sites*3) u) : G.EastReach area u v ↔ H.EastReach area u v := by
  constructor
  · intro e
    obtain ⟨ms,sp⟩ := e.spine
    exact (Spine.same_trace G H sp (same.restrict (G.east_length gb sp))).reaches
  · intro e
    obtain ⟨ms,sp⟩ := e.spine
    exact (Spine.same_trace H G sp (same.symm.restrict (H.east_length hb sp))).reaches

include gb hb in
theorem terminal_local {live other : V → Prop} {area : Set ℕ} {u : V}
    (same : G.SameThrough H live other (sites*3) u) : G.terminal area u = H.terminal area u := by
  have reach (v) := G.east_reach_local H gb hb (area := area) (v := v) same
  have eq (v) (e : G.EastReach area u v) := (same v (G.east_near H gb e)).layer
  have iff (v) : G.LastEast area u v ↔ H.LastEast area u v := by
    constructor
    · rintro ⟨r,inside,shore,last⟩
      have layer := eq v r
      refine ⟨(reach v).1 r,by simpa [site,← layer] using inside,by simpa [Board.shore,← layer] using shore,?_⟩
      intro y ry hy sy
      have rr := (reach y).2 ry
      have ly := eq y rr
      simpa only [←ly,←layer] using last y rr (by simpa [site,ly] using hy) (by simpa [Board.shore,ly] using sy)
    · rintro ⟨r,inside,shore,last⟩
      have layer := eq v ((reach v).2 r)
      refine ⟨(reach v).2 r,by simpa [site,layer] using inside,by simpa [Board.shore,layer] using shore,?_⟩
      intro y ry hy sy
      have ly := eq y ry
      simpa only [ly,layer] using last y ((reach y).1 ry) (by simpa [site,←ly] using hy) (by simpa [Board.shore,←ly] using sy)
  cases e : G.terminal area u with
  | none =>
    cases e' : H.terminal area u with
    | none => rfl
    | some z => have h := terminal_some.mpr ((iff z).2 (terminal_some.mp e')); rw [e] at h; cases h
  | some z => exact (terminal_some.mpr ((iff z).1 (terminal_some.mp e))).symm

include gb hb in
theorem east_hit_local {live other : V → Prop} {area : Set ℕ} {u : V} {B : Finset V}
    (same : G.SameThrough H live other (sites*3) u) : G.eastHit area live u B ↔ H.eastHit area other u B := by
  have go (G H : Board V slots) (live other : V → Prop) (bound : ∀ v, G.site v < sites)
      (eq : G.SameThrough H live other (sites*3) u) (hit : G.eastHit area live u B) : H.eastHit area other u B := by
    obtain ⟨ms,last,sp,g,hg,inB⟩ := hit
    have localEq := eq.restrict (G.east_length bound sp)
    have ch := (Walk.same_trace G H sp.walk localEq).2.1
    exact ⟨ms,last,Spine.same_trace G H sp localEq,g,ch ▸ hg,inB⟩
  exact ⟨go G H live other gb same,go H G other live hb same.symm⟩

theorem Spells.transfer {live other : V → Prop} {area : Set ℕ} {u v : V} {pre raw}
    (spells : G.Spells pre raw) (walk : G.Walk area u pre v)
    (same : G.SameThrough H live other pre.length u) : H.Spells pre raw := by
  induction spells generalizing u with
  | nil => exact .nil
  | @cons m a ms ws slot direction _ ih =>
    cases walk with
    | next _ _ tail =>
      have h := (strictSlot_some _).1 slot
      have right := (strictSlot_some H.testSlot).2 ⟨(same.atRoot.slot a).symm.trans h.1,h.2⟩
      exact .cons right direction (ih tail (same.tail h.1))

include gb hb in
theorem redirects_local {live other : V → Prop} {area : Set ℕ} {u v : V} {b : ℕ} {w}
    (same : G.SameThrough H live other (sites*(b+3)) u) :
    G.Redirects area live b u v w ↔ H.Redirects area other b u v w := by
  have go (G H : Board V slots) (live other : V → Prop) (bound : ∀ v, G.site v < sites)
      (eq : G.SameThrough H live other (sites*(b+3)) u) (r : G.Redirects area live b u v w) :
      H.Redirects area other b u v w := by
    obtain ⟨pre,m,rest,raw,test,spells,charge,word⟩ := r
    have length := G.test_length (dir := false) test bound
    have eqAll := eq.restrict length
    obtain ⟨_,walk,_⟩ := test.walk
    obtain ⟨p,before,after⟩ := walk.split
    cases after with
    | next _ _ _ =>
      have preEq := eq.restrict (show pre.length ≤ sites*(b+3) by simp at length; omega)
      have atMove : G.SameThrough H live other 1 m.source := fun z near =>
        eq z (Near.widen G H (Near.trans G H (Walk.near G H before) near) (by simp at length; omega))
      exact ⟨pre,m,rest,raw,(G.transport_test H (dir := false) test eqAll).1,
        Spells.transfer G H spells before preEq,atMove.step_charge.symm.trans charge,word⟩
  exact ⟨go G H live other gb same,go H G other live hb same.symm⟩

variable [Fintype V]

include gb hb in
theorem keyWord_local {live other : V → Prop} {area : Set ℕ} {u v : V} {b : ℕ}
    (same : G.SameThrough H live other (sites*(b+3)) u) :
    G.keyWord area live b u v = H.keyWord area other b u v := by
  have eq : G.wordCodes area live b u v = H.wordCodes area other b u v := by
    ext c
    simp only [mem_wordCodes,G.redirects_local H gb hb same]
  simp only [keyWord,eq]

end HirschJournal.Marking.Board
