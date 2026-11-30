import HirschJournal.LocalTerminal
import HirschJournal.MergerRound

/-!
# The admissible heavy cut is determined locally (Appendix A.4)

Both the admissibility test and the ordering signature can be checked on
bounded paths starting at the key or its east terminal. The lexicographically
first cut is consequently identical in two completions reading the same
data on these paths.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} {slots : ℕ} (G H : Board V slots) {sites : ℕ}
  (gb : ∀ v, G.site v < sites) (hb : ∀ v, H.site v < sites)

theorem SameThrough.from_near {live other : V → Prop} {u v : V} {r s R : ℕ}
    (same : G.SameThrough H live other R u) (seen : G.Near H r u v) (room : r+s ≤ R) :
    G.SameThrough H live other s v := fun z near => same z (Near.widen G H (Near.trans G H seen near) room)

section Families

variable [Fintype V]

include gb hb in
theorem family_local {live other : V → Prop} {area : Set ℕ} {base escape K : ℕ} {u : V}
    {A : G.Pin → Type} [∀ i, Fintype (A i)] {B : H.Pin → Type} [∀ i, Fintype (B i)]
    (pass : Pins.Draw A → Finset V) (matchPass : Pins.Draw B → Finset V)
    (same : G.SameThrough H live other (sites*(cutBudget base escape K+3)) u)
    (possible : ∀ S : Finset V, S.card ≤ K →
      (∀ g ∈ S, G.Near H (sites*(cutBudget base escape K+3)) u g) →
       ((∃ x, passes pass S x) ↔ ∃ y, passes matchPass S y)) :
    G.cutFamily area live pass base escape K u = H.cutFamily area other matchPass base escape K u := by
  ext S
  simp only [cutFamily,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨size,cut,x⟩
    exact ⟨size,(G.minimal_local H gb hb size same).1 cut,
      (possible S size (fun g h => G.minimal_member_near H gb size cut h)).1 x⟩
  · rintro ⟨size,cut,x⟩
    have isCut := (G.minimal_local H gb hb size same).2 cut
    exact ⟨size,isCut,(possible S size (fun g h => G.minimal_member_near H gb size isCut h)).2 x⟩

end Families

/-- A radius accommodating a complete terminal spine and all the short and
long test budgets that a proposed cut needs. -/
def choiceRadius (sites b longer : ℕ) := sites*3 + sites*(b+3) + sites*(longer+3)

include gb hb in
theorem transfer_chosen {live other : V → Prop} {area : Set ℕ} {b longer K : ℕ} {u : V}
    (same : G.SameThrough H live other (choiceRadius sites b longer) u)
    (D : G.Chosen area live b longer K u) : ∃ A : H.Chosen area other b longer K u, A.keys = D.keys := by
  have rootEq := same.restrict (show sites*3 ≤ choiceRadius sites b longer by unfold choiceRadius; omega)
  obtain ⟨x,hx,hit⟩ := D.fromTerminal
  have reach := G.east_near H gb (terminal_some.mp hx).1
  have atX := SameThrough.from_near G H same reach
    (show sites*3+sites*(b+3) ≤ choiceRadius sites b longer by unfold choiceRadius; omega)
  refine ⟨⟨D.keys,D.size,(G.covers_local H gb hb (same.restrict ?_) (fun _ _ => Iff.rfl)).1 D.covers,
    fun e => D.avoids ((G.east_hit_local H gb hb rootEq).2 e),
    x,(G.terminal_local H gb hb rootEq).symm.trans hx,?_⟩,rfl⟩
  · unfold choiceRadius; omega
  · intro g hg
    obtain ⟨ms,test,charge⟩ := hit g hg
    have localEq := atX.restrict (G.test_length (dir := false) test gb)
    have h := G.transport_test H (dir := false) test localEq
    exact ⟨ms,h.1,h.2 ▸ charge⟩

variable [Fintype V]

include gb hb in
theorem signature_local {live other : V → Prop} {area : Set ℕ} {b longer : ℕ} {u : V}
    (same : G.SameThrough H live other (choiceRadius sites b longer) u) (S : Finset V) :
    G.cutSignature area live b u S = H.cutSignature area other b u S := by
  have short := same.restrict (show sites*3 ≤ choiceRadius sites b longer by unfold choiceRadius; omega)
  have terminals := G.terminal_local H gb hb (area := area) short
  let x := (G.terminal area u).getD u
  have reach : G.Near H (sites*3) u x := by
    cases e : G.terminal area u with
    | none => simpa [x,e] using (Near.here (G:=G) (H:=H) (sites*3) u)
    | some z => simpa [x,e] using G.east_near H gb (terminal_some.mp e).1
  have localEq := SameThrough.from_near G H same reach
    (show sites*3+sites*(b+3) ≤ choiceRadius sites b longer by unfold choiceRadius; omega)
  have names : G.keyWord area live b x = H.keyWord area other b x := funext (fun _ => G.keyWord_local H gb hb localEq)
  unfold cutSignature
  rw [← terminals]
  change (S.image (G.keyWord area live b x)).sort _ = (S.image (H.keyWord area other b x)).sort _
  rw [names]

include gb hb in
theorem selected_keys_local {live other : V → Prop} {area : Set ℕ} {b longer K : ℕ} {u : V}
    (same : G.SameThrough H live other (choiceRadius sites b longer) u) (family : Finset (Finset V))
    (existsG : ∃ A : G.Chosen area live b longer K u, A.keys ∈ family)
    (existsH : ∃ A : H.Chosen area other b longer K u, A.keys ∈ family) :
    (lexCutSelector G area live b longer K u family existsG).val.keys =
      (lexCutSelector H area other b longer K u family existsH).val.keys := by
  let X := lexCutSelector G area live b longer K u family existsG
  let Y := lexCutSelector H area other b longer K u family existsH
  obtain ⟨x,hx⟩ := G.transfer_chosen H gb hb same X.val
  obtain ⟨y,hy⟩ := H.transfer_chosen G hb gb same.symm Y.val
  have le := G.lexCut_le existsG y (hy ▸ Y.property)
  have ge := H.lexCut_le existsH x (hx ▸ X.property)
  change G.cutSignature area live b u X.val.keys ≤ _ at le
  change H.cutSignature area other b u Y.val.keys ≤ _ at ge
  have agree (S) := G.signature_local H gb hb (area := area) same S
  rw [hx,←agree,←agree,←hy] at ge
  exact (G.signature_distinguishes X.val y (le_antisymm le ge)).trans hy

end HirschJournal.Marking.Board
