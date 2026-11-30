import HirschJournal.TestLocality
import HirschJournal.CutTransfers
import HirschJournal.CutSearch

/-!
# Coverage and minimal cuts read a bounded neighborhood (Appendix A)

The test budget bounds the length of every inspected path in terms of the
number of sites. A possible minimal cut can therefore contain only keys in
this neighborhood: removing a necessary key produces a test avoiding all
the other keys.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace HirschJournal.Marking.Board

variable {V : Type} {slots : ℕ} (G H : Board V slots)

theorem Walk.charge_near {area : Set ℕ} {u v : V} {ms} (walk : G.Walk area u ms v)
    {live : V → Prop} {g : V} (charge : g ∈ G.charges live ms) : G.Near H ms.length u g := by
  induction walk with
  | stop => simp [Board.charges] at charge
  | @next m rest last _ valid _ ih =>
    obtain ⟨k,member,hk⟩ := List.mem_filterMap.mp charge
    rcases List.mem_cons.mp member with atHead | later
    · subst k
      exact .step (s := .inl m.direction) (Or.inl (G.charge_basic hk)) (.here _ _)
    · obtain ⟨a,e⟩ := G.valid_has_slot valid
      exact .step (Or.inl e) (ih (List.mem_filterMap.mpr ⟨k,later,hk⟩))

theorem test_length {area : Set ℕ} {u : V} {ms} {dir b} (test : G.DirectionalTest area dir b u ms)
    {sites : ℕ} (bounded : ∀ v, G.site v < sites) : ms.length ≤ sites*(b+3) := by
  obtain ⟨_,_,pre,paid,rfl,sp,_,_,pay⟩ := test
  have budget (s : ℕ) : G.cost s (pre++paid) ≤ b+3 := by
    have free : G.cost s pre ≤ 3 := by
      cases dir
      · exact sp.east_cost s
      · exact sp.west_cost s
    rw [cost_append]; have := pay s; omega
  rw [← NativeStates.TermLegs.Representation.count_moves G (Finset.range sites)
    (fun v => Finset.mem_range.mpr (bounded v))]
  calc
    _ ≤ ∑ _s ∈ Finset.range sites, (b+3) := Finset.sum_le_sum (fun s _ => budget s)
    _ = _ := by simp

theorem transport_test {live other : V → Prop} {area : Set ℕ} {u : V} {ms} {dir b}
    (test : G.DirectionalTest area dir b u ms) (same : G.SameThrough H live other ms.length u) :
    H.DirectionalTest area dir b u ms ∧ G.charges live ms = H.charges other ms := by
  obtain ⟨mid,last,pre,paid,rfl,sp,walk,finish,cost⟩ := test
  have first := sp.walk
  have preSmall : pre.length ≤ (pre++paid).length := by simp
  have preEq := same.restrict preSmall
  have paidEq : G.SameThrough H live other paid.length mid := fun z reach =>
    same z (by rw [List.length_append]; exact Near.trans G H (Walk.near G H first) reach)
  have lastEq := paidEq last (Walk.near G H walk)
  obtain ⟨inH,_,costEq⟩ := Walk.same_trace G H walk paidEq
  have leafEq : G.leaf last ↔ H.leaf last := by
    unfold leaf
    rw [show G.basic last true = H.basic last true from lastEq.slot (.inl true)]
  have endH : H.Ends area dir last := by
    unfold Ends at finish ⊢; simpa only [shore,site,← lastEq.layer,← leafEq] using finish
  exact ⟨⟨mid,last,pre,paid,rfl,Spine.same_trace G H sp preEq,inH,endH,
    fun s => (costEq s).symm.trans_le (cost s)⟩,(Walk.same_trace G H (first.append walk) same).2.1⟩

theorem directionCover_local {live other : V → Prop} {area : Set ℕ} {u : V} {S T : Finset V}
    {sites b : ℕ} (gb : ∀ v, G.site v < sites) (hb : ∀ v, H.site v < sites) (dir : Bool)
    (same : G.SameThrough H live other (sites*(b+3)) u)
    (keys : ∀ z, G.Near H (sites*(b+3)) u z → (z ∈ S ↔ z ∈ T)) :
    G.directionCover area live dir b u S ↔ H.directionCover area other dir b u T := by
  have go (G H : Board V slots) (live other : V → Prop) (S T : Finset V)
      (lim : ∀ v, H.site v < sites) (agree : G.SameThrough H live other (sites*(b+3)) u)
      (matchKeys : ∀ z, G.Near H (sites*(b+3)) u z → z ∈ S → z ∈ T)
      (cover : G.directionCover area live dir b u S) : H.directionCover area other dir b u T := by
    intro ms test
    have bound := H.test_length test lim
    obtain ⟨inG,ch⟩ := H.transport_test G test (agree.symm.restrict bound)
    obtain ⟨g,hg,mem⟩ := cover ms inG
    obtain ⟨_,_,pre,paid,eq,sp,walk,_,_⟩ := inG
    have near : G.Near H ms.length u g := by
      subst ms
      exact Walk.charge_near G H (sp.walk.append walk) hg
    exact ⟨g,ch.symm ▸ hg,matchKeys _ (Near.widen G H near bound) mem⟩
  exact ⟨go G H live other S T hb same (fun z hz => (keys z hz).1),
    go H G other live T S gb same.symm (fun z hz => (keys z (Near.symm H G hz)).2)⟩

theorem covers_local {live other : V → Prop} {area : Set ℕ} {u : V} {S T : Finset V}
    {sites b : ℕ} (gb : ∀ v, G.site v < sites) (hb : ∀ v, H.site v < sites)
    (same : G.SameThrough H live other (sites*(b+3)) u)
    (keys : ∀ z, G.Near H (sites*(b+3)) u z → (z ∈ S ↔ z ∈ T)) :
    G.covers area live b u S ↔ H.covers area other b u T :=
  G.directionCover_local H gb hb false same keys

theorem minimal_local {live other : V → Prop} {area : Set ℕ} {u : V} {B : Finset V}
    {sites base escape K : ℕ} (gb : ∀ v, G.site v < sites) (hb : ∀ v, H.site v < sites)
    (card : B.card ≤ K) (same : G.SameThrough H live other (sites*(cutBudget base escape K+3)) u) :
    G.minimalCut area live base escape u B ↔ H.minimalCut area other base escape u B := by
  have atSet (S : Finset V) (bound : S.card ≤ K) : G.covers area live (cutBudget base escape S.card) u S ↔
      H.covers area other (cutBudget base escape S.card) u S := by
    have grow := Nat.mul_le_mul_right (escape+3) bound
    apply G.covers_local H gb hb (same.restrict (Nat.mul_le_mul_left _ (by unfold cutBudget; omega)))
    exact fun _ _ => Iff.rfl
  unfold minimalCut
  constructor
  · rintro ⟨full,proper⟩
    exact ⟨(atSet B card).1 full,fun S sub cov => proper S sub ((atSet S ((Finset.card_le_card sub.le).trans card)).2 cov)⟩
  · rintro ⟨full,proper⟩
    exact ⟨(atSet B card).2 full,fun S sub cov => proper S sub ((atSet S ((Finset.card_le_card sub.le).trans card)).1 cov)⟩

theorem minimal_member_near {live : V → Prop} {area : Set ℕ} {u g : V} {B : Finset V}
    {sites base escape K : ℕ} (gb : ∀ v, G.site v < sites) (card : B.card ≤ K)
    (minimal : G.minimalCut area live base escape u B) (member : g ∈ B) :
    G.Near H (sites*(cutBudget base escape K+3)) u g := by
  obtain ⟨hit⟩ := G.necessity_exists minimal member
  have charged : g ∈ G.charges live (hit.pre ++ hit.move :: hit.tail) :=
    List.mem_filterMap.mpr ⟨hit.move,List.mem_append_right _ List.mem_cons_self,hit.charge⟩
  obtain ⟨last,walk,_⟩ := hit.path.walk
  have bound := G.test_length (dir := false) hit.path gb
  have grow := Nat.mul_le_mul_right (escape+3) ((Nat.sub_le B.card 1).trans card)
  apply Near.widen G H (Walk.charge_near G H walk charged)
  exact bound.trans (Nat.mul_le_mul_left _ (by unfold cutBudget; omega))

end HirschJournal.Marking.Board
