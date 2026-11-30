import HirschJournal.SharedMark

/-!
# Comparing the two-key event at one fixed root (Appendix A.5)

A single good description depth realizes all slots that can occur in
either final test. Inside that radius the compiled witness tables and the
common draws give the frame's liveness and old openings. Any final path
escaping on the table therefore escapes on the genuine term.
-/

noncomputable section
open Classical

namespace HirschJournal.NativeStates.TermLegs

open HirschJournal.Marking Board
open HirschJournal.AppendixA2
open HirschJournal.FiniteNames

variable {n L slots cap h : ℕ} {w : Block n L} (B : Boundaries w) (S : GateSettings h)
  (last : Fin h) (E : ℕ)

/-- One step to either key, the whole final test, and the history at every
visited tip. The last two levels are the boundary margin of the completion. -/
def inspectionRadius (S : GateSettings h) (L : ℕ) (last : Fin h) (E : ℕ) : ℕ :=
  (1+L*(E+3)+(1+S.room (sites:=L) last.val))+2

def inspectionSize (S : GateSettings h) (L slots : ℕ) (last : Fin h) (E : ℕ) : ℕ :=
  (roomWords (Slot:=TestSlot slots) (inspectionRadius S L last E)).card

theorem inspectionSize_pos : 0 < inspectionSize S L slots last E :=
  Finset.card_pos.mpr ⟨[],mem_roomWords.mpr (Nat.zero_le _)⟩

variable {ι : Type} [Fintype ι] {State : ι → Type} [∀ i, Fintype (State i)] (law : Pins ι State)
  (ε : ℝ) (structureOf : Pins.Draw State → Structural L slots cap h)

variable (o : Pins.Draw State) (rank : RankValues L slots cap h) (a : Node n) (fit : B.panel.Fits a.term)
  (mid : Boundaries.micro w a.layer)

/-- The genuine physical vertex at the end of a directional leg. -/
def physicalKey (d : Bool) : Vertices a.term :=
  ⟨(straight (Boundaries.micro w) d a.term).key,key_mem_pool _ d _⟩

include mid in
theorem physicalKey_basic (keep : Bool → Node n → Bool) (d : Bool) :
    (actualBoard B.panel a.term fit keep slots).basic ⟨.real a,root_mem_pool _⟩ d = some (physicalKey (w:=w) a d) := by
  apply Option.map_injective (f:=Subtype.val) Subtype.val_injective
  rw [actual_basic]; simp [basicTip,mid,physicalKey]

include mid in
/-- Transfer both passing final keys on the common table into the exact
test used to mark the actual subterm. -/
theorem Boundaries.mark_of_table
    (budget : ListBudget (Boundaries.micro w) (B.fullKeep S last law ε structureOf) slots) :
    let full := B.fullKeep S last law ε structureOf
    let G := actualBoard B.panel a.term fit full slots
    let root : Vertices a.term := ⟨.real a,root_mem_pool _⟩
    let x := structureOf o
    let name := G.tag cap (actual_layers B a.term fit full) x.depth
    let draw := B.decisions S last law ε structureOf o rank
    let seen := 1+L*(E+3)+(1+S.room (sites:=L) last.val)
    ∀ T : AtLayer (@tableLayer L slots cap) slots,
    let old := S.frame table_bound x.bits T last.val last.isLt
    G.Realizes name root seen T →
    (∀ d, ∃ b ∈ witnesses (Boundaries.micro w) full d a, (B.witnessData S last law ε structureOf b).survives o) →
    (∀ d, name (physicalKey (w:=w) a d) ∈ T.board.finalOpen Set.univ old.live (old.opened rank) old.direction E) →
    termMark B.panel full budget draw E a := by
  intro full G root x name draw seen T old observed flags opened
  refine ⟨fit,mid,fun d => ?_⟩
  obtain ⟨b,mem,alive⟩ := flags d
  let z := physicalKey (w:=w) a d
  have key := physicalKey_basic (slots:=slots) B a fit mid full d
  have first : G.Near G 1 root z := .step (s:=.inl d) (Or.inl key) (.here _ _)
  have localData (v : Vertices a.term) (near : G.Near G (L*(E+3)) z v) :=
    B.decisions_agree S last law ε structureOf o rank a.term fit v T
      (Realizes.from_near G name observed (Near.trans G G first near) le_rfl)
  have reading : G.Reading T name (fun v => draw.live v.val) old.live (L*(E+3)) z :=
    ⟨Realizes.from_near G name observed first (Nat.le_add_right _ _),
     tag_layer G (actual_layers B a.term fit full) x.depth,fun v near => (localData v near).1⟩
  have previousDraw (v : Vertices a.term) (near : G.Near G (L*(E+3)) z v) :
      v ∈ previous draw a.term ↔ name v ∈ old.opened rank := by
    simpa only [previous,Finset.mem_filter,Finset.mem_univ,true_and] using (localData v near).2
  have final := Reading.lift_final (G:=G) (T:=T) (name:=name) (sites:=L)
    (fun y => by have := @table_bound L slots cap y; change tableLayer y / 3 < L; omega)
    reading previousDraw (opened d)
  have dir : old.direction = draw.direction := S.frame_direction table_bound x.bits T last.val last.isLt
  rw [dir] at final
  exact ⟨⟨b,mem,⟨.real b,visited_mem_pool _ d a.term (List.mem_filter.mp mem).1⟩,rfl,alive⟩,z,final,rfl⟩

end HirschJournal.NativeStates.TermLegs
