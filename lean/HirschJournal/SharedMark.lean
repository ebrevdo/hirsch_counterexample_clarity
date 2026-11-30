import HirschJournal.PhysicalSurvival
import HirschJournal.LiftNamedTest
import HirschJournal.WindowLaw

/-!
# One draw gives one marking of every physical term (Appendix A.5)

Liveness is chosen from the common structural draw. Each old opening reads
the common rank and permission entries at the same named slots. On any
part of the actual board realized by the common completion, these choices
are exactly the final frame's liveness and old openings.
-/

noncomputable section
open Classical

namespace HirschJournal.NativeStates.TermLegs

open HirschJournal.Marking Board
open HirschJournal.AppendixA2

variable {n L slots cap h : ℕ} {w : Block n L} (B : Boundaries w) (S : GateSettings h)
  (last : Fin h)

abbrev TableSites (L slots cap : ℕ) :=
  ↥((Finset.univ : Finset (Table L slots cap)).image (fun z => tableLayer z / 3))

abbrev RankValues (L slots cap h : ℕ) := Pins.Draw (RankGrid.Coordinate (Table L slots cap) (TableSites L slots cap) h)

theorem frame_only_middle (T : AtLayer (@tableLayer L slots cap) slots)
    (bits : Fin h → Option (Table L slots cap) → Bool) (u : Table L slots cap) (i : ℕ) (hi : i<h) :
    (S.frame table_bound bits T i hi).live u → T.board.interior u := by
  induction i with
  | zero => exact id
  | succ i ih => exact fun yes => ih (by omega) (T.board.advance_live_subset table_bound _ _ _ _ _ _ _ _ _ _ _ _ u yes)

variable {ι : Type} [Fintype ι] {State : ι → Type} [∀ i, Fintype (State i)] (law : Pins ι State)
  (ε : ℝ) (structureOf : Pins.Draw State → Structural L slots cap h)

def Boundaries.decisions (o : Pins.Draw State) (rank : RankValues L slots cap h) : NamedDecisions n where
  live
    | .real a => (B.witnessData S last law ε structureOf a).survives o
    | .shore _ _ => False
  direction := GateSettings.direction (structureOf o).bits last.val last.isLt
  old := B.readTip (B.fullKeep S last law ε structureOf) (structureOf o).depth (S.room (sites:=L) last.val)
    (fun T u => u ∈ (S.frame table_bound (structureOf o).bits T last.val last.isLt).opened rank)

/-- Both components of the marking agree with the model at any sufficiently
deeply observed tip. The same witness tables are used at every root. -/
theorem Boundaries.decisions_agree (o : Pins.Draw State) (rank : RankValues L slots cap h)
    {j : ℕ} (top : Term n j) (fit : B.panel.Fits top) (v : Vertices top)
    (T : AtLayer (@tableLayer L slots cap) slots) :
    let full := B.fullKeep S last law ε structureOf
    let G := actualBoard B.panel top fit full slots
    let x := structureOf o
    let name := G.tag cap (actual_layers B top fit full) x.depth
    let draw := B.decisions S last law ε structureOf o rank
    let frame := S.frame table_bound x.bits T last.val last.isLt
    G.Realizes name v (1+S.room (sites:=L) last.val) T →
      (draw.live v.val ↔ frame.live (name v)) ∧ (draw.old v.val ↔ name v ∈ frame.opened rank) := by
  intro full G x name draw frame observed
  have old : draw.old v.val ↔ name v ∈ frame.opened rank := by
    apply B.readTip_agrees
    · intro A C u shape
      exact (A.evaluate_local C table_bound S.grid S.positive S.permitted S.cutoffs S.width S.K S.β S.α S.target
        x.bits last.isLt shape).2 rank
    · exact fun _ _ _ _ _ => rfl
    · exact Realizes.shrink G name observed (by omega)
  refine ⟨?_,old⟩
  cases src : v.val with
  | real a =>
    let earlier := fun dir (b : Node n) => if mass b.term < mass a.term then full dir b else false
    have agree := B.survival_agrees S x top fit full earlier a v src
      (fun dir b small => by simp [earlier,small]) last.val last.isLt T observed
    exact (B.survives_eq S last law ε structureOf a o).trans agree
  | shore j d =>
    change False ↔ _
    refine ⟨False.elim,fun yes => ?_⟩
    have interior := frame_only_middle S T x.bits (name v) last.val last.isLt yes
    have layer := tag_layer G (actual_layers B top fit full) x.depth v
    have physical : G.interior v := by change tableLayer (name v) % 3 = 1 at interior; rwa [layer] at interior
    obtain ⟨z,hz⟩ := actual_keys B top fit full v physical true
    have key := actual_basic B.panel top fit full v true (slots:=slots)
    change (G.basic v true).map Subtype.val = _ at key
    rw [hz,src] at key; contradiction

end HirschJournal.NativeStates.TermLegs
