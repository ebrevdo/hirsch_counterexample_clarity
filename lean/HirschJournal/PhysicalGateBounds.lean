import HirschJournal.MarkingScale

/-!
# Actual gate estimates on good descriptions (Appendix A.5)

Here the board in the gate bounds is the completed observation of the very
term being marked. The witness lists are computed from the common law.
Survival and flags can be read at any fixed rank assignment, since both
depend on the structural draw alone.
-/

noncomputable section
open Classical

namespace HirschJournal.NativeStates.TermLegs.MarkingScale

open HirschJournal.Marking Board HirschJournal.AppendixA2 HirschJournal.GateParameters
variable (z : MarkingScale) {n : ℕ} {w : Block n z.sites} (B : Boundaries w)
  (a : Node n) (fit : B.panel.Fits a.term)

abbrev Good := GoodAt (slots:=z.slots) B z.settings z.last z.budgetE a fit (z.keep B)
abbrev table (d : Fin (4*z.cap)) (hg : z.Good B a fit d) :=
  goodTable (slots:=z.slots) B z.settings z.last z.budgetE a fit (z.keep B) d hg
abbrev name (d : Fin (4*z.cap)) :=
  sourceName (slots:=z.slots) B z.settings z.last z.budgetE a fit (z.keep B) d
abbrev Flags := Fin z.height → Option z.Vertex → Bool

def survivalEvent (d : Fin (4*z.cap)) (bits : z.Flags) := z.lives B a (z.outcome d bits z.defaultRank)

def flagged (dir : Bool) (d : Fin (4*z.cap)) (bits : z.Flags) :=
  ∃ b ∈ witnesses (Boundaries.micro w) (z.keep B) dir a, z.survivalEvent B b d bits

def keyEvent (d : Fin (4*z.cap)) (bits : z.Flags) (r : z.Rank) : Prop :=
  ∃ hg : z.Good B a fit d,
    let T := z.table B a fit d hg
    let old := z.settings.frame table_bound bits T z.last.val z.last.isLt
    ∀ dir, z.name B a fit d (physicalKey (w:=w) a dir) ∈
      T.board.finalOpen Set.univ old.live (old.opened r) old.direction z.budgetE

abbrev seen_event (d : Fin (4*z.cap)) (hg : z.Good B a fit d) :=
  good_observes (slots:=z.slots) B z.settings z.last z.budgetE a fit (z.keep B) d hg

/-- On a good depth the structural event at the physical root is the
liveness computed by the finite board. -/
theorem survival_at_root (d : Fin (4*z.cap)) (hg : z.Good B a fit d) (bits : z.Flags) :
    z.survivalEvent B a d bits ↔
      (z.settings.frame table_bound bits (z.table B a fit d hg) z.last.val z.last.isLt).live
        (z.name B a fit d (sourceRoot a)) := by
  let T := z.table B a fit d hg
  let nm := z.name B a fit d
  let home := sourceRoot a
  let G := source (slots:=z.slots) B a fit (z.keep B)
  let o := z.outcome d bits z.defaultRank
  have observed : G.Realizes nm home (1+z.settings.room (sites:=z.sites) z.last.val) T :=
    Realizes.shrink G nm (z.seen_event B a fit d hg) (Nat.le_add_left _ _)
  have same := B.decisions_agree z.settings z.last z.law z.allowance z.structureOf o z.defaultRank
    a.term fit home T observed
  exact same.1

section StructuralSurvival

attribute [local instance 10000] Classical.propDecidable

theorem root_survives (d : Fin (4*z.cap)) (hg : z.Good B a fit d) (mid : Boundaries.micro w a.layer) :
    z.survival ≤ productProbability (WindowExperiment.fair (V:=z.Vertex)).mass z.height (z.survivalEvent B a d) := by
  let T := z.table B a fit d hg
  let nm := z.name B a fit d
  let live : z.Flags → Prop := fun bits =>
    (z.settings.frame table_bound bits T z.last.val z.last.isLt).live (nm (sourceRoot a))
  obtain ⟨interior,keys⟩ := good_keys (slots:=z.slots) B z.settings z.last z.budgetE a fit (z.keep B) d hg mid
  let prob := productProbability (WindowExperiment.fair (V:=z.Vertex)).mass z.height
  have per : z.survival ≤ prob live :=
    T.board.manuscript_structural_survival z.C z.base z.large table_bound lexCutSelector
      z.positive interior (keys false) (keys true)
  have event : live = z.survivalEvent B a d :=
    funext fun bits => propext (z.survival_at_root B a fit d hg bits).symm
  exact per.trans_eq (congrArg prob event)

end StructuralSurvival

theorem rare_miss (mid : Boundaries.micro w a.layer) (dir : Bool) :
    z.law.prob (fun x => z.survivalEvent B a (WindowExperiment.depth x) (WindowExperiment.history x) ∧
      ¬ z.flagged B a dir (WindowExperiment.depth x) (WindowExperiment.history x)) ≤ z.allowance := by
  apply le_trans (z.law.prob_mono ?_) (z.missed B a mid dir)
  intro x pair
  let representative := z.outcome (WindowExperiment.depth x) (WindowExperiment.history x) z.defaultRank
  refine ⟨(z.lives_congr B a representative x rfl).mp pair.1,fun flag => ?_⟩
  obtain ⟨b,mem,yes⟩ := flag
  exact pair.2 ⟨b,mem,(z.lives_congr B b representative x rfl).mpr yes⟩

attribute [local instance 10000] Classical.propDecidable

theorem rank_passes (d : Fin (4*z.cap)) (hg : z.Good B a fit d) (bits : z.Flags) (mid : Boundaries.micro w a.layer) :
    (((q z.C z.base:ℕ):ℝ)⁻¹)^4 * target (C:=z.C) (z.base:ℝ)⁻¹ 0/4 ≤ z.rankLaw.prob (z.keyEvent B a fit d bits) := by
  let T := z.table B a fit d hg
  let nm := z.name B a fit d
  obtain ⟨interior,keys⟩ := good_keys B z.settings z.last z.budgetE a fit (z.keep B) d hg mid
  have bound := T.board.manuscript_two_keys_univ z.C z.base z.large z.positive z.screens table_bound lexCutSelector
    bits interior (keys false) (keys true)
  apply bound.trans (z.rankLaw.prob_mono ?_)
  intro r pair
  refine ⟨hg,fun dir => ?_⟩
  cases dir with
  | false => exact pair (Finset.mem_insert_self _ _)
  | true => exact pair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem flag_mark (d : Fin (4*z.cap)) (bits : z.Flags) (r : z.Rank) (mid : Boundaries.micro w a.layer)
    (left : z.flagged B a false d bits) (right : z.flagged B a true d bits) (passes : z.keyEvent B a fit d bits r) :
    termMark B.panel (z.keep B) (z.limited B) (z.draw B (z.outcome d bits r)) z.budgetE a := by
  obtain ⟨gd,passed⟩ := passes
  apply B.mark_of_table z.settings z.last z.budgetE z.law z.allowance z.structureOf
    (z.outcome d bits r) r a fit mid (z.limited B) (z.table B a fit d gd) (z.seen_event B a fit d gd) _ passed
  intro dir
  have flag : z.flagged B a dir d bits := by cases dir <;> assumption
  obtain ⟨b,mem,yes⟩ := flag
  exact ⟨b,mem,(z.lives_congr B b (z.outcome d bits z.defaultRank) (z.outcome d bits r) rfl).mp yes⟩

end HirschJournal.NativeStates.TermLegs.MarkingScale
