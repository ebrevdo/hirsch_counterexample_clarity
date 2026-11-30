import HirschJournal.GateCoverage
import HirschJournal.RepeatedSurvival

/-!
# Appendix A.4. Structural survival of the actual evaluator

The last column of the independent structural table is unused by the
final escape test. Including it lets this statement use the manuscript's
one table with one row for each nominal round.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2 HirschJournal.GateParameters

variable {V : Type} [Fintype V] {slots : ℕ} (G : Board V slots)
  (C B : ℕ) (large : 2 ≤ B) (bounded : ∀ g, G.layer g < 3*(width C B)^rounds C)
  (select : CutSelector V slots)

private def structuralStep (i : ℕ) (old : GateFrame (h:=rounds C) G) (bits : Option V → Bool) : GateFrame (h:=rounds C) G :=
  if hi : i+1 < rounds C then
    let first := G.manuscriptRankLaw C B large (i+1) hi.le
    let second := G.manuscriptRankLaw C B large (i+2) (Nat.succ_le_iff.mpr hi)
    let firstMirror := (G.reflect bounded).manuscriptRankLaw C B large (i+1) hi.le
    let secondMirror := (G.reflect bounded).manuscriptRankLaw C B large (i+2) (Nat.succ_le_iff.mpr hi)
    G.advance bounded first second firstMirror secondMirror old
      (fun u => mergerArea (width C B) (i+1) (G.site u)) (budget C i+3) (cutSize C)
      (alpha (C:=C) (B:ℝ)⁻¹ (i+1)) (target (C:=C) (B:ℝ)⁻¹ (i+1)/4) bits select
  else old

private theorem evaluated_prefix (hpos : 0 < rounds C) (bits : Fin (rounds C) → Option V → Bool)
    (i : ℕ) (ok : i < rounds C) :
    G.manuscriptFrame C B large bounded select bits i ok =
      runRounds (G.structuralStep C B large bounded select) 0 i (fun j => bits ⟨j.val,j.isLt.trans ok⟩)
        (G.initialFrame (G.manuscriptRankLaw C B large 1 (Nat.succ_le_iff.mpr hpos))) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [runRounds_last,Nat.zero_add]
    have earlier : i < rounds C := Nat.lt_of_succ_lt ok
    have eq : (fun j : Fin i => bits ⟨j.castSucc.val,j.castSucc.isLt.trans ok⟩) =
        (fun j => bits ⟨j.val,j.isLt.trans earlier⟩) := rfl
    rw [eq,← ih earlier]
    simp only [structuralStep,dite_eq_left ok,manuscriptFrame,evaluate]
    rfl

/-- Appendix A.4. The live interior survives with probability at least
`2^(-(K+2)h)` over the actual independent structural round tables. -/
theorem manuscript_structural_survival (Cpos : 0 < C) {u west east : V} (micro : G.interior u)
    (westKey : G.basic u false = some west) (eastKey : G.basic u true = some east) :
    let H := rounds C
    let positive : 0 < H := by unfold H rounds; positivity
    let last : H-1 < H := Nat.sub_lt positive (Nat.succ_pos _)
    let fair := fairTable (fun _ : Option V => true)
    (1/2 : ℝ)^((cutSize C+2)*H) ≤ productProbability fair.mass H
      (fun bits => (G.manuscriptFrame C B large bounded select bits (H-1) last).live u) := by
  intro H positive last fair
  let initial := G.initialFrame (G.manuscriptRankLaw C B large 1 (Nat.succ_le_iff.mpr positive))
  let step := G.structuralStep C B large bounded select
  let p : ℝ := (1/2 : ℝ)^(cutSize C+2)
  have pnon : 0 ≤ p := by unfold p; positivity
  have pl : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have survive (i : ℕ) (old : GateFrame (h:=H) G) (alive : old.live u) :
      p ≤ ∑ x : Option V → Bool, fair.mass x*Pins.ind (fun x => (step i old x).live u) x := by
    by_cases hi : i+1 < H
    · have hi' : i+1 < rounds C := hi
      have h := G.advance_live_probability bounded (G.manuscriptRankLaw C B large (i+1) hi.le)
        (G.manuscriptRankLaw C B large (i+2) (Nat.succ_le_iff.mpr hi))
        ((G.reflect bounded).manuscriptRankLaw C B large (i+1) hi.le)
        ((G.reflect bounded).manuscriptRankLaw C B large (i+2) (Nat.succ_le_iff.mpr hi)) old
        (fun v => mergerArea (width C B) (i+1) (G.site v)) (budget C i+3) (cutSize C)
        (alpha (C:=C) (B:ℝ)⁻¹ (i+1)) (target (C:=C) (B:ℝ)⁻¹ (i+1)/4) alive eastKey westKey select
      simpa only [step,structuralStep,dite_eq_left hi',Pins.prob,Pins.mean] using h
    · have yes (x : Option V → Bool) : (step i old x).live u := by
        change (G.structuralStep C B large bounded select i old x).live u
        unfold structuralStep
        rwa [dite_eq_right hi]
      simp only [Pins.ind,yes,ite_true,mul_one,fair.mass_unit]
      exact pl
  have chain := repeated_survival fair.mass fair.mass_nonnegative fair.mass_unit step
    (fun frame : GateFrame (h:=H) G => frame.live u) pnon survive 0 H initial micro
  have eq : (fun bits => runRounds step 0 H bits initial) =
      fun bits => G.manuscriptFrame C B large bounded select bits (H-1) last := by
    funext bits
    let i := H-1
    have hEq : i+1 = H := Nat.sub_add_cancel positive
    rw [runRounds_last_of_eq step 0 hEq,Nat.zero_add]
    have no : ¬ i+1 < H := by rw [hEq]; exact Nat.lt_irrefl _
    have extra (old : GateFrame (h:=H) G) (x : Option V → Bool) : step i old x = old := by
      unfold step structuralStep
      rw [dite_eq_right no]
    rw [extra]
    exact (G.evaluated_prefix C B large bounded select positive bits i last).symm
  have event : (fun bits => (runRounds step 0 H bits initial).live u) =
      fun bits => (G.manuscriptFrame C B large bounded select bits (H-1) last).live u := by
    funext bits
    rw [congrFun eq bits]
  rw [event] at chain
  rw [pow_mul]
  exact chain

end HirschJournal.Marking.Board
