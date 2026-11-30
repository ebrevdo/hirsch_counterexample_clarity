import HirschJournal.SharedLayers

/-!
# One round reads a bounded neighborhood of names (Appendix A.5)

The radius counts a step to the directional key, the cut tests, the
screens read by those cuts, and their terminal-bit tests. It depends on
the number of sites and the budgets, independently of physical widths.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

/-- A uniform radius for every query made by one west-oriented update. -/
def roundRoom (sites b K : ℕ) : ℕ :=
  let longer := cutBudget b b K
  let tests := sites*(cutBudget longer b K+3) + sites*(b+3)
  let choice := choiceRadius sites b longer
  let bits := sites*3 + sites*(b+3) + sites*3
  1 + (tests+choice+bits)

namespace AtLayer

variable {V : Type} [Fintype V] {slots h sites : ℕ} {level : V → ℕ}
  (A B : AtLayer level slots) (bound : ∀ v, level v / 3 < sites)

include bound in
theorem west_retain {live other : V → Prop} {u : V} {b K : ℕ} {area : Set ℕ}
    (law : A.board.RankLaw (h:=h)) (α : ℕ → ℝ) (t : ℝ)
    (old fresh : A.board.RankDraw h → Finset V) (bits : Option V → Bool)
    (same : A.board.SameThrough B.board live other (roundRoom sites b K - 1) u)
    (opened : ∀ v, A.board.Near B.board (roundRoom sites b K - 1) u v →
      ∀ x, v ∈ old x ↔ v ∈ fresh x) :
    retain (A.board.westPlan law live old area b K α t lexCutSelector u) bits ↔
      retain (B.board.westPlan law other fresh area b K α t lexCutSelector u) bits := by
  let longer := cutBudget b b K
  let F := A.board.cutFamily area live (screened law area live old b (2*K) α) longer b K
  let J := B.board.cutFamily area other (screened law area other fresh b (2*K) α) longer b K
  have enough : sites*(cutBudget longer b K+3)+sites*(b+3) ≤ roundRoom sites b K-1 := by
    dsimp [roundRoom,longer]; omega
  have eq : F u = J u := A.screened_family B bound law α old fresh (same.restrict enough)
    (fun v hv => opened v (Near.widen A.board B.board hv enough))
  have choice : choiceRadius sites b longer ≤ roundRoom sites b K-1 := by dsimp [roundRoom,longer]; omega
  have keys := A.board.choosePlan_keys B.board bound bound law law F J t (b := b) (K := K) (area := area)
    (same.restrict choice) eq (fun _ _ => rfl)
  change (Option.map Chosen.keys (A.board.westPlan law live old area b K α t lexCutSelector u)) =
      (Option.map Chosen.keys (B.board.westPlan law other fresh area b K α t lexCutSelector u)) at keys
  cases a : A.board.westPlan law live old area b K α t lexCutSelector u <;>
    cases c : B.board.westPlan law other fresh area b K α t lexCutSelector u <;> simp_all only [Option.map_none,
      Option.map_some,Option.some.injEq,reduceCtorEq,retain]
  rename_i X Y
  have room : sites*3+sites*(b+3)+sites*3 ≤ roundRoom sites b K-1 := by dsimp [roundRoom]; omega
  exact and_congr_right fun _ => A.board.accepts_local B.board bound bound (same.restrict room) X Y keys bits

include bound in
theorem west_round {live other : V → Prop} {u : V} {b K : ℕ} (regions : V → Set ℕ)
    (early late : A.board.RankLaw (h:=h)) (α : ℕ → ℝ) (t : ℝ)
    (old fresh : A.board.RankDraw h → Finset V) (bits : Option V → Bool)
    (same : A.board.SameThrough B.board live other (roundRoom sites b K) u)
    (opened : ∀ v, A.board.Near B.board (roundRoom sites b K) u v →
      ∀ x, v ∈ old x ↔ v ∈ fresh x) :
    let X := A.board.westAdvance early late live old regions b K α t bits lexCutSelector
    let Y := B.board.westAdvance early late other fresh regions b K α t bits lexCutSelector
    (X.live u ↔ Y.live u) ∧ ∀ x, u ∈ X.opened x ↔ u ∈ Y.opened x := by
  let R := roundRoom sites b K
  have positive : 1 ≤ R := by dsimp [R,roundRoom]; omega
  have atChild (v : V) (e : A.board.basic u true = some v) : A.board.Near B.board 1 u v :=
    .step (s := .inl true) (Or.inl e) (.here 0 v)
  have one (v : V) (e : A.board.basic u true = some v) :
      retain (A.board.westPlan early live old (regions u) b K α t lexCutSelector v) bits ↔
      retain (B.board.westPlan early other fresh (regions u) b K α t lexCutSelector v) bits := by
    have room : 1+(R-1) ≤ R := by omega
    exact A.west_retain B bound early α t old fresh bits (SameThrough.from_near A.board B.board same (atChild v e) room)
      (fun w hw => opened w (Near.widen A.board B.board (Near.trans A.board B.board (atChild v e) hw) room))
  have basic : A.board.basic u true = B.board.basic u true := same.atRoot.slot (.inl true)
  constructor
  · change (live u ∧ ∃ v, A.board.basic u true = some v ∧ _) ↔ (other u ∧ ∃ v, B.board.basic u true = some v ∧ _)
    rw [←basic]
    exact and_congr same.atRoot.alive (exists_congr fun v => and_congr_right (one v))
  · intro x
    have enough : sites*(b+3) ≤ R := by dsimp [R,roundRoom]; omega
    have failure := A.blocked_eq B (area := regions u) bound old fresh (same.restrict enough)
      (fun v hv => opened v (Near.widen A.board B.board hv enough))
    simp only [westAdvance,Finset.mem_filter,opened u (.here _ _) x,failure]

end AtLayer
end HirschJournal.Marking.Board
