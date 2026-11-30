import HirschJournal.HistoryNeighborhood

/-!
# Reading a survival decision at a strict descendant key (Appendix A.5)

An interior's new liveness is its old liveness followed by a test at one
of its two keys. The query at that key depends only on the named slots
below the key. In particular the interior can compute survival before
deciding whether its own witness lists should include itself.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

structure GateSettings (h : ℕ) where
  grid : RankGrid h
  permit : ℝ
  positive : 0 < permit
  permitted : permit ≤ 1
  cutoffs : ∀ r ≤ h, 0 < grid.below r
  width : ℕ
  K : ℕ
  β : ℕ → ℕ
  α : ℕ → ℕ → ℝ
  target : ℕ → ℝ

namespace GateSettings

variable {V : Type} [Fintype V] {slots sites h : ℕ} (S : GateSettings h) {level : V → ℕ}
  (bound : ∀ v, level v < 3*sites) (bits : Fin h → Option V → Bool)

/-- Previous direction is common to all completions. -/
def direction (i : ℕ) (hi : i < h) : Bool :=
  if i = 0 then false else bits ⟨i-1,by omega⟩ none

def frame (A : AtLayer level slots) (i : ℕ) (hi : i < h) :=
  A.board.evaluate S.grid S.positive S.permitted S.cutoffs bound S.width S.K S.β S.α S.target lexCutSelector bits i hi

theorem frame_direction (A : AtLayer level slots) (i : ℕ) (hi : i < h) :
    (S.frame bound bits A i hi).direction = direction bits i hi := by
  cases i with
  | zero => rfl
  | succ r => simp only [frame,evaluate,AtLayer.advance_direction,direction,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]

def room (i : ℕ) := historyRoom sites S.K S.β i

/-- At step `i+1` the previously chosen direction determines the key
inspected at every interior. -/
def keyQuery (A : AtLayer level slots) (i : ℕ) (hi : i+1 < h) (v : V) : Prop :=
  let old := S.frame bound bits A i (Nat.lt_of_succ_lt hi)
  let row := bits ⟨i,Nat.lt_of_succ_lt hi⟩
  let region := mergerArea S.width (i+1) (A.board.site v)
  let b := S.β i+3
  let t := S.target (i+1)/4
  if direction bits i (Nat.lt_of_succ_lt hi) = false then
    let early := A.board.atCutoff S.grid S.positive S.permitted S.cutoffs (i+1) hi.le
    retain (A.board.westPlan early old.live old.opened region b S.K (S.α (i+1)) t lexCutSelector v) row
  else
    let mir := A.board.reflect bound
    let early := mir.atCutoff S.grid S.positive S.permitted S.cutoffs (i+1) hi.le
    let previous := old.opened ∘ (A.board.mirrorDraw bound).symm
    retain (mir.westPlan early old.live previous (mirrorArea sites region) b S.K (S.α (i+1)) t lexCutSelector v)
      (reflectCoin row)

theorem keyQuery_local (A B : AtLayer level slots) (i : ℕ) (hi : i+1<h) (u : V)
    (shape : A.board.SameThrough B.board (fun _ => True) (fun _ => True) (S.room (sites:=sites) (i+1)) u) :
    S.keyQuery bound bits A i hi u ↔ S.keyQuery bound bits B i hi u := by
  let ok := Nat.lt_of_succ_lt hi
  let f := S.frame bound bits A i ok
  let g := S.frame bound bits B i ok
  let r := roundRoom sites (S.β i+3) S.K
  have previous (v : V) (seen : A.board.Near B.board (r-1) u v) :
      (f.live v ↔ g.live v) ∧ ∀ x, v ∈ f.opened x ↔ v ∈ g.opened x := by
    apply A.evaluate_local B bound S.grid S.positive S.permitted S.cutoffs S.width S.K S.β S.α S.target bits ok
    exact SameThrough.from_near A.board B.board shape seen (Nat.add_le_add_right (Nat.sub_le r 1) _)
  have same : A.board.SameThrough B.board f.live g.live (r-1) u := by
    intro v near
    have geom := shape v (Near.widen A.board B.board near ((Nat.sub_le r 1).trans (Nat.le_add_right r _)))
    exact ⟨rfl,geom.slot,(previous v near).1⟩
  unfold keyQuery
  split
  · exact A.west_retain B (fun v => by have := bound v; omega) _ _ _ _ _ _ same (fun v hv => (previous v hv).2)
  · rw [← A.mirror_same B bound]
    exact (A.reversed bound).west_retain (B.reversed bound) (fun v => by have := bound v; omega) _ _ _ _ _ _
      (A.same_reversed B bound same) (fun v hv x =>
        (previous v (near_of_reflect A.board B.board bound bound hv)).2 _)

/-- Recover the evaluator's actual update from the decision at the
appropriate directional key and the preceding liveness at its source. -/
theorem live_succ (A : AtLayer level slots) (i : ℕ) (hi : i+1<h) (u v : V)
    (key : A.board.basic u (!(direction bits i (Nat.lt_of_succ_lt hi))) = some v)
    (own : A.board.site u = A.board.site v) :
    (S.frame bound bits A (i+1) hi).live u ↔
      (S.frame bound bits A i (Nat.lt_of_succ_lt hi)).live u ∧ S.keyQuery bound bits A i hi v := by
  have dir := S.frame_direction bound bits A i (Nat.lt_of_succ_lt hi)
  unfold frame at dir ⊢
  rw [evaluate]
  unfold keyQuery frame
  cases eq : direction bits i (Nat.lt_of_succ_lt hi) <;>
    simp [eq] at key <;>
    simp [advance,dir,eq,westAdvance,after,reflect,key] <;> rw [own] <;> exact fun _ => Iff.rfl

end GateSettings
end HirschJournal.Marking.Board
