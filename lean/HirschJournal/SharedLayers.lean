import HirschJournal.LocalPlan
import HirschJournal.PaddedBoard

/-!
# Comparing gate computations on the common table (Appendix A.5)

All names on the table have fixed layers. Consequently both completions
use exactly the same sites, rank coordinates, permission coordinates and
product law. A draw can be used literally in each of the two tests.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} {slots : ℕ}

/-- Finite slots together with a prescribed layer at every table entry. -/
structure AtLayer (level : V → ℕ) (slots : ℕ) where
  raw : Board V slots
  prescribed : ∀ u, raw.layer u = level u

namespace AtLayer

variable {level : V → ℕ}

/-- Expose the prescribed function definitionally, so that the pin types of
two such boards are genuinely identical. -/
abbrev board (A : AtLayer level slots) : Board V slots where
  layer := level
  rank := A.raw.rank
  basic := A.raw.basic
  candidate := A.raw.candidate
  east := by intro u v h; simpa [← A.prescribed] using A.raw.east h
  west := by intro u v h; simpa [← A.prescribed] using A.raw.west h
  basic_rank := A.raw.basic_rank
  candidate_shape := by intro u d k v h; simpa [← A.prescribed] using A.raw.candidate_shape h
  candidate_rank := A.raw.candidate_rank
  both_or_neither := A.raw.both_or_neither

@[simp] theorem same_board (A : AtLayer level slots) : A.board = A.raw := by
  cases A with
  | mk r eq =>
    obtain rfl : r.layer = level := funext eq
    cases r; rfl

variable [Fintype V] {h : ℕ} (A B : AtLayer level slots)

theorem blocked_eq {live other : V → Prop}
    {u : V} {area : Set ℕ} {sites b : ℕ} (bounded : ∀ g, level g / 3 < sites)
    (old fresh : A.board.RankDraw h → Finset V)
    (same : A.board.SameThrough B.board live other (sites*(b+3)) u)
    (openings : ∀ v, A.board.Near B.board (sites*(b+3)) u v → ∀ x, v ∈ old x ↔ v ∈ fresh x) :
    blocked (G:=A.board) area live old b u = blocked (G:=B.board) area other fresh b u := by
  funext x; apply propext
  apply A.board.covers_local B.board bounded bounded same
  intro v near
  simp only [Finset.mem_filter,openings v near x]

theorem screened_at {live other : V → Prop} {u : V} {sites b D : ℕ} {area : Set ℕ}
    (bounded : ∀ g, level g / 3 < sites) (law : A.board.RankLaw (h:=h)) (α : ℕ → ℝ)
    (old fresh : A.board.RankDraw h → Finset V)
    (same : A.board.SameThrough B.board live other (sites*(b+3)) u)
    (openings : ∀ v, A.board.Near B.board (sites*(b+3)) u v → ∀ x, v ∈ old x ↔ v ∈ fresh x)
    (x : A.board.RankDraw h) :
    u ∈ screened (G:=A.board) law area live old b D α x ↔
      u ∈ screened (G:=B.board) law area other fresh b D α x := by
  simp only [screened,Finset.mem_filter,openings u (.here _ _) x,
    A.blocked_eq B bounded old fresh same openings]

/-- The screened families at the source agree even if unused table entries
are different elsewhere. Every member of a minimal cut lies in the region
entitled to use the previous-round openings. -/
theorem screened_family {live other : V → Prop} {u : V} {sites base b K : ℕ} {area : Set ℕ}
    (bounded : ∀ g, level g / 3 < sites) (law : A.board.RankLaw (h:=h)) (α : ℕ → ℝ)
    (old fresh : A.board.RankDraw h → Finset V)
    (same : A.board.SameThrough B.board live other (sites*(cutBudget base b K+3)+sites*(b+3)) u)
    (openings : ∀ v, A.board.Near B.board (sites*(cutBudget base b K+3)+sites*(b+3)) u v →
      ∀ x, v ∈ old x ↔ v ∈ fresh x) :
    A.board.cutFamily area live (screened law area live old b (2*K) α) base b K u =
      B.board.cutFamily area other (screened law area other fresh b (2*K) α) base b K u := by
  apply A.board.family_local B.board bounded bounded _ _ (same.restrict (Nat.le_add_right ..))
  intro S _ inside
  have all (g) (hg : g ∈ S) (x) := A.screened_at B (D := 2*K) (area := area) bounded law α old fresh
    (SameThrough.from_near A.board B.board same (inside g hg) le_rfl)
    (fun v hv => openings v (Near.trans A.board B.board (inside g hg) hv)) x
  exact ⟨fun ⟨x,hx⟩ => ⟨x,fun g hg => (all g hg x).1 (hx hg)⟩,
    fun ⟨x,hx⟩ => ⟨x,fun g hg => (all g hg x).2 (hx hg)⟩⟩

end AtLayer
end HirschJournal.Marking.Board
