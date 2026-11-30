import HirschJournal.GateNeighborhood

/-!
# The recursively evaluated gate reads finitely many slots (Appendix A.5)

Allocate a radius for each new merger and add the radius needed by the
previous rounds. The direction is a shared coin. Reflection reverses slot
directions and leaves the set of vertices in each neighborhood unchanged.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} {slots : ℕ}

/-- Reflect a slot while preserving its index in the candidate list. -/
def reflectSlot : TestSlot slots → TestSlot slots
  | .inl d => .inl (!d)
  | .inr (d,k) => .inr (!d,k)

theorem reflect_slot (G : Board V slots) {N : ℕ} (bound : ∀ v, G.layer v < 3*N) (u a) :
    (G.reflect bound).testSlot u a = G.testSlot u (reflectSlot a) := by
  rcases a with d|⟨d,k⟩ <;> rfl

theorem near_of_reflect (G H : Board V slots) {N : ℕ}
    (gb : ∀ v, G.layer v < 3*N) (hb : ∀ v, H.layer v < 3*N) {r : ℕ} {u v : V}
    (near : (G.reflect gb).Near (H.reflect hb) r u v) : G.Near H r u v := by
  induction near with
  | here => exact .here _ _
  | @step r u v z a edge _ ih =>
    exact .step (s := reflectSlot a) (by simpa only [reflect_slot] using edge) ih

/-- Radius of the inputs to stage `i`; it is independent of all term widths. -/
def historyRoom (sites K : ℕ) (β : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => roundRoom sites (β i+3) K + historyRoom sites K β i

namespace AtLayer

variable {level : V → ℕ} (A B : AtLayer level slots) {sites : ℕ} (bound : ∀ v, level v < 3*sites)

abbrev reversed (A : AtLayer level slots) : AtLayer (fun v => 3*sites-1-level v) slots where
  raw := A.board.reflect bound
  prescribed _ := rfl

include bound in
private theorem reverse_bounded (u : V) : (3*sites-1-level u)/3 < sites := by have := bound u; omega

theorem same_reversed {live other : V → Prop} {r : ℕ} {u : V} (same : A.board.SameThrough B.board live other r u) :
    (A.reversed bound).board.SameThrough (B.reversed bound).board live other r u := by
  intro v near
  have actual := same v (near_of_reflect A.board B.board bound bound near)
  exact ⟨rfl,fun a => by
    change (A.board.reflect bound).testSlot v a = (B.board.reflect bound).testSlot v a
    rw [reflect_slot,reflect_slot,actual.slot],actual.alive⟩

variable [Fintype V] {h : ℕ}

theorem mirror_same :
    A.board.mirrorDraw (h := h) bound = B.board.mirrorDraw (h := h) bound := by
  apply Equiv.ext
  intro x; funext i
  cases i with
  | inl v => rfl
  | inr j =>
    change x (.inr ((A.board.mirrorSites bound).symm j)) = x (.inr ((B.board.mirrorSites bound).symm j))
    exact congrArg (fun z : A.board.Site => x (.inr z)) (Subtype.ext rfl)

theorem advance_direction (G : Board V slots) {count : ℕ} (bounds : ∀ v, G.layer v < 3*count)
    (early late : G.RankLaw (h:=h)) (earlyM lateM : (G.reflect bounds).RankLaw (h:=h)) (f : GateFrame (h:=h) G)
    (area : V → Set ℕ) (b K : ℕ) (α : ℕ → ℝ) (t : ℝ) (bits : Option V → Bool) (pick : CutSelector V slots) :
    (G.advance bounds early late earlyM lateM f area b K α t bits pick).direction = bits none := by
  unfold advance
  split <;> rfl

include bound in
theorem advance_local {b K : ℕ} {u : V} (area : V → Set ℕ)
    (early late : A.board.RankLaw (h:=h)) (earlyM lateM : (A.board.reflect bound).RankLaw (h:=h))
    (α : ℕ → ℝ) (t : ℝ) (f : GateFrame (h:=h) A.board) (g : GateFrame (h:=h) B.board)
    (bits : Option V → Bool) (dir : f.direction = g.direction)
    (same : A.board.SameThrough B.board f.live g.live (roundRoom sites b K) u)
    (opened : ∀ v, A.board.Near B.board (roundRoom sites b K) u v → ∀ x, v ∈ f.opened x ↔ v ∈ g.opened x) :
    let X := A.board.advance bound early late earlyM lateM f area b K α t bits lexCutSelector
    let Y := B.board.advance bound early late earlyM lateM g area b K α t bits lexCutSelector
    (X.live u ↔ Y.live u) ∧ ∀ x, u ∈ X.opened x ↔ u ∈ Y.opened x := by
  dsimp only
  by_cases west : f.direction = false
  · have westB := dir ▸ west
    simp only [advance,west,westB,ite_true]
    exact A.west_round B (fun v => by have := bound v; omega) area early late α t f.opened g.opened bits same opened
  · have eastB := dir ▸ west
    simp only [advance,ite_eq_right west,ite_eq_right eastB]
    rw [← A.mirror_same B bound]
    let rev := A.board.mirrorDraw (h := h) bound
    have eq := (A.reversed bound).west_round (B.reversed bound) (reverse_bounded bound)
      (fun v => mirrorArea sites (area v)) earlyM lateM α t (f.opened ∘ rev.symm)
      (g.opened ∘ rev.symm) (reflectCoin bits) (A.same_reversed B bound same)
      (fun v hv x => opened v (near_of_reflect A.board B.board bound bound hv) (rev.symm x))
    exact ⟨eq.1,fun x => eq.2 (rev x)⟩

variable (grid : RankGrid h) {p : ℝ} (positive : 0 < p) (le : p ≤ 1)
  (cuts : ∀ r ≤ h, 0 < grid.below r) (a K : ℕ) (β : ℕ → ℕ) (α : ℕ → ℕ → ℝ)
  (t : ℕ → ℝ) (bits : Fin h → Option V → Bool)

theorem evaluate_direction (i : ℕ) (hi : i < h) :
    (A.board.evaluate grid positive le cuts bound a K β α t lexCutSelector bits i hi).direction =
    (B.board.evaluate grid positive le cuts bound a K β α t lexCutSelector bits i hi).direction := by
  cases i with
  | zero => rfl
  | succ i => simp only [evaluate,advance_direction]

theorem evaluate_local {i : ℕ} (hi : i < h) {u : V}
    (shape : A.board.SameThrough B.board (fun _ => True) (fun _ => True) (historyRoom sites K β i) u) :
    let X := A.board.evaluate grid positive le cuts bound a K β α t lexCutSelector bits i hi
    let Y := B.board.evaluate grid positive le cuts bound a K β α t lexCutSelector bits i hi
    (X.live u ↔ Y.live u) ∧ ∀ x, u ∈ X.opened x ↔ u ∈ Y.opened x := by
  induction i generalizing u with
  | zero => exact ⟨Iff.rfl,fun _ => Iff.rfl⟩
  | succ i ih =>
    let r := roundRoom sites (β i+3) K
    let ok : i < h := Nat.lt_of_succ_lt hi
    have prior {v : V} (near : A.board.Near B.board r u v) :=
      ih ok (SameThrough.from_near A.board B.board shape near le_rfl)
    simp only [evaluate]
    apply A.advance_local B bound _ _ _ _ _ _ _ _ _ _ (A.evaluate_direction B bound grid positive le cuts a K β α t bits i ok)
    · intro v seen
      have original := shape v (Near.widen A.board B.board seen (Nat.le_add_right r _))
      exact ⟨original.layer,original.slot,(prior seen).1⟩
    · intro v seen; exact (prior seen).2

end AtLayer
end HirschJournal.Marking.Board
