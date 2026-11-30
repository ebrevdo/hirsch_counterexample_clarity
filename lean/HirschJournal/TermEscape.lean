import HirschJournal.TermMoves

/-!
# Expanding a certified escape (Appendix A.5)

Every compressed move contributes at most one new turn: its physical steps
all have its direction. A mark on any of those steps charges an old open
key. Consequently the path guaranteed by the final test encounters marks
only at its starting site.
-/

noncomputable section
open scoped BigOperators

namespace HirschJournal.NativeStates.TermLegs.Representation

open HirschJournal.Marking

variable {n slots : ℕ} {V : Type} {G : Board V slots} {micro : ℕ → Prop}
  [DecidablePred micro] {keep : Bool → Node n → Bool} (R : Representation micro G keep)

/-- The last displayed vertex is a temporary shore or an actual blank leaf.
Every genuine leaf entering a temporary shore was already checked on its leg. -/
theorem terminal {u : V} (endpt : G.leaf u) {live : V → Prop}
    {keys : Finset V} {home : Node n → ℕ} {site : ℕ} :
    Continuation (fun v => R.Marked live keys v → home v = site) (R.display u) [] := by
  have hb := R.basic u true
  change G.basic u true = none at endpt
  rw [endpt,Option.map_none] at hb
  cases src : R.display u with
  | shore j d => rfl
  | real a =>
    rw [src,basicTip] at hb
    by_cases hm : micro a.layer
    · simp [hm] at hb
    · rw [ite_eq_right hm] at hb
      obtain ⟨j,t⟩ := a
      cases t with
      | leaf j => exact .leaf j (fun h => False.elim (hm h.1))
      | fork h l r => simp [child] at hb

/-- Expand a whole walk from its last move backwards. The number of turns
in its physical direction word is bounded by the number of compressed moves. -/
theorem expand_walk {area : Set ℕ} {u last : V} {moves : List (Step V)}
    (walk : G.Walk area u moves last) (endpt : G.leaf last)
    {home : Node n → ℕ} (located : R.KeysAtSite home)
    {live : V → Prop} {keys : Finset V} (site : ℕ)
    (avoids : ∀ g ∈ G.charges live moves, g ∈ keys → G.site g = site) :
    ∃ word, turns word ≤ moves.length ∧
      Continuation (fun v => R.Marked live keys v → home v = site) (R.display u) word := by
  induction walk with
  | stop u => exact ⟨[],Nat.zero_le _,R.terminal endpt⟩
  | @next m rest last _ ok _ ih =>
    obtain ⟨word,bound,cont⟩ := ih endpt (fun g member hg =>
      avoids g (List.mem_filterMap.mpr (by
        obtain ⟨t,ht,hg⟩ := List.mem_filterMap.mp member
        exact ⟨t,List.mem_cons_of_mem m ht,hg⟩)) hg)
    obtain ⟨k,part⟩ := R.expand_move ok located site (fun g hg ch =>
      avoids g (List.mem_filterMap.mpr ⟨m,List.mem_cons_self, ch⟩) hg) cont
    refine ⟨_,?_,part⟩
    have step := turns_append_le (List.replicate k m.direction) word
    rw [straight_turns_zero] at step
    simp only [List.length_cons]
    omega

/-- Counting all moves by source site gives their exact number. -/
theorem count_moves (G : Board V slots) (sites : Finset ℕ) (whole : ∀ u, G.site u ∈ sites)
    (moves : List (Step V)) : ∑ s ∈ sites, G.cost s moves = moves.length := by
  induction moves with
  | nil => simp [Board.cost]
  | cons m rest ih =>
    have split (s : ℕ) : G.cost s (m :: rest) =
        G.cost s rest + if s = G.site m.source then 1 else 0 := by
      by_cases h : s = G.site m.source <;> simp [Board.cost,h,eq_comm]
    simp_rw [split,Finset.sum_add_distrib]
    rw [ih,Finset.sum_ite_eq' sites (G.site m.source)]
    simp [whole]

/-- The final-key test on the actual term gives a physical continuation
with at most the manuscript's per-site turn charge. -/
theorem from_final_key {area : Set ℕ} (whole : ∀ u, G.site u ∈ area)
    (sites : Finset ℕ) (enumerated : ∀ u, G.site u ∈ sites)
    {home : Node n → ℕ} (located : R.KeysAtSite home)
    {live : V → Prop} {old : Finset V} {d : Bool} {E : ℕ} {g : V}
    (opened : g ∈ G.finalOpen area live old d E) :
    ∃ word, turns word ≤ sites.card * (E+3) ∧
      Continuation (fun v => R.Marked live (G.finalOpen area live old d E) v →
        home v = G.site g) (R.display g) word := by
  classical
  obtain ⟨last,moves,walk,leaf,cost,miss⟩ := G.final_escape whole opened
  obtain ⟨word,bound,path⟩ := R.expand_walk (keys := G.finalOpen area live old d E) walk leaf located (G.site g)
    (fun k hk h => miss k hk (Finset.mem_filter.mp h).1)
  refine ⟨word,bound.trans ?_,path⟩
  rw [← count_moves G sites enumerated moves]
  calc
    _ ≤ ∑ _s ∈ sites, (E+3) := Finset.sum_le_sum (fun s _ => cost s)
    _ = _ := by simp

end HirschJournal.NativeStates.TermLegs.Representation
