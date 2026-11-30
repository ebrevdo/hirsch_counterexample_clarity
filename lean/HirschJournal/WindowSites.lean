import HirschJournal.TermBoard
import HirschJournal.BlankEscape

/-!
# The three layers of a physical site (Appendix A.5)

Each child interval has two blank ends and at least one intervening layer.
The contracted layer of a physical term is its site's west, middle, or
east layer, according to its position in this interval.
-/

noncomputable section
open Classical

namespace HirschJournal.NativeStates.TermLegs

variable {n L : ℕ} (w : Block n L)

/-- Consecutive physical intervals for the numbered children of a block. -/
structure Boundaries where
  edge : ℕ → ℕ
  first : edge 0 = w.lower
  last : edge L = w.upper+1
  width : ∀ s < L, edge s + 3 ≤ edge (s+1)
  owner : ∀ i, w.contains i → edge (w.child i).val ≤ i ∧ i < edge ((w.child i).val+1)
  ends : ∀ i, w.contains i → (w.blank i ↔ i = edge (w.child i).val ∨ i+1 = edge ((w.child i).val+1))

namespace Boundaries

variable {w} (B : Boundaries w)

def micro (w : Block n L) (j : ℕ) : Prop := w.contains j ∧ ¬w.blank j

def level (j : ℕ) : ℕ :=
  let s := (w.child j).val
  3*s + if j = B.edge s then 0 else if j+1 = B.edge (s+1) then 2 else 1

theorem edge_mono {a b : ℕ} (h : a ≤ b) (hb : b ≤ L) : B.edge a ≤ B.edge b := by
  induction b with
  | zero => have eq : a = 0 := by omega
            rw [eq]
  | succ b ih =>
    by_cases he : a = b+1
    · rw [he]
    · have := ih (by omega) (by omega)
      have := B.width b (by omega)
      omega

theorem level_interior {i : ℕ} (hi : w.contains i) : micro w i ↔ B.level i % 3 = 1 := by
  simp only [micro,hi,true_and,B.ends i hi,level]
  split_ifs <;> omega

theorem level_site (i : ℕ) : B.level i / 3 = (w.child i).val := by
  simp only [level]
  split_ifs <;> omega

theorem neighbors {j : ℕ} (h0 : w.contains j) (h1 : w.contains (j+1)) :
    B.level (j+1) = B.level j + (if micro w j ∧ micro w (j+1) then 0 else 1) := by
  let a := (w.child j).val
  let b := (w.child (j+1)).val
  have ha : a < L := (w.child j).isLt
  have hb : b < L := (w.child (j+1)).isLt
  have hja : B.edge a ≤ j ∧ j < B.edge (a+1) := B.owner j h0
  have hjb : B.edge b ≤ j+1 ∧ j+1 < B.edge (b+1) := B.owner (j+1) h1
  have wa := B.width a ha
  have wb := B.width b hb
  have order : a ≤ b := by
    by_contra! hl
    have := B.edge_mono (show b+1 ≤ a by omega) ha.le
    omega
  have near : b ≤ a+1 := by
    by_contra! hl
    have wnext := B.width (a+1) (by omega)
    have := B.edge_mono (show a+1+1 ≤ b by omega) hb.le
    omega
  simp only [level,micro,h0,h1,true_and,B.ends j h0,B.ends (j+1) h1]
  change 3*b + (if j+1 = B.edge b then 0 else if j+1+1 = B.edge (b+1) then 2 else 1) =
    (3*a + (if j = B.edge a then 0 else if j+1 = B.edge (a+1) then 2 else 1)) +
      if ¬(j = B.edge a ∨ j+1 = B.edge (a+1)) ∧ ¬(j+1 = B.edge b ∨ j+1+1 = B.edge (b+1)) then 0 else 1
  rcases Nat.eq_or_lt_of_le order with eq | neq
  · rw [← eq] at hjb wb ⊢
    split_ifs <;> omega
  · have eq : b = a+1 := by omega
    rw [eq] at hjb wb ⊢
    split_ifs <;> omega

/-- The actual contraction data of this block. -/
def panel : Panel (micro w) where
  lower := w.lower
  upper := w.upper
  level := B.level
  interior := fun _ lo hi => B.level_interior ⟨lo,hi⟩
  next := fun _ lo hi => B.neighbors ⟨lo,by omega⟩ ⟨by omega,hi⟩

/-- Cropping at the enclosing boundaries keeps every genuine subterm in range. -/
theorem cut_fits {i : ℕ} (t : Term n i) (contains : w.contains i) :
    B.panel.Fits (t.cut w.lower w.upper) := by
  induction t with
  | leaf j =>
    intro v hv
    simp only [Term.cut,pool,Finset.mem_insert,Finset.mem_singleton,Tip.real.injEq,
      reduceCtorEq,or_false] at hv
    subst v; exact contains
  | @fork j h l r il ir =>
    by_cases mid : w.lower < j+1 ∧ j+1 < w.upper
    · simp only [Term.cut,ite_eq_left mid]
      intro v hv
      simp only [pool,Finset.mem_insert,Tip.real.injEq,Finset.mem_union] at hv
      rcases hv with rfl | ml | mr
      · exact contains
      · exact il ⟨by omega,by omega⟩ v ml
      · exact ir ⟨by omega,by omega⟩ v mr
    · intro v hv
      simp only [Term.cut,ite_eq_right mid,pool,Finset.mem_insert,Finset.mem_singleton,Tip.real.injEq,
        reduceCtorEq,or_false] at hv
      subst v; exact contains

/-- Every physical layer reached along a directional spine is on the
appropriate side of its first layer. -/
theorem spine_side (d : Bool) {i : ℕ} (t : Term n i) {v : Node n}
    (onSpine : v ∈ Representation.spine d t) : if d then i ≤ v.layer else v.layer ≤ i := by
  induction t with
  | leaf j =>
    simp only [Representation.spine,List.mem_singleton] at onSpine
    subst v; cases d <;> exact le_rfl
  | @fork j h l r il ir =>
    cases d <;> simp only [Representation.spine,Bool.false_eq_true,ite_false,ite_true,List.mem_cons] at onSpine ⊢
    · rcases onSpine with rfl|h
      · exact le_rfl
      · exact (il h).trans (Nat.le_succ _)
    · rcases onSpine with rfl|h
      · exact le_rfl
      · exact (Nat.le_succ _).trans (ir h)

include B in
/-- Outward spines from either blank end meet micro terms only in other sites. -/
theorem foreign_spine {i : ℕ} (t : Term n i) (inside : w.contains i) (blank : w.blank i) :
    ∃ d, ∀ v ∈ Representation.spine d t, micro w v.layer → w.child v.layer ≠ w.child i := by
  rcases (B.ends i inside).1 blank with west | east
  · refine ⟨false,fun v hv hm eq => ?_⟩
    have side : v.layer ≤ i := spine_side false t hv
    have left := (B.owner v.layer hm.1).1
    rw [eq,← west] at left
    exact hm.2 ((B.ends v.layer hm.1).2 (Or.inl (by rw [eq,← west]; omega)))
  · refine ⟨true,fun v hv hm eq => ?_⟩
    have side : i ≤ v.layer := spine_side true t hv
    have right := (B.owner v.layer hm.1).2
    rw [eq,← east] at right
    exact hm.2 ((B.ends v.layer hm.1).2 (Or.inr (by rw [eq,← east]; omega)))

end Boundaries
end HirschJournal.NativeStates.TermLegs
