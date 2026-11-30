import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Counting whole cells of a folded time interval (Appendix B)

A cell contributes its full crossing cost if both its endpoints lie between
the two objective values. The floor and ceiling include a knot exactly at an
endpoint. The perturbation estimate preserves those weak inequalities.
-/

namespace HirschJournal.FoldedCells

/-- Appendix B, equation for the number of whole cells between two times.
The subdivision is indexed from zero. -/
theorem whole_cells {m : ℕ} (hm : 0 < m) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ((Finset.range m).filter (fun j : ℕ => a ≤ (j : ℝ)/m ∧ ((j+1 : ℕ):ℝ)/m ≤ b)).card =
      ⌊(m:ℝ)*b⌋₊ - ⌈(m:ℝ)*a⌉₊ := by
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  have nonneg : 0 ≤ (m:ℝ)*b := mul_nonneg pos.le (ha.trans hab)
  have upper : ⌊(m:ℝ)*b⌋₊ ≤ m := by
    exact_mod_cast (Nat.floor_le nonneg).trans (mul_le_of_le_one_right pos.le hb)
  have sets : (Finset.range m).filter (fun j : ℕ => a ≤ (j:ℝ)/m ∧ ((j+1:ℕ):ℝ)/m ≤ b) =
      Finset.Ico ⌈(m:ℝ)*a⌉₊ ⌊(m:ℝ)*b⌋₊ := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico,le_div_iff₀ pos,div_le_iff₀ pos]
    have right : j < ⌊(m:ℝ)*b⌋₊ ↔ ((j+1:ℕ):ℝ) ≤ (m:ℝ)*b := Nat.le_floor_iff nonneg
    rw [Nat.ceil_le,right]
    rw [mul_comm a,mul_comm b]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨(right.mpr h.2).trans_le upper,h⟩
  rw [sets,Nat.card_Ico]

/-- Appendix B, choosing the dimension and facet excess. Two partially
covered end cells cost at most a factor three as soon as the gap spans
at least two cell widths. -/
theorem third_of_gap {a b : ℝ} (ha : 0 ≤ a) (span : 2 ≤ b-a) :
    (b-a)/3 ≤ ((⌊b⌋₊-⌈a⌉₊ : ℕ) : ℝ) := by
  have upper := Nat.lt_floor_add_one b
  have lower := Nat.ceil_lt_add_one (a:=a) ha
  have ordered : ⌈a⌉₊ < ⌊b⌋₊ := by exact_mod_cast (show (⌈a⌉₊:ℝ) < (⌊b⌋₊:ℝ) by linarith)
  rw [Nat.cast_sub ordered.le]
  have step : (⌈a⌉₊:ℝ) + 1 ≤ (⌊b⌋₊:ℝ) := by exact_mod_cast ordered
  linarith

/-- Appendix B, perturbing a vertex time. A displacement strictly smaller
than the distance from the old time to every distinct knot preserves the
side information needed for counting complete cells. -/
theorem knot_sides {old new knot γ : ℝ} (movement : |new-old| < γ)
    (gap : old ≠ knot → γ ≤ |old-knot|) :
    (new ≤ knot → old ≤ knot) ∧ (knot ≤ new → knot ≤ old) := by
  have close := abs_lt.mp movement
  constructor
  · intro h
    by_contra! below
    have away := gap below.ne'
    rw [abs_of_pos (sub_pos.mpr below)] at away
    linarith
  · intro h
    by_contra! above
    have away := gap above.ne
    rw [abs_of_neg (sub_neg.mpr above)] at away
    linarith

end HirschJournal.FoldedCells
