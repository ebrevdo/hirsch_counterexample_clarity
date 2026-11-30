import HirschJournal.InitialFloor
import HirschJournal.NativeSupport
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform coordinate and support estimates (§6)

The coefficient of the grid logarithm in the support bound depends on the
number of scheduler applications. The fixed local contribution may depend
on the numerical state parameters.
-/

noncomputable section

namespace HirschJournal.SupportCount

/-- The number of bounded words in a nonempty alphabet is bounded by a power
of one plus the alphabet size. -/
theorem word_count {Γ : Type} [Fintype Γ] (h : ℕ) :
    Fintype.card (InitialFloor.Word Γ h) ≤ (Fintype.card Γ + 1) ^ h := by
  induction h with
  | zero =>
    change Fintype.card PUnit ≤ (Fintype.card Γ + 1) ^ 0
    rw [Fintype.card_punit, pow_zero]
  | succ h ih =>
    change Fintype.card (Option (Γ × InitialFloor.Word Γ h)) ≤ _
    rw [Fintype.card_option, Fintype.card_prod, pow_succ']
    calc
      Fintype.card Γ * Fintype.card (InitialFloor.Word Γ h) + 1 ≤
          Fintype.card Γ * (Fintype.card Γ + 1) ^ h + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ ≤ (Fintype.card Γ + 1) * (Fintype.card Γ + 1) ^ h := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _

/-- Any of the initial systems requested after at most `a` signature increases
uses at most the displayed number of coordinates. -/
theorem initial_coordinate_envelope {V G H a h : ℕ} (hV : 1 ≤ V)
    (alphabet : G ≤ (5 * V) ^ a) (depth : H ≤ (2 ^ a - 1) * h) :
    Fintype.card (Fin 3 × InitialFloor.Word (Fin G) H) ≤
      (20 * V) ^ ((a + 1) * ((2 ^ a - 1) * h) + 1) := by
  have base : G + 1 ≤ (20 * V) ^ (a + 1) := by
    calc
      G + 1 ≤ (5 * V) ^ a + 1 := Nat.add_le_add_right alphabet _
      _ ≤ (20 * V) ^ a + 1 := Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) _) _
      _ ≤ (20 * V) * (20 * V) ^ a := by
        have hpos : 1 ≤ (20 * V) ^ a := Nat.one_le_pow _ _ (by omega)
        calc
          _ ≤ 2 * (20 * V) ^ a := by omega
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      _ = (20 * V) ^ (a + 1) := by rw [pow_succ']
  rw [Fintype.card_prod, Fintype.card_fin, pow_succ]
  calc
    _ ≤ 3 * (G + 1) ^ H := Nat.mul_le_mul_left _ (by simpa using word_count (Γ := Fin G) H)
    _ ≤ 3 * ((20 * V) ^ (a + 1)) ^ H := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _)
    _ ≤ (20 * V) ^ ((a + 1) * ((2 ^ a - 1) * h)) * (20 * V) := by
      rw [← pow_mul, mul_comm 3]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ depth)) (by omega)

/-- The coordinate charge added by a single scheduler application is bounded
by a quadratic in a common bound on the three input coordinate counts. -/
theorem application_coordinates {V A physical clk m : ℕ} (hV : 1 ≤ V) (hA : 1 ≤ A)
    (physical_le : physical ≤ A) (clock_le : clk ≤ A) (resource_le : m ≤ A) :
    physical + 2 * (4 * V * m + 1) * clk + 4 * V * (4 * V * m + 1) * m ≤
      (20 * V) ^ 2 * A ^ 2 := by
  have hprod : 1 ≤ V * A := Nat.mul_pos (by omega) (by omega)
  have hb : 4 * V * m + 1 ≤ 5 * V * A := calc
    _ ≤ 4 * V * A + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ resource_le) _
    _ = 4 * (V * A) + 1 := by ring
    _ ≤ 5 * (V * A) := by omega
    _ = _ := by ring
  have square : physical ≤ V ^ 2 * A ^ 2 := calc
    _ ≤ A := physical_le
    _ ≤ A * A := by simpa using Nat.mul_le_mul_right A hA
    _ ≤ V ^ 2 * A ^ 2 := by
      rw [← one_mul (A * A), ← pow_two]
      exact Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hV)
  calc
    _ ≤ physical + 2 * (5 * V * A) * A + 4 * V * (5 * V * A) * A :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) clock_le) _)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) resource_le)
    _ = physical + 10 * V * A ^ 2 + 20 * V ^ 2 * A ^ 2 := by ring
    _ ≤ V ^ 2 * A ^ 2 + 10 * V ^ 2 * A ^ 2 + 20 * V ^ 2 * A ^ 2 := by
      have hsmall : V ≤ V ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right V hV
      have hscaled := Nat.mul_le_mul_right (A ^ 2) (Nat.mul_le_mul_left 10 hsmall)
      exact Nat.add_le_add_right (Nat.add_le_add square hscaled) _
    _ = 31 * (V ^ 2 * A ^ 2) := by ring
    _ ≤ 400 * (V ^ 2 * A ^ 2) := Nat.mul_le_mul_right _ (by decide)
    _ = (20 * V) ^ 2 * A ^ 2 := by ring

/-- Iterating the shared support estimate keeps the coefficient of `h`
independent of the fixed local overhead. -/
theorem support_recurrence (s : ℕ → ℕ) {s₀ A B h : ℕ} (initial : s 0 ≤ s₀)
    (step : ∀ a, s (a + 1) ≤ 5 * s a + (A * h + B)) (a : ℕ) :
    s a ≤ (5 ^ a * a * A) * h + 5 ^ a * (s₀ + a * B) := by
  have iterated (j : ℕ) : s j ≤ 5 ^ j * (s₀ + j * (A * h + B)) := by
    induction j with
    | zero => simpa using initial
    | succ j ih =>
      have hpos : 1 ≤ 5 * 5 ^ j := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      calc
        _ ≤ 5 * s j + (A * h + B) := step j
        _ ≤ (5 * 5 ^ j) * (s₀ + j * (A * h + B)) + (A * h + B) := by
          rw [mul_assoc]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
        _ ≤ (5 * 5 ^ j) * (s₀ + j * (A * h + B)) + (5 * 5 ^ j) * (A * h + B) :=
          Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right (A * h + B) hpos) _
        _ = _ := by rw [pow_succ']; ring
  convert iterated a using 1
  ring

/-- From the bounded label alphabet, `(2V)^s` contributes at most a fixed
constant times `P^(4a/r)` for a support charge of the form `a*h+b`. -/
theorem expansion_power {L V r a b h s : ℕ} (hV : 1 ≤ V) (hL : 0 < L)
    (labels : ((20 * V : ℕ) : ℝ) ≤ (L : ℝ) ^ (4 / (r : ℝ)))
    (charge : s ≤ a * h + b) :
    (((2 * V) ^ s : ℕ) : ℝ) ≤ ((20 * V : ℕ) : ℝ) ^ b *
      (((L ^ h : ℕ) : ℝ) ^ (4 * (a : ℝ) / r)) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have logical : (2 * V) ^ s ≤ (20 * V) ^ (a * h + b) :=
    (Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) charge)
  calc
    _ ≤ (((20 * V) ^ (a * h + b) : ℕ) : ℝ) := by exact_mod_cast logical
    _ = ((20 * V : ℕ) : ℝ) ^ (a * h) * ((20 * V : ℕ) : ℝ) ^ b := by rw [Nat.cast_pow, pow_add]
    _ ≤ ((L : ℝ) ^ (4 / (r : ℝ))) ^ (a * h) * ((20 * V : ℕ) : ℝ) ^ b :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) labels _) (by positivity)
    _ = _ := by
      rw [mul_comm, Nat.cast_pow, ← Real.rpow_natCast ((L : ℝ) ^ (4 / (r : ℝ))),
        ← Real.rpow_natCast (L : ℝ), ← Real.rpow_mul hLpos.le, ← Real.rpow_mul hLpos.le]
      congr 2
      push_cast
      ring

end HirschJournal.SupportCount
