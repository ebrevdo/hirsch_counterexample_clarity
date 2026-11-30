import HirschJournal.ExpansionRows
import HirschJournal.NativeSupport
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Indexing the target rows (§6)

The expanded families retain their indices before redundant inequalities are
removed. The resource family chooses representatives only at positive weights.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace HirschJournal.SupportCount

/-- A clock target chooses a row or cap test, one idle entry, and one class. -/
theorem clock_target_count {ClockRow ClockCoord Module Label : Type} [Fintype ClockRow]
    [Fintype ClockCoord] [Fintype Module] [Fintype Label] [Nonempty Label] (height : Module → ℕ) :
    Fintype.card (Option ClockRow × Option ClockCoord × Classes Label height) ≤
      (Fintype.card ClockRow + 1) * (Fintype.card ClockCoord + 1) *
        (2 * Fintype.card Label * Fintype.card Module) := by
  calc
    _ = (Fintype.card ClockRow + 1) * (Fintype.card ClockCoord + 1) *
        Fintype.card (Classes Label height) := by simp [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (total_class_count height)

/-- A resource target chooses two idle clock entries and one representative
per positive entry of its input row. -/
abbrev ResourceTarget {Row Client : Type} (Clock : Type) (weight : Row → Client → ℝ) (choice : Client → Type) :=
  (row : Row) × ((Option Clock × Option Clock) × ExpansionRows.Choices (weight row) choice)

/-- The resource bound in Table 1, where `s` bounds the number of supported
clients and `V` bounds the number of labels per module. -/
theorem resource_target_count {Row Client Clock Label : Type} [Fintype Row] [Fintype Client]
    [Fintype Clock] [Fintype Label] [Nonempty Label] (weight : Row → Client → ℝ)
    (height : Client → ℕ) {s : ℕ} (hs : ∀ row, Fintype.card {v // 0 < weight row v} ≤ s) :
    Fintype.card (ResourceTarget Clock weight (fun client => LocalClasses Label (height client))) ≤
      Fintype.card Row * (Fintype.card Clock + 1) ^ 2 * (2 * Fintype.card Label) ^ s := by
  have hchoices (row : Row) : Fintype.card (ExpansionRows.Choices (weight row) (fun client => LocalClasses Label (height client))) ≤
      (2 * Fintype.card Label) ^ s := by
    rw [ExpansionRows.choice_count]
    calc
      _ ≤ ∏ _ : {v // 0 < weight row v}, 2 * Fintype.card Label :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun v _ => local_class_count Label (height v.val))
      _ = (2 * Fintype.card Label) ^ Fintype.card {v // 0 < weight row v} := by simp
      _ ≤ _ := Nat.pow_le_pow_right (Nat.mul_pos (by decide) Fintype.card_pos) (hs row)
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Row, (Fintype.card Clock + 1) ^ 2 * (2 * Fintype.card Label) ^ s := by
      apply Finset.sum_le_sum
      intro row _
      simp only [Fintype.card_prod, Fintype.card_option, pow_two]
      exact Nat.mul_le_mul_left _ (hchoices row)
    _ = _ := by simp [mul_assoc]

end HirschJournal.SupportCount
