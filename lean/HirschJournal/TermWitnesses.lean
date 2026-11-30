import HirschJournal.TermBoard
import HirschJournal.WitnessLists

/-!
# The greedy witness lists on actual terms (Appendix A.5)

The same structural law applies to every term. In one direction the
decision at a term uses the scan already finished on the rest of its leg.
The fixed slots therefore suffice at every width.
-/

noncomputable section
open Classical

namespace HirschJournal.NativeStates.TermLegs

open HirschJournal.AppendixA2
open HirschJournal.AppendixA5.WitnessLists

variable {n : ℕ} (micro : ℕ → Prop) [DecidablePred micro]
  {ι : Type} [Fintype ι] {State : ι → Type} [∀ i, Fintype (State i)]
  (law : Pins ι State) (alive : Node n → Pins.Draw State → Prop) (ε : ℝ)

/-- Scan a leg from the shore towards its source. -/
def greedy (leg : List (Node n)) : List (Node n) := scan law alive ε leg.reverse []

private theorem scan_append (xs ys kept : List (Node n)) :
    scan law alive ε (xs++ys) kept = scan law alive ε ys (scan law alive ε xs kept) := by
  induction xs generalizing kept with
  | nil => rfl
  | cons v xs ih => exact ih (add law alive ε kept v)

theorem greedy_cons (v : Node n) (rest : List (Node n)) :
    greedy law alive ε (v :: rest) = add law alive ε (greedy law alive ε rest) v := by
  simp only [greedy,List.reverse_cons,scan_append,scan]

/-- Retention uses only the gain over the strict descendants already
retained along the same ray. -/
def retained (d : Bool) (a : Node n) : Bool :=
  decide (ε < law.prob (gain alive (greedy law alive ε (straight micro d a.term).visited.tail) a))

theorem witnesses_eq_scan (d : Bool) {j : ℕ} (t : Term n j) :
    witnesses micro (retained micro law alive ε) d ⟨j,t⟩ =
      greedy law alive ε (straight micro d t).visited := by
  change List.filter _ _ = _
  induction t with
  | leaf j =>
    by_cases hm : micro j
    · simp only [straight,hm,ite_true,greedy_cons]
      simp [List.filter_cons,retained,straight,hm,add,greedy,scan]
    · simp [straight,hm,greedy,scan]
  | @fork j inside l r il ir =>
    by_cases hm : micro (j+1)
    · cases d
      · simp only [straight,hm,ite_true,Bool.false_eq_true,ite_false,greedy_cons,List.filter_cons,il]
        simp [retained,straight,hm,add]
      · simp only [straight,hm,ite_true,greedy_cons,List.filter_cons,ir]
        simp [retained,straight,hm,add]
    · simp [straight,hm,greedy,scan]

/-- The manuscript's uniform slot bound holds for every physical source. -/
theorem retained_slots {slots : ℕ} (positive : 0 < ε) (room : 1 ≤ ε*(slots : ℝ))
    (v : Tip n) (d : Bool) :
    (entries (micro := micro) (retained micro law alive ε) d v).length ≤ slots := by
  cases v with
  | shore j f => exact Nat.zero_le _
  | real a =>
    obtain ⟨j,t⟩ := a
    change (witnesses micro _ d ⟨j,t⟩).length ≤ slots
    rw [witnesses_eq_scan]
    have bound := scan_bound law alive ε (straight micro d t).visited.reverse
    exact_mod_cast ((mul_le_mul_iff_right₀ positive).mp (bound.trans room))

/-- If a term survives, its directional list misses every survivor with
probability at most the one-entry omission allowance. -/
theorem missed_witness (nonneg : 0 ≤ ε) {a : Node n} (inside : micro a.layer) (d : Bool) :
    law.prob (gain alive (witnesses micro (retained micro law alive ε) d a) a) ≤ ε := by
  obtain ⟨j,t⟩ := a
  rw [witnesses_eq_scan]
  apply scan_omission law alive nonneg
  rw [List.mem_reverse]
  cases t <;> simp_all [straight]

end HirschJournal.NativeStates.TermLegs
