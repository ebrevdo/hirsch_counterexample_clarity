import HirschJournal.Pins
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Appendix A.4. Survival through the independent structural rounds

A fresh round's retention bound holds for each preceding state under
which the same interior is live. Summing the finite conditional law gives
the power of the one-round bound for the entire sequence.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace HirschJournal.AppendixA2

variable {Draw State : Type} [Fintype Draw]

/-- Follow the successive actual updates, ordered by their round index. -/
def runRounds (step : ℕ → State → Draw → State) (first : ℕ) :
    (n : ℕ) → (Fin n → Draw) → State → State
  | 0, _, initial => initial
  | n+1, draws, initial => runRounds step (first+1) n (fun i => draws i.succ) (step first initial (draws 0))

omit [Fintype Draw] in
theorem runRounds_last (step : ℕ → State → Draw → State) (first n : ℕ)
    (draws : Fin (n+1) → Draw) (initial : State) :
    runRounds step first (n+1) draws initial = step (first+n)
      (runRounds step first n (fun i => draws i.castSucc) initial) (draws (Fin.last n)) := by
  induction n generalizing first initial with
  | zero => rfl
  | succ n ih =>
    rw [runRounds]
    rw [ih (first+1)]
    rw [show runRounds step first (n+1) (fun j => draws j.castSucc) initial =
      runRounds step (first+1) n (fun j => draws j.succ.castSucc)
        (step first initial (draws ((0:Fin (n+1)).castSucc))) from rfl]
    simp only [Fin.castSucc_succ,Fin.castSucc_zero,Fin.succ_last]
    rw [show first+1+n = first+(n+1) by omega]

omit [Fintype Draw] in
theorem runRounds_last_of_eq (step : ℕ → State → Draw → State) (first : ℕ) {n m : ℕ}
    (eq : n+1=m) (draws : Fin m → Draw) (initial : State) :
    runRounds step first m draws initial = step (first+n)
      (runRounds step first n (fun i => draws (Fin.cast eq i.castSucc)) initial)
      (draws (Fin.cast eq (Fin.last n))) := by
  subst m
  exact runRounds_last step first n draws initial

def productProbability (weight : Draw → ℝ) (n : ℕ) (event : (Fin n → Draw) → Prop) : ℝ :=
  ∑ draws : Fin n → Draw, (∏ i, weight (draws i))*Pins.ind event draws

theorem productProbability_nonnegative (weight : Draw → ℝ) (nonnegative : ∀ x, 0 ≤ weight x)
    (n : ℕ) (event : (Fin n → Draw) → Prop) : 0 ≤ productProbability weight n event := by
  unfold productProbability Pins.ind
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (Finset.prod_nonneg (fun i _ => nonnegative (x i))) (by split <;> norm_num)

theorem productProbability_unit (weight : Draw → ℝ) (unit : ∑ x, weight x = 1) (n : ℕ) :
    productProbability weight n (fun _ => True) = 1 := by
  unfold productProbability
  simp only [Pins.ind,ite_true,mul_one]
  rw [← Fintype.prod_sum]
  simp only [unit,Finset.prod_const_one]

private theorem productProbability_split (weight : Draw → ℝ) (n : ℕ)
    (event : (Fin (n+1) → Draw) → Prop) :
    productProbability weight (n+1) event = ∑ first : Draw,
      weight first * productProbability weight n (fun tail => event (Fin.cons first tail)) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Draw)
  unfold productProbability
  calc
    _ = ∑ x : Draw × (Fin n → Draw), (∏ i, weight (e x i))*Pins.ind event (e x) := Equiv.sum_comp e _ |>.symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro head _
      simp only [e,Fin.consEquiv,Equiv.coe_fn_mk,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro tail _
      have eq : Pins.ind event (Fin.cons head tail) = Pins.ind (fun tail => event (Fin.cons head tail)) tail := rfl
      rw [eq,mul_assoc]

/-- Appendix A.4. Combining `n` conditional structural-retention bounds
multiplies the one-round lower bound `p` exactly `n` times. -/
theorem repeated_survival (weight : Draw → ℝ) (nonnegative : ∀ x, 0 ≤ weight x) (unit : ∑ x, weight x = 1)
    (step : ℕ → State → Draw → State) (live : State → Prop) {p : ℝ} (pNonnegative : 0 ≤ p)
    (survive : ∀ i s, live s → p ≤ ∑ x : Draw, weight x*Pins.ind (fun x => live (step i s x)) x)
    (first n : ℕ) (initial : State) (liveInitial : live initial) :
    p^n ≤ productProbability weight n (fun draws => live (runRounds step first n draws initial)) := by
  induction n generalizing first initial with
  | zero =>
    rw [pow_zero]
    have eq : (fun draws : Fin 0 → Draw => live (runRounds step first 0 draws initial)) = (fun _ => True) := by
      funext x
      exact propext ⟨fun _ => trivial,fun _ => liveInitial⟩
    rw [eq,productProbability_unit weight unit]
  | succ n ih =>
    rw [productProbability_split]
    have each (x : Draw) :
        p^n*Pins.ind (fun x => live (step first initial x)) x ≤ productProbability weight n
          (fun tail => live (runRounds step first (n+1) (Fin.cons x tail) initial)) := by
      change p^n*Pins.ind (fun x => live (step first initial x)) x ≤ productProbability weight n
        (fun tail => live (runRounds step (first+1) n (fun i => Fin.cons (α:=fun _ => Draw) x tail i.succ)
          (step first initial (Fin.cons (α:=fun _ => Draw) x tail 0))))
      simp only [Fin.cons_succ,Fin.cons_zero]
      by_cases hx : live (step first initial x)
      · rw [show Pins.ind (fun x => live (step first initial x)) x = 1 from ite_eq_left hx,mul_one]
        exact ih (first+1) _ hx
      · rw [show Pins.ind (fun x => live (step first initial x)) x = 0 from ite_eq_right hx,mul_zero]
        exact productProbability_nonnegative weight nonnegative _ _
    calc
      _ = p^n*p := pow_succ p n
      _ ≤ p^n * ∑ x : Draw, weight x*Pins.ind (fun x => live (step first initial x)) x :=
        mul_le_mul_of_nonneg_left (survive _ _ liveInitial) (pow_nonneg pNonnegative _)
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro x _
        rw [show p^n*(weight x*Pins.ind (fun x => live (step first initial x)) x) =
          weight x*(p^n*Pins.ind (fun x => live (step first initial x)) x) by ring]
        exact mul_le_mul_of_nonneg_left (each x) (nonnegative x)

end HirschJournal.AppendixA2
