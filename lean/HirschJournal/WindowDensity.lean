import HirschJournal.WindowExperiment

/-!
# Appendix A.5. Mark density after witness selection

Three quarters of the depths are good. Each of them has structural
survival probability at least σ. The two unflagged directions cost at
most ε each under the whole shared law. The final rank test contributes
its two-key conditional lower bound on the remaining samples.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.AppendixA2.WindowExperiment

open HirschJournal.GateParameters HirschJournal.NativeStates

def σ (C : ℕ) : ℝ := (1/2)^((cutSize C+2)*rounds C)
def ε (C : ℕ) : ℝ := σ C / 8

theorem sigma_pos (C : ℕ) : 0 < σ C := by unfold σ; positivity
theorem epsilon_pos (C : ℕ) : 0 < ε C := by unfold ε; exact div_pos (sigma_pos C) (by norm_num)

variable {cap h : ℕ} {V Site : Type} [Fintype V] [Fintype Site]
  (positive : 0 < cap) (rankLaw : Pins (V ⊕ Site) (RankGrid.Coordinate V Site h))

/-- The explicit uniform sample gives at least three quarters of the
conditional survival lower bound when at least 3*cap depths are good. -/
theorem good_survival (good : Fin (4*cap) → Prop) (live : Fin (4*cap) → Structural h V → Prop)
    (count : 3*cap ≤ (Finset.univ.filter good).card) {survival : ℝ}
    (nonnegative : 0 ≤ survival)
    (survive : ∀ d, good d → survival ≤ productProbability fair.mass h (live d)) :
    3*survival/4 ≤ (pins positive rankLaw).prob (fun x => good (depth x) ∧ live (depth x) (history x)) := by
  rw [structural_probability positive rankLaw (fun d bits => good d ∧ live d bits)]
  let u : ℝ := ((4*cap : ℕ) : ℝ)⁻¹
  have un : 0 ≤ u := inv_nonneg.mpr (Nat.cast_nonneg _)
  have each (d : Fin (4*cap)) : (if good d then u*survival else 0) ≤
      u * productProbability fair.mass h (fun bits => good d ∧ live d bits) := by
    by_cases yes : good d
    · simp only [yes,true_and,ite_true]
      exact mul_le_mul_of_nonneg_left (survive d yes) un
    · rw [ite_eq_right yes]
      exact mul_nonneg un (productProbability_nonnegative fair.mass fair.mass_nonnegative _ _)
  have summed := Finset.sum_le_sum (s:=Finset.univ) (fun d _ => each d)
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at summed
  have countReal : 3*(cap:ℝ) ≤ ((Finset.univ.filter good).card : ℝ) := by exact_mod_cast count
  have estimate := mul_le_mul_of_nonneg_right countReal (mul_nonneg un nonnegative)
  have uUnit : ((4*cap : ℕ):ℝ)*u = 1 :=
    mul_inv_cancel₀ (by positivity : ((4*cap : ℕ):ℝ) ≠ 0)
  have simpl : 3*(cap:ℝ)*(u*survival) = 3*survival/4 := by
    calc
      _ = 3/4 * ((((4*cap : ℕ):ℝ)*u)*survival) := by
        simp only [Nat.cast_mul,Nat.cast_ofNat]
        ring
      _ = _ := by rw [uUnit,one_mul]; ring
  rw [simpl] at estimate
  exact estimate.trans summed

/-- Subtract the two unconditional failures of the directional lists
from the event on which a good depth survived. -/
theorem subtract_omissions (good : Fin (4*cap) → Prop)
    (live : Fin (4*cap) → Structural h V → Prop) (flag : Bool → Fin (4*cap) → Structural h V → Prop)
    (C : ℕ)
    (survives : 3*σ C/4 ≤ (pins positive rankLaw).prob (fun x => good (depth x) ∧ live (depth x) (history x)))
    (omission : ∀ dir, (pins positive rankLaw).prob (fun x =>
      live (depth x) (history x) ∧ ¬ flag dir (depth x) (history x)) ≤ ε C) :
    σ C / 2 ≤ (pins positive rankLaw).prob (fun x => good (depth x) ∧
      flag false (depth x) (history x) ∧ flag true (depth x) (history x)) := by
  let law := pins positive rankLaw
  let A := fun x : Outcome cap h V Site => good (depth x) ∧ live (depth x) (history x)
  let F := fun x : Outcome cap h V Site => good (depth x) ∧
    flag false (depth x) (history x) ∧ flag true (depth x) (history x)
  let miss := fun dir (x : Outcome cap h V Site) => live (depth x) (history x) ∧ ¬ flag dir (depth x) (history x)
  have pointwise (x : Outcome cap h V Site) :
      Pins.ind A x ≤ Pins.ind F x + Pins.ind (miss false) x + Pins.ind (miss true) x := by
    by_cases hg : good (depth x) <;> by_cases hl : live (depth x) (history x) <;>
      by_cases hw : flag false (depth x) (history x) <;> by_cases he : flag true (depth x) (history x) <;>
      norm_num [Pins.ind,A,F,miss,hg,hl,hw,he]
  have sum := law.mean_mono pointwise
  simp only [Pins.mean,mul_add,Finset.sum_add_distrib] at sum
  change law.prob A ≤ law.prob F + law.prob (miss false) + law.prob (miss true) at sum
  change 3*σ C/4 ≤ law.prob A at survives
  change σ C / 2 ≤ law.prob F
  have west := omission false
  have east := omission true
  change law.prob (miss false) ≤ ε C at west
  change law.prob (miss true) ≤ ε C at east
  unfold ε at west east
  linarith

/-- An event specified by depth and structure can be multiplied by a
pointwise lower bound for the remaining rank experiment. -/
theorem multiply_rank_success (event : Fin (4*cap) → Structural h V → Prop)
    (marks : Outcome cap h V Site → Prop) (success : Fin (4*cap) → Structural h V → Ranks h V Site → Prop)
    {lower : ℝ}
    (ranksPass : ∀ d bits, event d bits → lower ≤ rankLaw.prob (success d bits))
    (marksIf : ∀ d bits r, event d bits → success d bits r → marks (sampleEquiv.symm (d,bits,r))) :
    lower * (pins positive rankLaw).prob (fun x => event (depth x) (history x)) ≤
      (pins positive rankLaw).prob marks := by
  rw [structural_probability,probability_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [structuralProbability_eq_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro bits _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => fair.mass_nonnegative (bits i))
  by_cases hs : event d bits
  · rw [show Pins.ind (event d) bits = 1 from ite_eq_left hs,mul_one]
    exact (ranksPass d bits hs).trans (rankLaw.prob_mono fun r hr => marksIf d bits r hs hr)
  · rw [show Pins.ind (event d) bits = 0 from ite_eq_right hs,mul_zero]
    exact rankLaw.prob_nonnegative _

/-- The two verified gates, good-depth count and greedy omissions give the
actual term-mark probability required by WindowMarking. -/
theorem mark_density (C B : ℕ) (Cpos : 0 < C) (large : 2 ≤ B) (small : (B:ℝ)⁻¹ ≤ σ C/8)
    (good : Fin (4*cap) → Prop) (live : Fin (4*cap) → Structural h V → Prop)
    (flag : Bool → Fin (4*cap) → Structural h V → Prop)
    (marks : Outcome cap h V Site → Prop) (success : Fin (4*cap) → Structural h V → Ranks h V Site → Prop)
    (count : 3*cap ≤ (Finset.univ.filter good).card)
    (survive : ∀ d, good d → σ C ≤ productProbability fair.mass h (live d))
    (omission : ∀ dir, (pins positive rankLaw).prob (fun x =>
      live (depth x) (history x) ∧ ¬ flag dir (depth x) (history x)) ≤ ε C)
    (ranksPass : ∀ d bits, good d → flag false d bits → flag true d bits →
      (((q C B : ℕ):ℝ)⁻¹)^4 * target (C:=C) (B:ℝ)⁻¹ 0/4 ≤ rankLaw.prob (success d bits))
    (marksIf : ∀ d bits r, good d → flag false d bits → flag true d bits →
      success d bits r → marks (sampleEquiv.symm (d,bits,r))) :
    (((q C B : ℕ):ℝ)⁻¹)^5 ≤ (finiteLaw positive rankLaw).mass (Finset.univ.filter marks) := by
  let Q := (((q C B : ℕ):ℝ)⁻¹)
  let t := target (C:=C) (B:ℝ)⁻¹ 0
  let lower := Q^4*t/4
  let F := fun d bits => good d ∧ flag false d bits ∧ flag true d bits
  let law := pins positive rankLaw
  have zp : 0 < (B:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (Nat.zero_lt_two.trans_le large))
  have zl : (B:ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (inv_pos.mp zp)).mpr (by exact_mod_cast ((by norm_num : 1 ≤ 2).trans large))
  have surv := good_survival positive rankLaw good live count (sigma_pos C).le survive
  have flags := subtract_omissions positive rankLaw good live flag C surv omission
  have combine := multiply_rank_success positive rankLaw F marks success
    (fun d bits hit => ranksPass d bits hit.1 hit.2.1 hit.2.2)
    (fun d bits r hit passed => marksIf d bits r hit.1 hit.2.1 hit.2.2 passed)
  have quantitative := GateParameters.mark_density C Cpos zp.le zl small
  have qEq : Q = ((B:ℝ)⁻¹)^qExponent C := by simp [Q,q,inv_pow]
  rw [← qEq] at quantitative
  rw [finiteLaw_mass]
  calc
    Q^5 ≤ σ C*Q^4*t/8 := quantitative
    _ = lower*(σ C/2) := by unfold lower; ring
    _ ≤ lower * law.prob (fun x => F (depth x) (history x)) :=
      mul_le_mul_of_nonneg_left flags (div_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg zp.le _)) (by norm_num))
    _ ≤ _ := combine

/-- This base works in all mergers and in the final q⁻⁵ comparison. -/
theorem choose_marking_base (C : ℕ) (lower : ℝ) :
    ∃ B : ℕ, 2 ≤ B ∧ (∃ exponent : ℕ, B = 2^exponent) ∧ lower < (B:ℝ) ∧
      (B:ℝ)⁻¹ ≤ σ C/8 ∧ ∀ i < rounds C, (B:ℝ)⁻¹ * roundCoefficient C i ≤ 1/32 := by
  obtain ⟨B,large,power,big,scale⟩ := choose_merger_base C (max lower (8/σ C))
  have bp : 0 < (B:ℝ) := by exact_mod_cast (Nat.zero_lt_two.trans_le large)
  have sp := sigma_pos C
  have beyond : 8 < (B:ℝ)*σ C := (div_lt_iff₀ sp).mp ((le_max_right ..).trans_lt big)
  have small : (B:ℝ)⁻¹ ≤ σ C/8 := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ bp (by norm_num : (0:ℝ) < 8)).mpr
    simpa only [one_mul,mul_comm (σ C)] using beyond.le
  exact ⟨B,large,power,(le_max_left ..).trans_lt big,small,scale⟩

/-- The accuracy construction can use the same power of two as the
marking experiment, with any prescribed lower bound on its base. -/
theorem choose_marking_parameters (C : ℕ) (Cpos : 0 < C) (lower : ℝ) :
    ∃ B w : ℕ, 2 ≤ B ∧ (∃ exponent : ℕ, B = 2^exponent) ∧
      q C B = 2^w ∧ max 4 (2*C) ≤ w ∧ lower < (B:ℝ) ∧
      (B:ℝ)⁻¹ ≤ σ C/8 ∧ ∀ i < rounds C, (B:ℝ)⁻¹ * roundCoefficient C i ≤ 1/32 := by
  let m := max 4 (2*C)
  obtain ⟨B,large,⟨e,power⟩,big,small,scale⟩ := choose_marking_base C (max lower ((2^m : ℕ):ℝ))
  have ahead : 2^m < (2^e : ℕ) := by
    have br := (le_max_right lower ((2^m : ℕ):ℝ)).trans_lt big
    rw [power] at br
    exact_mod_cast br
  have em : m ≤ e := by
    by_contra h
    exact ahead.not_ge (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_of_lt (Nat.lt_of_not_ge h)))
  have exponent : 1 ≤ qExponent C := by
    apply Nat.succ_le_of_lt
    unfold qExponent rounds divisor
    positivity
  refine ⟨B,e*qExponent C,large,⟨e,power⟩,?_,?_,(le_max_left ..).trans_lt big,small,scale⟩
  · rw [q,power,pow_mul]
  · exact em.trans ((Nat.mul_one e).symm.trans_le (Nat.mul_le_mul_left e exponent))

end HirschJournal.AppendixA2.WindowExperiment
