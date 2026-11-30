module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A common list hitting dense products (§5.1)

The finite probability calculations use the mass of a tuple as the product
of the masses of its entries. The union bound runs over all boxes of subsets
of the finite outcome space, independently of the term trees.
-/

@[expose] public section
noncomputable section
open Set
open scoped BigOperators

namespace HirschJournal.NativeStates

structure FiniteLaw (Ω : Type) [Fintype Ω] where
  weight : Ω → ℝ
  nonnegative : ∀ x, 0 ≤ weight x
  normalized : ∑ x, weight x = 1

namespace FiniteLaw

variable {Ω : Type} [Fintype Ω] (law : FiniteLaw Ω)

def mass (s : Finset Ω) : ℝ := ∑ x ∈ s, law.weight x

theorem mass_nonnegative (s : Finset Ω) : 0 ≤ law.mass s :=
  Finset.sum_nonneg fun x _ => law.nonnegative x

def product (m : ℕ) : FiniteLaw (Fin m → Ω) where
  weight xs := ∏ i, law.weight (xs i)
  nonnegative xs := Finset.prod_nonneg (fun i _ => law.nonnegative (xs i))
  normalized := by
    classical
    rw [← Fintype.prod_sum]
    simp [law.normalized]

theorem product_box_mass {m : ℕ} (box : Fin m → Finset Ω) :
    (law.product m).mass (Fintype.piFinset box) = ∏ i, law.mass (box i) := by
  classical
  exact (Finset.prod_univ_sum box (fun _ => law.weight)).symm

theorem mass_complement (s : Finset Ω) [DecidableEq Ω] : law.mass sᶜ = 1 - law.mass s := by
  have h := Finset.sum_compl_add_sum s law.weight
  change law.mass sᶜ + law.mass s = _ at h
  rw [law.normalized] at h
  linarith

theorem mass_union_le (s t : Finset Ω) [DecidableEq Ω] : law.mass (s ∪ t) ≤ law.mass s + law.mass t := by
  have he : law.mass (s ∪ t) + law.mass (s ∩ t) = law.mass s + law.mass t := Finset.sum_union_inter
  linarith [law.mass_nonnegative (s ∩ t)]

theorem mass_biUnion_le {ι : Type} (s : Finset ι) (boxes : ι → Finset Ω) [DecidableEq Ω] :
    law.mass (s.biUnion boxes) ≤ ∑ i ∈ s, law.mass (boxes i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert i tail hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (law.mass_union_le _ _).trans (add_le_add (le_refl _) ih)

end FiniteLaw

/-- Given a tail estimate for the number of product boxes, a single list
meets all boxes with the prescribed marginal lower bound. -/
theorem product_hitting_list {Ω : Type} [Fintype Ω] (law : FiniteLaw Ω) {m draws : ℕ}
    {p : ℝ} (hp : 0 ≤ p) (hpone : p ≤ 1)
    (small : (2 : ℝ) ^ (m * Fintype.card Ω) * (1 - p ^ m) ^ draws < 1) :
    ∃ sample : Fin draws → (Fin m → Ω), ∀ box : Fin m → Finset Ω,
      (∀ i, p ≤ law.mass (box i)) → ∃ j, ∀ i, sample j i ∈ box i := by
  classical
  let boxes : Finset (Fin m → Finset Ω) := Finset.univ.filter fun box => ∀ i, p ≤ law.mass (box i)
  let tuple := law.product m
  let all := tuple.product draws
  let miss (box : Fin m → Finset Ω) := Fintype.piFinset (fun _ : Fin draws => (Fintype.piFinset box)ᶜ)
  have hmiss (box : Fin m → Finset Ω) (hbox : box ∈ boxes) : all.mass (miss box) ≤ (1 - p ^ m) ^ draws := by
    have hcoord : ∀ i, p ≤ law.mass (box i) := (Finset.mem_filter.mp hbox).2
    have hh : p ^ m ≤ tuple.mass (Fintype.piFinset box) := calc
      p ^ m = ∏ _ : Fin m, p := by simp
      _ ≤ ∏ i, law.mass (box i) := Finset.prod_le_prod₀ (fun _ _ => hp) (fun i _ => hcoord i)
      _ = _ := (law.product_box_mass box).symm
    change (tuple.product draws).mass (Fintype.piFinset (fun _ : Fin draws => (Fintype.piFinset box)ᶜ)) ≤ _
    rw [tuple.product_box_mass]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    apply pow_le_pow_left₀ (tuple.mass_nonnegative _)
    rw [tuple.mass_complement]
    linarith
  have hboxes : (boxes.card : ℝ) ≤ (2 : ℝ) ^ (m * Fintype.card Ω) := by
    have hcard := Finset.card_filter_le (s := (Finset.univ : Finset (Fin m → Finset Ω)))
      (p := fun box => ∀ i, p ≤ law.mass (box i))
    have hcard' : boxes.card ≤ 2 ^ (m * Fintype.card Ω) := by
      simpa [Fintype.card_finset, ← pow_mul, Nat.mul_comm m] using hcard
    exact_mod_cast hcard'
  by_contra! hn
  have hcover : Finset.univ ⊆ boxes.biUnion miss := by
    intro sample _
    obtain ⟨box, hbox, ha⟩ := hn sample
    apply Finset.mem_biUnion.mpr
    refine ⟨box, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbox⟩, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro j
    obtain ⟨i, hi⟩ := ha j
    exact Finset.mem_compl.mpr (fun he => hi (Fintype.mem_piFinset.mp he i))
  have hprob : 1 ≤ (2 : ℝ) ^ (m * Fintype.card Ω) * (1 - p ^ m) ^ draws := calc
    1 = all.mass Finset.univ := all.normalized.symm
    _ ≤ all.mass (boxes.biUnion miss) := Finset.sum_le_sum_of_subset_of_nonneg hcover (fun x _ _ => all.nonnegative x)
    _ ≤ ∑ box ∈ boxes, all.mass (miss box) := all.mass_biUnion_le boxes miss
    _ ≤ ∑ _ ∈ boxes, (1 - p ^ m) ^ draws := Finset.sum_le_sum hmiss
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hboxes (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hp hpone)) _)
  exact small.not_ge hprob

/-- The list length and threshold of the manuscript. For any sufficiently
large `m` one list of `q^(7m)` tuples hits every box of marginal mass at
least `q^(-5)`. -/
theorem manuscript_hitting_list {Ω : Type} [Fintype Ω] (law : FiniteLaw Ω) {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (hlarge : Fintype.card Ω ≤ m) :
    ∃ sample : Fin (q ^ (7 * m)) → (Fin m → Ω), ∀ box : Fin m → Finset Ω,
      (∀ i, (q : ℝ)⁻¹ ^ 5 ≤ law.mass (box i)) → ∃ j, ∀ i, sample j i ∈ box i := by
  let p := (q : ℝ)⁻¹ ^ 5
  let draws := q ^ (7 * m)
  have hr : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans_le hr
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr)
  apply product_hitting_list law hp hp1
  have hmass : (draws : ℝ) * p ^ m = (q : ℝ) ^ (2 * m) := by
    dsimp [draws, p]
    rw [← pow_mul, inv_pow, Nat.cast_pow, show 7 * m = 2 * m + 5 * m by omega,
      pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hqpos.ne'), mul_one]
  have hbudget : (m * Fintype.card Ω : ℕ) < q ^ (2 * m) := by
    have hqpow : m < q ^ m := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hq _)
    calc
      _ ≤ m * m := Nat.mul_le_mul_left _ hlarge
      _ < (q ^ m) * (q ^ m) := Nat.mul_lt_mul_of_pos_right hqpow hm |>.trans_le (Nat.mul_le_mul_left _ hqpow.le)
      _ = _ := by rw [← pow_two, ← pow_mul, Nat.mul_comm m 2]
  have hbudget_real : ((m * Fintype.card Ω : ℕ) : ℝ) < (q : ℝ) ^ (2 * m) := by exact_mod_cast hbudget
  have hone : 1 - p ^ m ≤ Real.exp (-p ^ m) := by linarith [Real.add_one_le_exp (-p ^ m)]
  calc
    _ ≤ (Real.exp 1) ^ (m * Fintype.card Ω) * (Real.exp (-p ^ m)) ^ draws := by
      apply mul_le_mul _ _ (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hp hp1)) _) (by positivity)
      · apply pow_le_pow_left₀ (by norm_num)
        linarith [Real.add_one_le_exp 1]
      · exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hp hp1)) hone _
    _ = Real.exp (((m * Fintype.card Ω : ℕ) : ℝ) - (q : ℝ) ^ (2 * m)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, mul_one, mul_neg, hmass, sub_eq_add_neg]
    _ < 1 := by simpa using Real.exp_lt_exp.mpr (sub_neg.mpr hbudget_real)

end HirschJournal.NativeStates
