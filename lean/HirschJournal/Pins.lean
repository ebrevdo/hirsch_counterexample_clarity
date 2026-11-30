import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Appendix A.2. Independent finite pins

A coordinate may store which interval between successive rank thresholds contains
its rank. A pin is a success event of one coordinate. Keeping all states of a
coordinate lets a coverage event read comparisons at older thresholds as well.
-/

open scoped BigOperators
open Classical

noncomputable section

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.AppendixA2

structure Pins (ι : Type) (State : ι → Type) [∀ i, Fintype (State i)] where
  atom : (i : ι) → State i → ℝ
  nonnegative : ∀ i x, 0 ≤ atom i x
  unit : ∀ i, ∑ x, atom i x = 1
  succeeds : (i : ι) → State i → Prop
  positive : ∀ i, 0 < ∑ x, if succeeds i x then atom i x else 0

namespace Pins

variable {ι : Type} [Fintype ι] {State : ι → Type} [∀ i, Fintype (State i)]
  (pin : Pins ι State)

abbrev Draw (State : ι → Type) := (i : ι) → State i

def mass (x : Draw State) : ℝ := ∏ i, pin.atom i (x i)

def mean (F : Draw State → ℝ) : ℝ := ∑ x, pin.mass x * F x

def ind {α : Type} (E : α → Prop) (x : α) : ℝ := if E x then 1 else 0

def prob (E : Draw State → Prop) : ℝ := pin.mean (ind E)

def present (S : Finset ι) (x : Draw State) : Prop := ∀ i ∈ S, pin.succeeds i (x i)

def odds (i : ι) : ℝ := ∑ x, if pin.succeeds i x then pin.atom i x else 0

def weight (S : Finset ι) : ℝ := ∏ i ∈ S, pin.odds i

def given (E : Draw State → Prop) (S : Finset ι) : ℝ :=
  pin.prob (fun x => E x ∧ pin.present S x) / pin.weight S

private theorem product_factors (f : (i : ι) → State i → ℝ) :
    (∑ x : Draw State, ∏ i, f i (x i)) = ∏ i, ∑ x, f i x := by
  exact (Fintype.prod_sum f).symm

theorem mass_nonnegative (x : Draw State) : 0 ≤ pin.mass x :=
  Finset.prod_nonneg fun i _ => pin.nonnegative i (x i)

theorem mass_unit : ∑ x : Draw State, pin.mass x = 1 := by
  unfold mass
  rw [product_factors]
  simp only [pin.unit, Finset.prod_const_one]

theorem mean_mono {F G : Draw State → ℝ} (h : ∀ x, F x ≤ G x) : pin.mean F ≤ pin.mean G :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (pin.mass_nonnegative x)

theorem mean_const (v : ℝ) : pin.mean (fun _ => v) = v := by
  unfold mean
  rw [← Finset.sum_mul, pin.mass_unit, one_mul]

theorem mean_sub (F G : Draw State → ℝ) :
    pin.mean (fun x => F x - G x) = pin.mean F - pin.mean G := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_scale (v : ℝ) (F : Draw State → ℝ) :
    pin.mean (fun x => v * F x) = v * pin.mean F := by
  simp only [mean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem mean_sum {β : Type} (S : Finset β) (F : β → Draw State → ℝ) :
    pin.mean (fun x => ∑ i ∈ S, F i x) = ∑ i ∈ S, pin.mean (F i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_congr {F G : Draw State → ℝ} (h : ∀ x, F x = G x) : pin.mean F = pin.mean G :=
  congrArg _ (funext h)

theorem prob_nonnegative (E : Draw State → Prop) : 0 ≤ pin.prob E := by
  unfold prob
  rw [← pin.mean_const 0]
  exact pin.mean_mono fun x => by simp [ind, apply_ite]

theorem prob_mono {E G : Draw State → Prop} (h : ∀ x, E x → G x) : pin.prob E ≤ pin.prob G := by
  apply pin.mean_mono
  intro x
  by_cases he : E x
  · simp [ind, he, h x he]
  · by_cases hg : G x <;> simp [ind, he, hg]

omit [Fintype ι] in
theorem weight_positive (S : Finset ι) : 0 < pin.weight S :=
  Finset.prod_pos fun i _ => pin.positive i

theorem prob_present (S : Finset ι) : pin.prob (pin.present S) = pin.weight S := by
  let restrict : (i : ι) → State i → ℝ := fun i b =>
    if i ∈ S → pin.succeeds i b then pin.atom i b else 0
  calc
    _ = ∑ x : Draw State, ∏ i, restrict i (x i) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : pin.present S x
      · simp only [ind, hx, ite_eq_left, mul_one, mass]
        exact Finset.prod_congr rfl fun i _ => (ite_eq_left (hx i)).symm
      · rw [show pin.mass x * ind (pin.present S) x = 0 by simp [ind, hx]]
        obtain ⟨i, hi⟩ := not_forall.mp hx
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
    _ = ∏ i, ∑ x, restrict i x := product_factors restrict
    _ = _ := by
      have hc : ∀ i, ∑ x, restrict i x = if i ∈ S then pin.odds i else 1 := by
        intro i
        by_cases hi : i ∈ S <;> simp [restrict, hi, odds, pin.unit]
      simp only [hc, weight, ← Finset.prod_filter]
      rw [Finset.filter_mem_eq_of_subset (Finset.subset_univ _)]

theorem prob_both (S T : Finset ι) :
    pin.prob (fun x => pin.present S x ∧ pin.present T x) = pin.weight (S ∪ T) := by
  rw [← pin.prob_present]
  apply pin.mean_congr
  intro x
  have he : (pin.present S x ∧ pin.present T x) ↔ pin.present (S ∪ T) x := by
    simp only [present, Finset.mem_union, or_imp, forall_and]
  by_cases h : pin.present S x ∧ pin.present T x
  · simp [ind, h, he.mp h]
  · simp [ind, h, mt he.mpr h]

/-- Appendix A.2. The centered, normalized indicator of a prescribed pin set. -/
def centered (S : Finset ι) (x : Draw State) : ℝ := ind (pin.present S) x / pin.weight S - 1

omit [Fintype ι] [(i : ι) → Fintype (State i)] in
private theorem ind_both (E G : Draw State → Prop) (x : Draw State) :
    ind E x * ind G x = ind (fun y => E y ∧ G y) x := by
  by_cases h : E x <;> by_cases g : G x <;> simp [ind, h, g]

private theorem mean_div (F : Draw State → ℝ) (b : ℝ) :
    pin.mean (fun x => F x / b) = pin.mean F / b := by
  simp only [div_eq_mul_inv, mul_comm _ b⁻¹, pin.mean_scale]

theorem covariance_event (E : Draw State → Prop) (S : Finset ι) :
    pin.mean (fun x => ind E x * pin.centered S x) = pin.given E S - pin.prob E := by
  unfold centered given
  simp_rw [mul_sub, mul_one, ← mul_div_assoc, ind_both E (pin.present S)]
  rw [pin.mean_sub, pin.mean_div]
  rfl

theorem covariance (S T : Finset ι) :
    pin.mean (fun x => pin.centered S x * pin.centered T x) = 1 / pin.weight (S ∩ T) - 1 := by
  have hS := (pin.weight_positive S).ne'
  have hT := (pin.weight_positive T).ne'
  have hI := (pin.weight_positive (S ∩ T)).ne'
  have hproduct : pin.weight (S ∪ T) * pin.weight (S ∩ T) = pin.weight S * pin.weight T :=
    Finset.prod_union_inter
  have pointwise (x : Draw State) : pin.centered S x * pin.centered T x =
      (ind (fun y => pin.present S y ∧ pin.present T y) x / (pin.weight S * pin.weight T) -
      ind (pin.present S) x / pin.weight S) -
      (ind (pin.present T) x / pin.weight T - 1) := by
    rw [← ind_both]
    unfold centered
    ring
  rw [pin.mean_congr pointwise, pin.mean_sub, pin.mean_sub, pin.mean_sub,
    pin.mean_div, pin.mean_div, pin.mean_div, pin.mean_const]
  change (pin.prob _ / _ - pin.prob _ / _) - (pin.prob _ / _ - 1) = _
  rw [pin.prob_both, pin.prob_present, pin.prob_present, div_self hS, div_self hT, sub_self, sub_zero]
  have hu : pin.weight (S ∪ T) / (pin.weight S * pin.weight T) = 1 / pin.weight (S ∩ T) := by
    field_simp
    exact hproduct
  rw [hu]


private theorem weighted_cauchy (F G : Draw State → ℝ) :
    (pin.mean fun x => F x * G x) ^ 2 ≤ (pin.mean fun x => F x ^ 2) * pin.mean (fun x => G x ^ 2) := by
  unfold mean
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · intro x _
    exact mul_nonneg (pin.mass_nonnegative x) (sq_nonneg _)
  · intro x _
    exact mul_nonneg (pin.mass_nonnegative x) (sq_nonneg _)
  · intro x _
    exact (by ring : (pin.mass x * (F x * G x)) ^ 2 =
      (pin.mass x * F x ^ 2) * (pin.mass x * G x ^ 2)).le

omit [Fintype ι] in
/-- With one prescription fixed, group the others by their exact intersection
with it. A nonempty intersection contributes at most the spread constant. -/
private theorem sum_covariance_bound {β : Type} (family : Finset β) (assigned : β → Finset ι)
    (w : β → ℝ) (nonnegative : ∀ B ∈ family, 0 ≤ w B) (c : ℝ)
    (spread : ∀ T : Finset ι, T.Nonempty →
      (∑ B ∈ family.filter (fun B => T ⊆ assigned B), w B) ≤ c * pin.weight T) (S : Finset ι) :
    (∑ B ∈ family, w B * (1 / pin.weight (S ∩ assigned B) - 1)) ≤ ((2 : ℝ) ^ S.card - 1) * c := by
  let overlap (U : Finset ι) := family.filter (fun B => S ∩ assigned B = U)
  let groupWeight (U : Finset ι) := ∑ B ∈ overlap U, w B
  have maps (B : β) (_ : B ∈ family) : S ∩ assigned B ∈ S.powerset :=
    Finset.mem_powerset.mpr Finset.inter_subset_left
  have empty_mem : ∅ ∈ S.powerset := Finset.mem_powerset.mpr (Finset.empty_subset S)
  calc
    _ = ∑ U ∈ S.powerset, groupWeight U * (1 / pin.weight U - 1) := by
      rw [← Finset.sum_fiberwise_of_maps_to maps]
      apply Finset.sum_congr rfl
      intro U _
      dsimp only [groupWeight]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_filter.mp hB).2]
    _ = ∑ U ∈ S.powerset.erase ∅, groupWeight U * (1 / pin.weight U - 1) := by
      rw [← Finset.sum_erase_add _ _ empty_mem]
      simp [weight]
    _ ≤ ∑ _ ∈ S.powerset.erase ∅, c := by
      apply Finset.sum_le_sum
      intro U hU
      have hnonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hU).1
      have hmass : groupWeight U ≤ c * pin.weight U := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (spread U hnonempty)
        · intro B hB
          obtain ⟨hB, hU⟩ := Finset.mem_filter.mp hB
          exact Finset.mem_filter.mpr ⟨hB, hU ▸ Finset.inter_subset_right⟩
        · exact fun B hB _ => nonnegative B (Finset.mem_filter.mp hB).1
      calc
        _ ≤ groupWeight U * (1 / pin.weight U) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one)
            (Finset.sum_nonneg fun B hB => nonnegative B (Finset.mem_filter.mp hB).1)
        _ = groupWeight U / pin.weight U := mul_one_div _ _
        _ ≤ c := (div_le_iff₀ (pin.weight_positive U)).mpr hmass
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem empty_mem,
        Finset.card_powerset, Nat.cast_sub (pow_pos (by norm_num : 0 < (2 : ℕ)) S.card)]
      norm_cast

/-- Appendix A.2, equation `journal-pins`. A family of positively correlated
pin prescriptions has controlled total weight when the family is spread.
Multiple indices can have the same prescribed set of pins. -/
theorem joint_screen_weight {β : Type} (family : Finset β) (assigned : β → Finset ι)
    (w : β → ℝ) (nonnegative : ∀ B ∈ family, 0 ≤ w B) {c : ℝ} (hc : 0 ≤ c) {d : ℕ}
    (size : ∀ B ∈ family, (assigned B).card ≤ d)
    (spread : ∀ T : Finset ι, T.Nonempty →
      (∑ B ∈ family.filter (fun B => T ⊆ assigned B), w B) ≤ c * pin.weight T)
    (E : Draw State → Prop) {u : ℝ} (hu : pin.prob E < u)
    (conditional : ∀ B ∈ family, w B > 0 → u ≤ pin.given E (assigned B)) :
    (u - pin.prob E) ^ 2 * (∑ B ∈ family, w B) ≤ ((2 : ℝ) ^ d - 1) * c * pin.prob E := by
  let W := ∑ B ∈ family, w B
  let H := fun x : Draw State => ∑ B ∈ family, w B * pin.centered (assigned B) x
  let δ := u - pin.prob E
  have hδ : 0 ≤ δ := (sub_pos.mpr hu).le
  have hW : 0 ≤ W := Finset.sum_nonneg nonnegative
  have cross : δ * W ≤ pin.mean (fun x => ind E x * H x) := by
    unfold H W
    simp_rw [Finset.mul_sum, pin.mean_sum, ← mul_left_comm (w _) (ind E _), pin.mean_scale, pin.covariance_event]
    apply Finset.sum_le_sum
    intro B hB
    rcases (nonnegative B hB).eq_or_lt with hzero | hpos
    · rw [← hzero, mul_zero, zero_mul]
    · rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (conditional B hB hpos) _) hpos.le
  have second : pin.mean (fun x => H x ^ 2) ≤ ((2 : ℝ) ^ d - 1) * c * W := by
    have expand (x : Draw State) : H x ^ 2 = ∑ A ∈ family, w A *
        (∑ B ∈ family, w B * (pin.centered (assigned A) x * pin.centered (assigned B) x)) := by
      unfold H
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B _
      ring
    rw [pin.mean_congr expand, pin.mean_sum]
    simp_rw [pin.mean_scale, pin.mean_sum, pin.mean_scale, pin.covariance]
    unfold W
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro A hA
    rw [mul_comm (((2 : ℝ) ^ d - 1) * c)]
    apply mul_le_mul_of_nonneg_left _ (nonnegative A hA)
    exact (pin.sum_covariance_bound family assigned w nonnegative c spread (assigned A)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right
        (pow_le_pow_right₀ (by norm_num) (size A hA)) _) hc)
  have indicator : pin.mean (fun x => ind E x ^ 2) = pin.prob E := by
    apply pin.mean_congr
    intro x
    by_cases hx : E x <;> simp [ind, hx]
  have cs := pin.weighted_cauchy (ind E) H
  rw [indicator] at cs
  have sqLower : (δ * W) ^ 2 ≤ (pin.mean (fun x => ind E x * H x)) ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_le_mul cross cross (mul_nonneg hδ hW) ((mul_nonneg hδ hW).trans cross)
  have final := sqLower.trans (cs.trans (mul_le_mul_of_nonneg_left second (pin.prob_nonnegative E)))
  change δ ^ 2 * W ≤ _
  rcases hW.eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hc) (pin.prob_nonnegative E)
  · by_contra! h
    have hp := mul_pos hpos (sub_pos.mpr h)
    nlinarith only [hp, final]


omit [Fintype ι] in
/-- Appendix A.2. The strict-extension bound transfers to a weighted family
of assigned subsets. There is at most one additional contribution of weight
`r(T)` when a cut's full pin set is exactly `T`. -/
theorem assignment_spread {β : Type} (family : Finset β) (full chosen : β → Finset ι)
    (hinj : Set.InjOn full ↑family) (hsub : ∀ B ∈ family, chosen B ⊆ full B)
    {ε : ℝ} (hext : ∀ T : Finset ι, T.Nonempty →
      (∑ B ∈ family.filter (fun B => T ⊂ full B), pin.weight (full B)) ≤ ε * pin.weight T)
    (T : Finset ι) (hT : T.Nonempty) :
    (∑ B ∈ family.filter (fun B => T ⊆ chosen B), pin.weight (full B)) ≤ (1 + ε) * pin.weight T := by
  let eqFamily := family.filter (fun B => full B = T)
  have card : eqFamily.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro B hB D hD
    obtain ⟨hB, heB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hD, heD⟩ := Finset.mem_filter.mp hD
    exact hinj hB hD (heB.trans heD.symm)
  have eqMass : ∑ B ∈ eqFamily, pin.weight (full B) ≤ pin.weight T := by
    calc
      _ = ∑ _ ∈ eqFamily, pin.weight T := Finset.sum_congr rfl fun B hB =>
        congrArg pin.weight (Finset.mem_filter.mp hB).2
      _ = (eqFamily.card : ℝ) * pin.weight T := by simp
      _ ≤ _ := mul_le_of_le_one_left (pin.weight_positive T).le (by exact_mod_cast card)
  calc
    _ ≤ (∑ B ∈ eqFamily, pin.weight (full B)) +
        (∑ B ∈ family.filter (fun B => T ⊂ full B), pin.weight (full B)) := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib, eqFamily]
      apply Finset.sum_le_sum
      intro B hB
      by_cases hh : T ⊆ chosen B
      · have hs := hh.trans (hsub B hB)
        by_cases he : full B = T
        · simp [hh, he]
        · have hs' : T ⊂ full B := Finset.ssubset_iff_subset_ne.mpr ⟨hs, Ne.symm he⟩
          simp [hh, he, hs']
      · rw [ite_eq_right hh]
        apply add_nonneg <;> split
        all_goals first | exact (pin.weight_positive _).le | exact le_rfl
    _ ≤ pin.weight T + ε * pin.weight T := add_le_add eqMass (hext T hT)
    _ = _ := by ring

omit [Fintype ι] in
/-- The proper-subset case has only the strict-extension contribution. -/
theorem proper_assignment_spread {β : Type} (family : Finset β) (full chosen : β → Finset ι)
    (hproper : ∀ B ∈ family, chosen B ⊂ full B) {ε : ℝ}
    (hext : ∀ T : Finset ι, T.Nonempty →
      (∑ B ∈ family.filter (fun B => T ⊂ full B), pin.weight (full B)) ≤ ε * pin.weight T)
    (T : Finset ι) (hT : T.Nonempty) :
    (∑ B ∈ family.filter (fun B => T ⊆ chosen B), pin.weight (full B)) ≤ ε * pin.weight T := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hext T hT)
  · intro B hB
    obtain ⟨hB, hX⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨hB, hX.trans_ssubset (hproper B hB)⟩
  · exact fun B _ _ => (pin.weight_positive (full B)).le

/-- Appendix A.2. When a subset making an event probable is assigned to each
cut, the fixed-key weight bound follows from its spread estimate. This applies
with the full or the improved proper-subset spread constant. -/
theorem fixed_key_mass {β : Type} (family : Finset β) (full chosen : β → Finset ι)
    {d : ℕ} (hcard : ∀ B ∈ family, (chosen B).card ≤ d) {c : ℝ} (hc : 0 ≤ c)
    (hspread : ∀ T : Finset ι, T.Nonempty →
      (∑ B ∈ family.filter (fun B => T ⊆ chosen B), pin.weight (full B)) ≤ c * pin.weight T)
    (E : Draw State → Prop) (hsmall : pin.prob E ≤ 1 / 4)
    (hpass : ∀ B ∈ family, 1 / 2 ≤ pin.given E (chosen B)) :
    (∑ B ∈ family, pin.weight (full B)) ≤ 16 * ((2 : ℝ) ^ d - 1) * c * pin.prob E := by
  have h := pin.joint_screen_weight family chosen (fun B => pin.weight (full B))
    (fun B _ => (pin.weight_positive (full B)).le) hc hcard hspread E
    (show pin.prob E < 1 / 2 by linarith) (fun B hB _ => hpass B hB)
  have hfactor : (1 / 16 : ℝ) ≤ (1 / 2 - pin.prob E) ^ 2 := by
    nlinarith [sq_nonneg (1 / 4 - pin.prob E)]
  have hW : 0 ≤ ∑ B ∈ family, pin.weight (full B) :=
    Finset.sum_nonneg fun B _ => (pin.weight_positive (full B)).le
  have result := (mul_le_mul_of_nonneg_right hfactor hW).trans h
  linarith only [result]


/-- Events in disjoint groups of coordinates are independent. The proof
splits the finite sum using mathlib's product-of-subtypes equivalence. -/
theorem separate {E F : Draw State → Prop} (S : Finset ι)
    (away : ∀ x y : Draw State, (∀ i ∉ S, x i = y i) → (E x ↔ E y))
    (within : ∀ x y : Draw State, (∀ i ∈ S, x i = y i) → (F x ↔ F y)) :
    pin.prob (fun x => E x ∧ F x) = pin.prob E * pin.prob F := by
  have hx : ∀ i, ∃ b, pin.atom i b ≠ 0 := by
    intro i
    by_contra! hn
    have hz : ∑ b, pin.atom i b = 0 := Finset.sum_eq_zero fun b _ => hn b
    exact zero_ne_one (hz.symm.trans (pin.unit i))
  let base : Draw State := fun i => (hx i).choose
  let A := (i : {i // i ∈ S}) → State i
  let B := (i : {i // i ∉ S}) → State i
  let splitDraw : Draw State ≃ A × B := Equiv.piEquivPiSubtypeProd (· ∈ S) State
  let leftMass := fun a : A => ∏ i : {i // i ∈ S}, pin.atom i (a i)
  let rightMass := fun b : B => ∏ i : {i // i ∉ S}, pin.atom i (b i)
  have leftUnit : ∑ a, leftMass a = 1 := by
    unfold leftMass
    rw [← Fintype.prod_sum]
    simp only [pin.unit, Finset.prod_const_one]
  have rightUnit : ∑ b, rightMass b = 1 := by
    unfold rightMass
    rw [← Fintype.prod_sum]
    simp only [pin.unit, Finset.prod_const_one]
  have massParts (a : A) (b : B) : pin.mass (splitDraw.symm (a,b)) = leftMass a * rightMass b := by
    let m := fun i => pin.atom i (splitDraw.symm (a,b) i)
    have inside : ∏ i ∈ S, m i = leftMass a := by
      rw [Finset.prod_subtype S (p := (· ∈ S)) (fun _ => Iff.rfl) m]
      apply Finset.prod_congr rfl
      intro i _
      have step : splitDraw.symm (a,b) i = a i := by
        change (if h : (i : ι) ∈ S then a ⟨i,h⟩ else b ⟨i,h⟩ : State i) = a i
        rw [dite_eq_left i.2]
      exact congrArg (pin.atom i) step
    have outside : ∏ i ∈ Sᶜ, m i = rightMass b := by
      rw [Finset.prod_subtype Sᶜ (p := (· ∉ S)) (fun i => Finset.mem_compl) m]
      apply Finset.prod_congr rfl
      intro i _
      have step : splitDraw.symm (a,b) i = b i := by
        change (if h : (i : ι) ∈ S then a ⟨i,h⟩ else b ⟨i,h⟩ : State i) = b i
        rw [dite_eq_right i.2]
      exact congrArg (pin.atom i) step
    change ∏ i, m i = _
    rw [← Finset.prod_mul_prod_compl S m, inside, outside]
  have splitMean (f : Draw State → ℝ) : pin.mean f =
      ∑ a, ∑ b, leftMass a * rightMass b * f (splitDraw.symm (a,b)) := by
    unfold mean
    rw [← Equiv.sum_comp splitDraw.symm (fun x => pin.mass x * f x), Fintype.sum_prod_type]
    simp only [massParts]
  let e := fun b : B => E (splitDraw.symm ((splitDraw base).1,b))
  let f := fun a : A => F (splitDraw.symm (a,(splitDraw base).2))
  have seesE (a : A) (b : B) : E (splitDraw.symm (a,b)) ↔ e b := by
    apply away
    intro i hi
    change (if h : i ∈ S then a ⟨i,h⟩ else b ⟨i,h⟩ : State i) =
      (if h : i ∈ S then (splitDraw base).1 ⟨i,h⟩ else b ⟨i,h⟩ : State i)
    simp only [dite_eq_right hi]
  have seesF (a : A) (b : B) : F (splitDraw.symm (a,b)) ↔ f a := by
    apply within
    intro i hi
    change (if h : i ∈ S then a ⟨i,h⟩ else b ⟨i,h⟩ : State i) =
      (if h : i ∈ S then a ⟨i,h⟩ else (splitDraw base).2 ⟨i,h⟩ : State i)
    simp only [dite_eq_left hi]
  have productMean (g : A → ℝ) (h : B → ℝ) :
      (∑ a, ∑ b, leftMass a * rightMass b * (g a * h b)) =
        (∑ a, leftMass a * g a) * ∑ b, rightMass b * h b := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have margE : pin.prob E = ∑ b, rightMass b * ind e b := by
    unfold prob
    rw [splitMean]
    simp_rw [ind, seesE]
    calc
      _ = ∑ a, ∑ b, leftMass a * rightMass b * ((fun _ : A => (1 : ℝ)) a * ind e b) := by
        simp only [one_mul, ind]
      _ = _ := by rw [productMean]; simp only [mul_one, leftUnit, one_mul, ind]
  have margF : pin.prob F = ∑ a, leftMass a * ind f a := by
    unfold prob
    rw [splitMean]
    simp_rw [ind, seesF]
    calc
      _ = ∑ a, ∑ b, leftMass a * rightMass b * (ind f a * (fun _ : B => (1 : ℝ)) b) := by
        simp only [mul_one, ind]
      _ = _ := by rw [productMean]; simp only [mul_one, rightUnit, ind]
  rw [margE, margF, mul_comm]
  unfold prob
  rw [splitMean]
  calc
    _ = ∑ a, ∑ b, leftMass a * rightMass b * (ind f a * ind e b) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [← ind_both]
      simp only [ind, seesE, seesF]
      ring
    _ = _ := productMean (ind f) (ind e)

/-- Prescribing pins in `S` leaves every observable using the complementary
coordinates unchanged. -/
theorem given_away {E : Draw State → Prop} (S : Finset ι)
    (away : ∀ x y : Draw State, (∀ i ∉ S, x i = y i) → (E x ↔ E y)) :
    pin.given E S = pin.prob E := by
  unfold given
  rw [pin.separate S away, pin.prob_present]
  · exact mul_div_cancel_right₀ _ (pin.weight_positive S).ne'
  · intro x y h
    exact ⟨fun hx i hi => h i hi ▸ hx i hi, fun hy i hi => (h i hi).symm ▸ hy i hi⟩

/-- Appendix A.2. Given the prescribed pins `T`, the expected number of
passing cuts lies between half their total weight divided by `r(T)` and
`N` times the conditional probability of the necessary event `E`.
The total weight estimate uses `T = ∅`. The strict-extension estimate
uses `E` given by the first-charge triggers. -/
theorem extension_from_count {β : Type} (family : Finset β) (full : β → Finset ι)
    (passes : β → Draw State → Prop) (T : Finset ι) (N : ℕ) (E : Draw State → Prop)
    (hpass : ∀ B ∈ family, pin.weight (full B) / 2 ≤ pin.prob (passes B))
    (hcount : ∀ x, (family.filter (fun B => passes B x)).card ≤ N)
    (hnecessary : ∀ B ∈ family, ∀ x, passes B x → E x ∧ pin.present T x) :
    (∑ B ∈ family, pin.weight (full B)) ≤ 2 * N * pin.given E T * pin.weight T := by
  have lower : (∑ B ∈ family, pin.weight (full B)) / 2 ≤ ∑ B ∈ family, pin.prob (passes B) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum hpass
  have count : (∑ B ∈ family, pin.prob (passes B)) ≤ (N : ℝ) * pin.prob (fun x => E x ∧ pin.present T x) := by
    simp only [prob, ← pin.mean_sum, ← pin.mean_scale]
    apply pin.mean_mono
    intro x
    by_cases hx : E x ∧ pin.present T x
    · have h := hcount x
      have eq : ∑ B ∈ family, ind (passes B) x = ((family.filter (fun B => passes B x)).card : ℝ) := by
        simp only [ind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [eq]
      simpa [ind, hx] using (Nat.cast_le.mpr h : ((family.filter (fun B => passes B x)).card : ℝ) ≤ N)
    · simp only [ind]
      rw [ite_eq_right hx, mul_zero]
      apply Finset.sum_nonpos
      intro B hB
      have hnp : ¬ passes B x := fun hp => hx (hnecessary B hB x hp)
      rw [ite_eq_right hnp]
  have eq : pin.given E T * pin.weight T = pin.prob (fun x => E x ∧ pin.present T x) := by
    unfold given
    exact div_mul_cancel₀ _ (pin.weight_positive T).ne'
  rw [mul_assoc (2 * (N : ℝ)), eq]
  linarith only [lower.trans count]


omit [Fintype ι] in
/-- Coordinatewise finite conditioning on the success of a prescribed set of pins. -/
def conditioned (S : Finset ι) : Pins ι State where
  atom i b := if i ∈ S then (if pin.succeeds i b then pin.atom i b / pin.odds i else 0) else pin.atom i b
  nonnegative i b := by
    split
    · split
      · exact div_nonneg (pin.nonnegative i b) (pin.positive i).le
      · exact le_rfl
    · exact pin.nonnegative i b
  unit i := by
    by_cases hi : i ∈ S
    · simp only [hi, ite_eq_left]
      have eq (b : State i) : (if pin.succeeds i b then pin.atom i b / pin.odds i else 0) =
          (if pin.succeeds i b then pin.atom i b else 0) / pin.odds i := by
        by_cases hb : pin.succeeds i b <;> simp [hb]
      simp_rw [eq, ← Finset.sum_div]
      exact div_self (pin.positive i).ne'
    · simpa [hi] using pin.unit i
  succeeds := pin.succeeds
  positive i := by
    by_cases hi : i ∈ S
    · simp only [hi, ite_eq_left]
      have eq (b : State i) : (if pin.succeeds i b then (if pin.succeeds i b then pin.atom i b / pin.odds i else 0) else 0) =
          (if pin.succeeds i b then pin.atom i b else 0) / pin.odds i := by
        by_cases hb : pin.succeeds i b <;> simp [hb]
      simp_rw [eq, ← Finset.sum_div]
      change 0 < pin.odds i / pin.odds i
      rw [div_self (show pin.odds i ≠ 0 from (pin.positive i).ne')]
      exact zero_lt_one
    · simpa [hi] using pin.positive i

private theorem conditioned_mass (S : Finset ι) (x : Draw State) :
    (pin.conditioned S).mass x = if pin.present S x then pin.mass x / pin.weight S else 0 := by
  by_cases hx : pin.present S x
  · rw [ite_eq_left hx]
    unfold mass
    let denominator := fun i => if i ∈ S then pin.odds i else 1
    have factors (i : ι) : (pin.conditioned S).atom i (x i) = pin.atom i (x i) / denominator i := by
      by_cases hi : i ∈ S
      · simp [conditioned, hi, denominator, hx i hi]
      · simp [conditioned, hi, denominator]
    simp only [factors, Finset.prod_div_distrib]
    congr 1
    simp only [denominator, weight, ← Finset.prod_filter]
    rw [Finset.filter_mem_eq_of_subset (Finset.subset_univ _)]
  · rw [ite_eq_right hx]
    obtain ⟨i, hi⟩ := not_forall.mp hx
    have hm : i ∈ S := by
      by_contra hn
      exact hi fun h => False.elim (hn h)
    have bad : ¬ pin.succeeds i (x i) := fun h => hi (fun _ => h)
    unfold mass
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [conditioned, hm, bad])

/-- The product with conditioned coordinates realizes conditioning on `[S]`. -/
theorem conditioned_prob (S : Finset ι) (E : Draw State → Prop) :
    (pin.conditioned S).prob E = pin.given E S := by
  unfold given prob mean
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [pin.conditioned_mass]
  by_cases hx : pin.present S x <;> by_cases he : E x <;> simp [hx, he, ind]

omit [Fintype ι] in
private theorem conditioned_weight (S T : Finset ι) (hd : Disjoint S T) :
    (pin.conditioned S).weight T = pin.weight T := by
  apply Finset.prod_congr rfl
  intro i hi
  have hn : i ∉ S := fun h => Finset.disjoint_left.mp hd h hi
  simp [odds, conditioned, hn]

/-- Two disjoint prescriptions can be imposed successively in the independent
finite product. -/
theorem conditioned_given (S T : Finset ι) (hd : Disjoint S T) (E : Draw State → Prop) :
    (pin.conditioned S).given E T = pin.given E (S ∪ T) := by
  unfold given
  change (pin.conditioned S).prob (fun x => E x ∧ pin.present T x) / _ = _
  rw [pin.conditioned_prob, pin.conditioned_weight S T hd]
  unfold given
  have hdw : pin.weight (S ∪ T) = pin.weight S * pin.weight T := Finset.prod_union hd
  rw [hdw, div_div]
  congr 1
  apply pin.mean_congr
  intro x
  have he : ((E x ∧ pin.present T x) ∧ pin.present S x) ↔ E x ∧ pin.present (S ∪ T) x := by
    simp only [present, Finset.mem_union, or_imp, forall_and]
    tauto
  by_cases h : (E x ∧ pin.present T x) ∧ pin.present S x
  · simp [ind, h, he.mp h]
  · simp [ind, h, mt he.mpr h]


omit [Fintype ι] in
private def selected (family : Finset (Finset ι)) (x : Draw State) : Option (Finset ι) :=
  let available := family.filter (fun T => pin.present T x)
  if h : available.Nonempty then some h.choose else none

omit [Fintype ι] in
private theorem selected_spec {family : Finset (Finset ι)} {x : Draw State} {H : Finset ι}
    (h : pin.selected family x = some H) : H ∈ family ∧ pin.present H x := by
  unfold selected at h
  dsimp only at h
  split at h
  · rename_i ha
    exact Finset.mem_filter.mp (Option.some.inj h ▸ ha.choose_spec)
  · simp at h

omit [Fintype ι] in
private theorem selected_exists {family : Finset (Finset ι)} {x : Draw State}
    (h : ∃ H ∈ family, pin.present H x) : ∃ H ∈ family, pin.selected family x = some H := by
  unfold selected
  have ha : (family.filter (fun T => pin.present T x)).Nonempty := by
    obtain ⟨H, hH, hp⟩ := h
    exact ⟨H, Finset.mem_filter.mpr ⟨hH, hp⟩⟩
  rw [dite_eq_left ha]
  exact ⟨ha.choose, (Finset.mem_filter.mp ha.choose_spec).1, rfl⟩

private theorem prob_selected {β : Type} (family : Finset β) (pick : Draw State → Option β) :
    (∑ H ∈ family, pin.prob (fun x => pick x = some H)) = pin.prob (fun x => ∃ H ∈ family, pick x = some H) := by
  simp only [prob, ← pin.mean_sum]
  apply pin.mean_congr
  intro x
  by_cases hx : ∃ H ∈ family, pick x = some H
  · obtain ⟨H, hH, hp⟩ := hx
    rw [Finset.sum_eq_single H]
    · simpa [ind, hp] using hH
    · intro b _ hb
      simp [ind, hp, Ne.symm hb]
    · exact fun h => (h hH).elim
  · simp only [ind]
    rw [ite_eq_right hx]
    apply Finset.sum_eq_zero
    intro b hb
    exact ite_eq_right fun hx' => hx ⟨b, hb, hx'⟩

/-- Appendix A.2. Bound the probability that some set in a fixed family is
present when each set contains at most `d` pins and raises the probability
of `E` to at least `u`. Selecting one present set gives spread constant one
because selecting a set containing `T` requires `T` to be present. -/
theorem fixed_list_bound (W : Finset (Finset ι)) {d : ℕ} (card : ∀ H ∈ W, H.card ≤ d)
    (E : Draw State → Prop) {u : ℝ} (hu : pin.prob E < u)
    (hpass : ∀ H ∈ W, u ≤ pin.given E H) :
    (u - pin.prob E) ^ 2 * pin.prob (fun x => ∃ H ∈ W, pin.present H x) ≤
      ((2 : ℝ) ^ d - 1) * pin.prob E := by
  let w := fun H => pin.prob (fun x => pin.selected W x = some H)
  have spread (T : Finset ι) (_ : T.Nonempty) :
      (∑ H ∈ W.filter (T ⊆ ·), w H) ≤ 1 * pin.weight T := by
    unfold w
    rw [one_mul, ← pin.prob_present, pin.prob_selected]
    apply pin.prob_mono
    rintro x ⟨H, hH, hs⟩ i hi
    exact (pin.selected_spec hs).2 i ((Finset.mem_filter.mp hH).2 hi)
  have total : (∑ H ∈ W, w H) = pin.prob (fun x => ∃ H ∈ W, pin.present H x) := by
    unfold w
    rw [pin.prob_selected]
    congr 1
    funext x
    exact propext ⟨fun ⟨H, _, hs⟩ => ⟨H, pin.selected_spec hs⟩, pin.selected_exists⟩
  have bound := pin.joint_screen_weight W id w (fun H _ => pin.prob_nonnegative _) zero_le_one
    card spread E hu (fun H hH _ => hpass H hH)
  rwa [total, mul_one] at bound

/-- Appendix A.2, joint screening. For a fixed intersection `S` of a
violating witness with the prescribed pins `P`, its outside part must come
from a family `W` supported off `P`. Under `[P]`, the chance that any such
outside part is present is at most `4(2^d−1)u` when conditioning on it raises
the coverage probability from at most `u³` to at least `u`. -/
theorem outside_witness_bound (P S : Finset ι) (hSP : S ⊆ P)
    (W : Finset (Finset ι)) (supports : ∀ H ∈ W, Disjoint P H)
    {d : ℕ} (card : ∀ H ∈ W, H.card ≤ d) (E : Draw State → Prop)
    {u : ℝ} (upos : 0 < u) (ule : u ≤ 1 / 2) (hsmall : pin.given E S ≤ u ^ 3)
    (hviol : ∀ H ∈ W, u ≤ pin.given E (S ∪ H)) :
    pin.given (fun x => ∃ H ∈ W, pin.present H x) P ≤ 4 * ((2 : ℝ) ^ d - 1) * u := by
  let q := pin.conditioned S
  let any := fun x => ∃ H ∈ W, pin.present H x
  have givenE : q.prob E ≤ u ^ 3 := by rw [pin.conditioned_prob]; exact hsmall
  have hu3 : u ^ 3 ≤ u / 4 := by
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (1 / 2 - u)]
    nlinarith only [mul_le_mul_of_nonneg_right hu2 upos.le]
  have diff : u / 2 ≤ u - q.prob E := by linarith [givenE.trans hu3]
  have bound := q.fixed_list_bound W card E (u := u) (by linarith) (fun H hH => by
    change u ≤ (pin.conditioned S).given E H
    have dis : Disjoint S H := (supports H hH).mono_left hSP
    rw [pin.conditioned_given S H dis]
    exact hviol H hH)
  have awayP : ∀ x y : Draw State, (∀ i ∉ P, x i = y i) → (any x ↔ any y) := by
    intro x y he
    have reads (H : Finset ι) (hH : H ∈ W) (i : ι) (hi : i ∈ H) : x i = y i :=
      he i (fun hb => Finset.disjoint_left.mp (supports H hH) hb hi)
    constructor
    · rintro ⟨H, hH, h⟩
      exact ⟨H, hH, fun i hi => reads H hH i hi ▸ h i hi⟩
    · rintro ⟨H, hH, h⟩
      exact ⟨H, hH, fun i hi => (reads H hH i hi).symm ▸ h i hi⟩
  have prob_any : q.prob any = pin.given any P := by
    change (pin.conditioned S).prob any = _
    rw [pin.conditioned_prob, pin.given_away P awayP]
    exact pin.given_away S (fun x y h => awayP x y (fun i hi => h i (fun hs => hi (hSP hs))))
  have gap : u ^ 2 / 4 ≤ (u - q.prob E) ^ 2 := by
    have h := mul_le_mul diff diff (by linarith) (by linarith)
    nlinarith only [h]
  have coef : 0 ≤ ((2 : ℝ)^d - 1) := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have numeric := ((mul_le_mul_of_nonneg_right gap (q.prob_nonnegative any)).trans bound).trans
    (mul_le_mul_of_nonneg_left givenE coef)
  rw [prob_any] at numeric
  change pin.given any P ≤ _
  by_contra! greater
  have product := mul_pos (pow_pos upos 2) (sub_pos.mpr greater)
  nlinarith only [product, numeric]


theorem prob_union {β : Type} (F : Finset β) (E : β → Draw State → Prop) :
    pin.prob (fun x => ∃ j ∈ F, E j x) ≤ ∑ j ∈ F, pin.prob (E j) := by
  simp only [prob, ← pin.mean_sum]
  apply pin.mean_mono
  intro x
  by_cases hh : ∃ j ∈ F, E j x
  · obtain ⟨j, hj, he⟩ := hh
    have hn : ∀ k ∈ F, 0 ≤ ind (E k) x := fun k _ => by
      by_cases h : E k x <;> simp [ind, h]
    have hl := Finset.single_le_sum (f := fun k => ind (E k) x) hn hj
    have hsome : ∃ j ∈ F, E j x := ⟨j, hj, he⟩
    simpa [ind, hsome, he] using hl
  · have hn (j : β) : 0 ≤ ind (E j) x := by
      by_cases h : E j x <;> simp [ind, h]
    simp [ind, hh]

theorem prob_or (E G : Draw State → Prop) :
    pin.prob (fun x => E x ∨ G x) ≤ pin.prob E + pin.prob G := by
  simp only [prob, mean, ← Finset.sum_add_distrib, ← mul_add]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (pin.mass_nonnegative x)
  by_cases he : E x <;> by_cases hg : G x <;> simp [ind, he, hg]

/-- Appendix A.2. A key passes the screen if it has an escape and no present
small set of pins raises the conditional failure probability too high. -/
def screen (E : Draw State → Prop) (d : ℕ) (α : ℕ → ℝ) (x : Draw State) : Prop :=
  ¬E x ∧ ∀ T : Finset ι, T.card ≤ d → pin.present T x → pin.given E T ≤ α T.card

/-- Appendix A.2, joint screening. Under a prescribed set `P`, all its
subsets satisfying their thresholds force the conditional failure
probability to be `O_d(α d)`. Here adjacent thresholds obey the cubing rule
used for the manuscript's powers of `U`. -/
theorem screen_failure_bound (E : Draw State → Prop) (d : ℕ) (α : ℕ → ℝ)
    (hα : Monotone α) (hpos : ∀ j, 0 < α j)
    (hrec : ∀ j < d, α j ≤ (α (j + 1)) ^ 3) (hsmall : α d ≤ 1 / 2)
    (P : Finset ι) (hP : P.card ≤ d)
    (compatible : ∀ S ⊆ P, pin.given E S ≤ α S.card) :
    pin.given (fun x => ¬pin.screen E d α x) P ≤
      (1 + 4 * ((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d) * α d := by
  let q := pin.conditioned P
  let indices := P.powerset.filter (fun S => S.card < d)
  let witnesses := fun S : Finset ι => Finset.univ.filter fun H : Finset ι =>
    H.Nonempty ∧ Disjoint P H ∧ (S ∪ H).card ≤ d ∧ α (S.card + 1) ≤ pin.given E (S ∪ H)
  let any := fun S x => ∃ H ∈ witnesses S, pin.present H x
  have pointwise (x : Draw State) : (¬pin.screen E d α x) → E x ∨ ∃ S ∈ indices, any S x := by
    intro no
    by_cases he : E x
    · exact Or.inl he
    · right
      have violates : ∃ T : Finset ι, T.card ≤ d ∧ pin.present T x ∧ α T.card < pin.given E T := by
        by_contra! all
        exact no ⟨he, all⟩
      obtain ⟨T, hT, hpins, hv⟩ := violates
      let S := T ∩ P
      let H := T \ P
      have hS : S ⊆ P := Finset.inter_subset_right
      have hsT : S ⊆ T := Finset.inter_subset_left
      have hd : Disjoint P H := by
        apply Finset.disjoint_left.mpr
        intro z hz hp
        exact (Finset.mem_sdiff.mp hp).2 hz
      have hu : S ∪ H = T := by
        ext z
        simp only [S, H, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hn : H.Nonempty := by
        by_contra! empty
        have heq : S = T := by simpa [empty] using hu
        exact hv.not_ge (compatible T (heq ▸ hS))
      have hlt : S.card < T.card := by
        obtain ⟨z, hz⟩ := hn
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsT, ?_⟩)
        intro eq
        have hmem : z ∈ S := eq.symm ▸ (Finset.mem_sdiff.mp hz).1
        exact (Finset.mem_sdiff.mp hz).2 (hS hmem)
      refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hlt.trans_le hT⟩, H, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, hd, hu.symm ▸ hT,
          (hα (Nat.succ_le_of_lt hlt)).trans (hu.symm ▸ hv.le)⟩
      · exact fun i hi => hpins _ (Finset.mem_sdiff.mp hi).1
  have each (S : Finset ι) (hs : S ∈ indices) : q.prob (any S) ≤ 4 * ((2 : ℝ) ^ d - 1) * α d := by
    obtain ⟨hS, hlt⟩ := Finset.mem_filter.mp hs
    have hsP := Finset.mem_powerset.mp hS
    have hu := hα (Nat.succ_le_of_lt hlt)
    have hbound := pin.outside_witness_bound P S hsP (witnesses S)
      (fun H hh => (Finset.mem_filter.mp hh).2.2.1)
      (d := d) (fun H hh => (Finset.card_le_card Finset.subset_union_right).trans (Finset.mem_filter.mp hh).2.2.2.1)
      E (hpos _) (hu.trans hsmall) ((compatible S hsP).trans (hrec _ hlt))
      (fun H hh => (Finset.mem_filter.mp hh).2.2.2.2)
    change (pin.conditioned P).prob (any S) ≤ _
    rw [pin.conditioned_prob]
    exact hbound.trans (mul_le_mul_of_nonneg_left hu
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))))
  have eBound : q.prob E ≤ α d := by
    change (pin.conditioned P).prob E ≤ _
    rw [pin.conditioned_prob]
    exact (compatible _ (Finset.Subset.rfl)).trans (hα hP)
  have cardBound : (indices.card : ℝ) ≤ (2 : ℝ) ^ d := by
    have hp := Finset.card_filter_le P.powerset (fun S => S.card < d)
    rw [Finset.card_powerset] at hp
    exact_mod_cast hp.trans (Nat.pow_le_pow_right (by norm_num) hP)
  have union := (q.prob_mono pointwise).trans (q.prob_or E (fun x => ∃ S ∈ indices, any S x))
  have sums := (q.prob_union indices any).trans (Finset.sum_le_sum each)
  rw [Finset.sum_const, nsmul_eq_mul] at sums
  have hnon : 0 ≤ 4 * ((2 : ℝ) ^ d - 1) * α d :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))) (hpos d).le
  have hfinal := union.trans (add_le_add eBound (sums.trans (mul_le_mul_of_nonneg_right cardBound hnon)))
  change (pin.conditioned P).prob (fun x => ¬pin.screen E d α x) ≤ _ at hfinal
  rw [pin.conditioned_prob] at hfinal
  linarith only [hfinal]


theorem prob_cylinder (allowed : (i : ι) → State i → Prop) :
    pin.prob (fun x => ∀ i, allowed i (x i)) = ∏ i, ∑ b, if allowed i b then pin.atom i b else 0 := by
  rw [← product_factors (fun i b => if allowed i b then pin.atom i b else 0)]
  unfold prob mean
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ i, allowed i (x i)
  · rw [show ind (fun x => ∀ i, allowed i (x i)) x = 1 from ite_eq_left h, mul_one]
    exact Finset.prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
  · rw [show ind (fun x => ∀ i, allowed i (x i)) x = 0 from ite_eq_right h, mul_zero]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

theorem prob_observed {Seen : ι → Type} [∀ i, Fintype (Seen i)]
    (observe : (i : ι) → State i → Seen i) (E : Draw Seen → Prop) :
    pin.prob (fun x => E (fun i => observe i (x i))) =
      ∑ y : Draw Seen, if E y then pin.prob (fun x => ∀ i, observe i (x i) = y i) else 0 := by
  have swap : ∀ y : Draw Seen, (if E y then pin.prob (fun x => ∀ i, observe i (x i) = y i) else 0) =
      pin.prob (fun x => E y ∧ ∀ i, observe i (x i) = y i) := by
    intro y
    by_cases he : E y
    · simp only [he, ite_eq_left, true_and]
    · simp [he, prob, mean, ind]
  simp_rw [swap]
  unfold prob mean
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Draw Seen)))]
  apply Finset.sum_congr rfl
  intro x _
  let y : Draw Seen := fun i => observe i (x i)
  rw [Finset.sum_eq_single y]
  · simp only [ind, y, implies_true, and_true]
  · intro z _ hz
    have hn : ¬ (E z ∧ ∀ i, observe i (x i) = z i) := fun ⟨_, h⟩ => hz (funext h).symm
    simp [ind, hn]
  · simp

/-- If both laws induce the same distribution on every coordinate observation,
then all events expressed in those observations have the same probability. -/
theorem observed_equal (other : Pins ι State) {Seen : ι → Type} [∀ i, Fintype (Seen i)]
    (observe : (i : ι) → State i → Seen i) (E : Draw Seen → Prop)
    (same : ∀ i (y : Seen i),
      (∑ b, if observe i b = y then pin.atom i b else 0) =
        (∑ b, if observe i b = y then other.atom i b else 0)) :
    pin.prob (fun x => E (fun i => observe i (x i))) = other.prob (fun x => E (fun i => observe i (x i))) := by
  rw [pin.prob_observed, other.prob_observed]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : E y
  · rw [ite_eq_left h, ite_eq_left h, pin.prob_cylinder (fun i b => observe i b = y i),
      other.prob_cylinder (fun i b => observe i b = y i)]
    exact Finset.prod_congr rfl fun i _ => same i (y i)
  · simp [h]

/-- Appendix A.2, earlier screens. If both the earlier and the tighter
pin force the same older comparisons on that coordinate, prescribing
either pin leaves the law of the older screen unchanged. -/
theorem earlier_given (later : Pins ι State) (P : Finset ι) {Seen : ι → Type} [∀ i, Fintype (Seen i)]
    (observe : (i : ι) → State i → Seen i) (E : Draw Seen → Prop) (fixed : Draw Seen)
    (same : ∀ i b, pin.atom i b = later.atom i b)
    (earlier_forces : ∀ i ∈ P, ∀ b, pin.succeeds i b → observe i b = fixed i)
    (later_forces : ∀ i ∈ P, ∀ b, later.succeeds i b → observe i b = fixed i) :
    pin.given (fun x => E (fun i => observe i (x i))) P =
      later.given (fun x => E (fun i => observe i (x i))) P := by
  rw [← pin.conditioned_prob, ← later.conditioned_prob]
  apply (pin.conditioned P).observed_equal (later.conditioned P) observe E
  intro i y
  by_cases hi : i ∈ P
  · have forced (law : Pins ι State) (h : ∀ b, law.succeeds i b → observe i b = fixed i) :
        ∑ b, (if observe i b = y then (law.conditioned P).atom i b else 0) = if fixed i = y then 1 else 0 := by
      by_cases hy : fixed i = y
      · rw [ite_eq_left hy, ← (law.conditioned P).unit i]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hs : law.succeeds i b
        · rw [ite_eq_left ((h b hs).trans hy)]
        · simp [conditioned, hi, hs]
      · rw [ite_eq_right hy]
        apply Finset.sum_eq_zero
        intro b _
        by_cases hs : law.succeeds i b
        · rw [ite_eq_right ((h b hs) ▸ hy)]
        · simp [conditioned, hi, hs]
    rw [forced pin (earlier_forces i hi), forced later (later_forces i hi)]
  · simp [conditioned, hi, same]

/-- Conditional union of all previous screen failures. Combined with
`earlier_given`, each per-screen estimate may be proved at its own cutoff. -/
theorem joint_passage {β : Type} (checks : Finset β) (passes : β → Draw State → Prop)
    (P : Finset ι) (δ : β → ℝ)
    (failure : ∀ b ∈ checks, pin.given (fun x => ¬passes b x) P ≤ δ b)
    (total : ∑ b ∈ checks, δ b ≤ 1 / 2) :
    1 / 2 ≤ pin.given (fun x => ∀ b ∈ checks, passes b x) P := by
  let q := pin.conditioned P
  let E := fun x => ∀ b ∈ checks, passes b x
  have h := (q.prob_union checks (fun b x => ¬passes b x)).trans
    ((Finset.sum_le_sum fun b hb => (pin.conditioned_prob P _).le.trans (failure b hb)).trans total)
  have complement : q.prob E + q.prob (fun x => ∃ b ∈ checks, ¬passes b x) = 1 := by
    unfold prob mean
    rw [← Finset.sum_add_distrib, ← q.mass_unit]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : E x
    · have no : ¬ ∃ b ∈ checks, ¬passes b x := fun ⟨b, hb, hn⟩ => hn (hx b hb)
      simp [ind, hx, no]
    · have yes : ∃ b ∈ checks, ¬passes b x := by
        by_contra! no
        exact hx no
      simp [ind, hx, yes]
  have hgood : 1 / 2 ≤ q.prob E := by linarith only [h, complement]
  rw [pin.conditioned_prob] at hgood
  exact hgood

/-- Appendix A.2. A single extra independent pin multiplies the cost of a
prescription. This covers the case where the already prescribed keys
cover the test but one of their site pins was left unprescribed. -/
theorem weight_le_missing_pin {T F : Finset ι} {i : ι} (sub : T ⊆ F) (hi : i ∈ F) (fresh : i ∉ T) :
    pin.weight F ≤ pin.weight T * pin.odds i := by
  have hm : pin.weight F ≤ pin.weight (insert i T) := by
    rw [← pin.prob_present, ← pin.prob_present]
    apply pin.prob_mono
    exact fun _ h _ hmem => h _ (Finset.insert_subset hi sub hmem)
  exact hm.trans_eq (by rw [weight, Finset.prod_insert fresh, mul_comm]; rfl)

/-- Appendix A.2, equation `journal-extensions`. If a passing extension
needs an exceptional old-coverage event, an unprescribed rank pin on
the prefix, or the unprescribed permission at the first new site, sum
their costs and multiply by the bounded number of passing extensions.
The set `fresh` is the list of rank and permission pins in the last two cases. -/
theorem extension_from_triggers {β : Type} (family : Finset β) (full : β → Finset ι)
    (passes : β → Draw State → Prop) (T fresh : Finset ι) (dis : Disjoint T fresh)
    (N : ℕ) (blocked : Draw State → Prop) (threshold : ℝ)
    (hpass : ∀ B ∈ family, pin.weight (full B) / 2 ≤ pin.prob (passes B))
    (hcount : ∀ x, (family.filter (fun B => passes B x)).card ≤ N)
    (hnecessary : ∀ B ∈ family, ∀ x, passes B x → pin.present T x ∧
      (blocked x ∨ ∃ i ∈ fresh, pin.succeeds i (x i)))
    (hblocked : pin.given blocked T ≤ threshold) :
    (∑ B ∈ family, pin.weight (full B)) ≤
      2 * N * (threshold + ∑ i ∈ fresh, pin.odds i) * pin.weight T := by
  let any := fun x : Draw State => ∃ i ∈ fresh, pin.succeeds i (x i)
  have hgiven : pin.given any T = pin.prob any := by
    apply pin.given_away T
    intro x y agree
    constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, agree i (fun ht => Finset.disjoint_left.mp dis ht hi) ▸ h⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, (agree i (fun ht => Finset.disjoint_left.mp dis ht hi)).symm ▸ h⟩
  have hany : pin.prob any ≤ ∑ i ∈ fresh, pin.odds i := by
    apply (pin.prob_union fresh (fun i x => pin.succeeds i (x i))).trans_eq
    apply Finset.sum_congr rfl
    intro i _
    have he : pin.present {i} = (fun x => pin.succeeds i (x i)) := by
      funext x
      apply propext
      simp [present]
    rw [← he, pin.prob_present]
    simp [weight]
  have total : pin.given (fun x => blocked x ∨ any x) T ≤ threshold + ∑ i ∈ fresh, pin.odds i := by
    have h := (pin.conditioned T).prob_or blocked any
    simp_rw [pin.conditioned_prob] at h
    exact h.trans (add_le_add hblocked (hgiven.trans_le hany))
  have ht := pin.extension_from_count family full passes T N (fun x => blocked x ∨ any x) hpass hcount
    (fun B hB x hx => (hnecessary B hB x hx).symm)
  exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left total (by positivity))
    (pin.weight_positive T).le)

end Pins

section CutPins

variable {Key Site : Type}

/-- Appendix A.2. A cut needs one rank pin per key and one permission pin
per occupied site. The two sorts of pins have disjoint indices. -/
def cutPins (site : Key → Site) (B : Finset Key) : Finset (Key ⊕ Site) :=
  B.image Sum.inl ∪ (B.image site).image Sum.inr

@[simp] theorem rankPin_mem (site : Key → Site) (B : Finset Key) (g : Key) :
    Sum.inl g ∈ cutPins site B ↔ g ∈ B := by
  simp [cutPins, Finset.mem_image]

theorem cutPins_injective (site : Key → Site) : Function.Injective (cutPins site) := by
  intro B D eq
  ext g
  rw [← rankPin_mem site B g, ← rankPin_mem site D g, eq]

theorem cutPins_subset (site : Key → Site) {B D : Finset Key} (h : B ⊆ D) :
    cutPins site B ⊆ cutPins site D :=
  Finset.union_subset_union (Finset.image_mono Sum.inl h) (Finset.image_mono Sum.inr (Finset.image_mono site h))

theorem cutPins_proper (site : Key → Site) {B D : Finset Key} (h : B ⊂ D) :
    cutPins site B ⊂ cutPins site D :=
  Finset.ssubset_iff_subset_ne.mpr ⟨cutPins_subset site h.subset, fun eq => h.ne (cutPins_injective site eq)⟩

theorem cutPins_card (site : Key → Site) (B : Finset Key) : (cutPins site B).card ≤ 2 * B.card := by
  unfold cutPins
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans Finset.card_image_le))

variable {State : Key ⊕ Site → Type} [∀ i, Fintype (State i)]
  (law : Pins (Key ⊕ Site) State) (site : Key → Site)

/-- Appendix A.3, the intersecting-pair case. A fixed shared key costs one
rank pin. The possibility of an exact pin-set match adds at most that pin's
own weight to the strict-extension estimate. -/
theorem mass_through_key (family : Finset (Finset Key)) {ε : ℝ}
    (extensions : ∀ T : Finset (Key ⊕ Site), T.Nonempty →
      (∑ B ∈ family.filter (fun B => T ⊂ cutPins site B), law.weight (cutPins site B)) ≤ ε * law.weight T)
    (g : Key) : (∑ B ∈ family.filter (g ∈ ·), law.weight (cutPins site B)) ≤ (1 + ε) * law.odds (Sum.inl g) := by
  have h := law.assignment_spread family (cutPins site) (cutPins site) (cutPins_injective site).injOn
    (fun _ _ => Finset.Subset.rfl) extensions {Sum.inl g} (Finset.singleton_nonempty _)
  have filter_eq : family.filter (fun B => ({Sum.inl g} : Finset (Key ⊕ Site)) ⊆ cutPins site B) =
      family.filter (g ∈ ·) := by
    ext B
    simp [Finset.singleton_subset_iff]
  rw [filter_eq, Pins.weight, Finset.prod_singleton] at h
  exact h

variable [Fintype (Key ⊕ Site)]

/-- Appendix A.3. Assign each cut to a proper subset that suffices for cover
from a fixed key. The strict pin-extension factor passes directly to the
weight of the corresponding family. -/
theorem mass_of_proper_assignments (family : Finset (Finset Key)) (assigned : Finset Key → Finset Key)
    {ε : ℝ} (nonnegative : 0 ≤ ε) {K : ℕ} (maxSize : ∀ B ∈ family, B.card ≤ K)
    (proper : ∀ B ∈ family, assigned B ⊂ B)
    (extensions : ∀ T : Finset (Key ⊕ Site), T.Nonempty →
      (∑ B ∈ family.filter (fun B => T ⊂ cutPins site B), law.weight (cutPins site B)) ≤ ε * law.weight T)
    (E : Pins.Draw State → Prop) (small : law.prob E ≤ 1 / 4)
    (passage : ∀ B ∈ family, 1 / 2 ≤ law.given E (cutPins site (assigned B))) :
    (∑ B ∈ family, law.weight (cutPins site B)) ≤ 16 * ((2 : ℝ) ^ (2 * K) - 1) * ε * law.prob E := by
  apply law.fixed_key_mass family (cutPins site) (cutPins site ∘ assigned) ?_ nonnegative ?_ E small passage
  · intro B hB
    exact (cutPins_card site (assigned B)).trans (Nat.mul_le_mul_left _
      ((Finset.card_le_card (proper B hB).subset).trans (maxSize B hB)))
  · exact law.proper_assignment_spread family (cutPins site) (cutPins site ∘ assigned)
      (fun B hB => cutPins_proper site (proper B hB)) extensions

end CutPins


/-- The finite rank grid records the mass below each successive cutoff.
Indices between zero and `h+1` run from mass one down to mass zero. -/
structure RankGrid (h : ℕ) where
  below : ℕ → ℝ
  decreasing : Antitone below
  start : below 0 = 1
  finish : below (h + 1) = 0

namespace RankGrid

private theorem telescoping (below : ℕ → ℝ) (n r : ℕ) (hr : r ≤ n) :
    (∑ b : Fin n, if r ≤ b.val then below b.val - below (b.val + 1) else 0) = below r - below n := by
  induction n with
  | zero =>
    have he : r = 0 := Nat.eq_zero_of_le_zero hr
    simp [he]
  | succ n ih =>
    by_cases h : r ≤ n
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, h, ite_eq_left]
      rw [ih h]
      ring
    · have eq : r = n + 1 := Nat.le_antisymm hr (Nat.succ_le_of_lt (lt_of_not_ge h))
      subst r
      rw [sub_self]
      apply Finset.sum_eq_zero
      intro b _
      exact ite_eq_right (Nat.not_le.mpr b.isLt)

variable {h : ℕ} (grid : RankGrid h)

/-- Bin `b` consists of ranks passing cutoff `b` and missing cutoff `b+1`. -/
def rankMass (b : Fin (h + 1)) : ℝ := grid.below b.val - grid.below (b.val + 1)

theorem rankMass_nonnegative (b : Fin (h + 1)) : 0 ≤ grid.rankMass b :=
  sub_nonneg.mpr (grid.decreasing (Nat.le_succ _))

theorem rank_cdf (r : ℕ) (hbound : r ≤ h + 1) :
    (∑ b : Fin (h + 1), if r ≤ b.val then grid.rankMass b else 0) = grid.below r := by
  unfold rankMass
  rw [telescoping _ _ _ hbound, grid.finish, sub_zero]

theorem rankMass_total : ∑ b : Fin (h + 1), grid.rankMass b = 1 := by
  have e := grid.rank_cdf 0 (Nat.zero_le _)
  simpa [grid.start] using e

/-- A coordinate stores a rank bin or a permission bit, according to its tag. -/
def Coordinate (Key Site : Type) (h : ℕ) : Key ⊕ Site → Type
  | .inl _ => Fin (h + 1)
  | .inr _ => Bool

instance {Key Site : Type} (i : Key ⊕ Site) : Fintype (Coordinate Key Site h i) := by
  cases i <;> unfold Coordinate <;> infer_instance

variable {Key Site : Type} (permit : Site → ℝ)

/-- The finite product for a round. Passing the numerical cutoff tests the
stored bin while the atom distribution is shared across all rounds. -/
def law (permit_pos : ∀ j, 0 < permit j) (permit_le : ∀ j, permit j ≤ 1)
    (r : ℕ) (r_le : r ≤ h + 1) (r_pos : 0 < grid.below r) : Pins (Key ⊕ Site) (Coordinate Key Site h) where
  atom
    | .inl _, b => grid.rankMass b
    | .inr j, bit => if (bit : Bool) = true then permit j else 1 - permit j
  nonnegative := by
    rintro (i | j) b
    · exact grid.rankMass_nonnegative b
    · change 0 ≤ (if (b : Bool) = true then permit j else 1 - permit j)
      split
      · exact (permit_pos j).le
      · exact sub_nonneg.mpr (permit_le j)
  unit := by
    rintro (i | j)
    · exact grid.rankMass_total
    · change (∑ bit : Bool, if bit = true then permit j else 1 - permit j) = 1
      simp [Fintype.univ_bool]
  succeeds
    | .inl _, b => r ≤ (b : Fin (h + 1)).val
    | .inr _, bit => (bit : Bool) = true
  positive := by
    rintro (i | j)
    · change 0 < ∑ b : Fin (h + 1), if r ≤ b.val then grid.rankMass b else 0
      rw [grid.rank_cdf r r_le]
      exact r_pos
    · change 0 < ∑ bit : Bool, if bit = true then (if bit = true then permit j else 1 - permit j) else 0
      simpa [Fintype.univ_bool] using permit_pos j

variable [Fintype (Key ⊕ Site)]

/-- Reading every previous rank comparison and the permission bit. A rank
pin at a tighter cutoff sets all older comparison bits to true. -/
def observe (r : ℕ) : (i : Key ⊕ Site) → Coordinate Key Site h i → (Fin (r + 1) → Bool)
  | .inl _, b => fun j => decide (j.val ≤ (b : Fin (h + 1)).val)
  | .inr _, bit => fun _ => bit

omit [Fintype (Key ⊕ Site)] in
private theorem succeeds_observe (permit_pos : ∀ j, 0 < permit j) (permit_le : ∀ j, permit j ≤ 1)
    {earlier r : ℕ} (order : earlier ≤ r) (r_le : r ≤ h + 1) (r_pos : 0 < grid.below r)
    (i : Key ⊕ Site) (b : Coordinate Key Site h i)
    (success : (grid.law permit permit_pos permit_le r r_le r_pos).succeeds i b) :
    observe earlier i b = fun _ => true := by
  funext j
  cases i with
  | inl i =>
    have hb : r ≤ (b : Fin (h + 1)).val := success
    have hj : j.val ≤ earlier := Nat.lt_succ_iff.mp j.isLt
    exact decide_eq_true (hj.trans (order.trans hb))
  | inr i =>
    exact success

/-- Appendix A.2. A concrete finite grid of rank bins realizes the assertion
that prescribing finer ranks has the same effect on earlier comparisons as
prescribing the earlier rank pins. -/
theorem earlier_screen_given (permit_pos : ∀ j, 0 < permit j) (permit_le : ∀ j, permit j ≤ 1)
    {earlier now : ℕ} (order : earlier ≤ now) (now_le : now ≤ h + 1) (now_pos : 0 < grid.below now)
    (P : Finset (Key ⊕ Site)) (E : ((Key ⊕ Site) → Fin (earlier + 1) → Bool) → Prop) :
    let lawOld : Pins (Key ⊕ Site) (Coordinate Key Site h) :=
      grid.law permit permit_pos permit_le earlier (order.trans now_le) (now_pos.trans_le (grid.decreasing order))
    let lawNew : Pins (Key ⊕ Site) (Coordinate Key Site h) := grid.law permit permit_pos permit_le now now_le now_pos
    lawOld.given (fun x => E (fun i => observe earlier i (x i))) P =
      lawNew.given (fun x => E (fun i => observe earlier i (x i))) P := by
  intro lawOld lawNew
  apply lawOld.earlier_given lawNew P (observe earlier) E (fun _ _ => true)
  · rintro (i | j) b <;> rfl
  · intro i _ b success
    exact grid.succeeds_observe permit permit_pos permit_le le_rfl _ _ i b success
  · intro i _ b success
    exact grid.succeeds_observe permit permit_pos permit_le order now_le now_pos i b success

end RankGrid

end HirschJournal.AppendixA2
