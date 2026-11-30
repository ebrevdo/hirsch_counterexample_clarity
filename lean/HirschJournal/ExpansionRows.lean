import HirschJournal.FixedPolygon
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Installing the polygon inequalities as actual rows (§§3, 6)

An affine expansion is read as a blocking row by separating its time part
from its transverse coefficients. Only entries with positive weight need
representative choices. This gives the product over the support in the
resource row count.
-/

noncomputable section

open AffineMap Set
open scoped BigOperators

namespace HirschJournal.ExpansionRows

variable {I J : Type*} [Fintype I] [Fintype J]

/-- §3. The coefficient of a transverse coordinate in an affine slack. -/
def coefficient (f : Point I →ᵃ[ℝ] ℝ) (i : I) : ℝ :=
  f.linear (0,Pi.basisFun ℝ I i)

/-- §3. Split off the physical time part of an affine inequality. -/
def install (f : Point I →ᵃ[ℝ] ℝ) (nonneg : ∀ i, 0 ≤ coefficient f i)
    (nonzero : ∃ i, 0 < coefficient f i) : BlockingRow I where
  coefficients := coefficient f
  nonneg_coefficients := nonneg
  exists_pos_coefficient := nonzero
  bound := -(f.comp (LinearMap.inl ℝ ℝ (I → ℝ)).toAffineMap)

theorem install_slack (f : Point I →ᵃ[ℝ] ℝ) (nonneg nonzero) (p : Point I) :
    (install f nonneg nonzero).slack p = f p := by
  rw [BlockingRow.slack_eq_sum]
  have transverse : f.linear (0,p.2) = ∑ i, coefficient f i * p.2 i := by
    let g := f.linear.comp (LinearMap.inr ℝ ℝ (I → ℝ))
    change g p.2 = _
    conv_lhs => rw [← (Pi.basisFun ℝ I).sum_repr p.2]
    simp only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have same := f.map_vadd (p.1,0) ((0,p.2) : Point I)
  change f ((0,p.2)+(p.1,0)) = f.linear (0,p.2) + f (p.1,0) at same
  rw [show ((0,p.2)+(p.1,0) : Point I) = p by ext <;> simp] at same
  change ∑ i, coefficient f i * p.2 i - (- f (p.1,0)) = f p
  rw [sub_neg_eq_add, ← transverse, same]

theorem coefficient_sum (w : J → ℝ) (entries : J → Point I →ᵃ[ℝ] ℝ)
    (offset : ℝ) (i : I) :
    coefficient (AffineMap.const ℝ (Point I) offset + ∑ j, w j • entries j) i =
      ∑ j, w j * coefficient (entries j) i := by
  classical
  have sum (s : Finset J) : coefficient (∑ j ∈ s, w j • entries j) i =
      ∑ j ∈ s, w j * coefficient (entries j) i := by
    induction s using Finset.induction_on with
    | empty => simp [coefficient]
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      change ((w j • entries j).linear (0,Pi.basisFun ℝ I i)) + _ = _
      rw [← ih]
      rfl
  simpa [coefficient,AffineMap.add_linear] using sum Finset.univ

/-- §6. A row makes one choice for each positive-weight entry. -/
def Choices (w : J → ℝ) (E : J → Type*) := (j : {j // 0 < w j}) → E j.val

instance {w : J → ℝ} {E : J → Type*} [∀ j, Fintype (E j)] : Fintype (Choices w E) := by
  classical
  unfold Choices
  infer_instance

/-- §6. Complete an economical choice arbitrarily at omitted positions. Their
coefficients vanish, so the completed positions do not affect the row. -/
def fill {w : J → ℝ} {E : J → Type*} [∀ j, Nonempty (E j)] (c : Choices w E) (j : J) : E j :=
  if h : 0 < w j then c ⟨j,h⟩ else Classical.choice inferInstance

omit [Fintype I] in
theorem fill_agrees {w : J → ℝ} {E : J → Type*} [∀ j, Nonempty (E j)]
    (nonneg : ∀ j, 0 ≤ w j) (entry : ∀ j, E j → Point I →ᵃ[ℝ] ℝ)
    (offset : Point I →ᵃ[ℝ] ℝ) (choices : ∀ j, E j) :
    weightedExpansion w entry offset (fill (w := w) (fun j => choices j.val)) =
      weightedExpansion w entry offset choices := by
  apply AffineMap.ext
  intro p
  simp only [weightedExpansion_apply,add_right_inj]
  apply Finset.sum_congr rfl
  intro j _
  by_cases active : 0 < w j
  · simp [fill,active]
  · simp [le_antisymm (le_of_not_gt active) (nonneg j)]

/-- §3, “Which rows can be tight?” A coordinate appears in the row exactly
when a positively weighted entry uses it. Thus a supported packet retains
the whole support of every representative that it uses. -/
theorem supported_coefficient {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    (entry : J → Point I →ᵃ[ℝ] ℝ) (positive : ∀ j i, 0 ≤ coefficient (entry j) i)
    (offset : ℝ) (i : I) :
    0 < coefficient (AffineMap.const ℝ (Point I) offset + ∑ j, w j • entry j) i ↔
      ∃ j, 0 < w j ∧ 0 < coefficient (entry j) i := by
  rw [coefficient_sum, Finset.sum_pos_iff_of_nonneg (fun j _ => mul_nonneg (hw j) (positive j i))]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro j
  rw [mul_pos_iff]
  exact or_iff_left (fun neg => (hw j).not_gt neg.1)

/-- §§3 and 6. Make the actual finite family of blocking rows. Its indexing
type counts choices only on the supported entries. -/
def packetRow {E : J → Type*} [∀ j, Nonempty (E j)] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (entry : ∀ j, E j → Point I →ᵃ[ℝ] ℝ)
    (nonneg : ∀ j e i, 0 ≤ coefficient (entry j e) i)
    (used : ∃ j, 0 < w j ∧ ∀ e, ∃ i, 0 < coefficient (entry j e) i)
    (offset : ℝ) (c : Choices w E) : BlockingRow I := by
  let chosen j := entry j (fill c j)
  let f := AffineMap.const ℝ (Point I) offset + ∑ j, w j • chosen j
  apply install f
  · intro i
    rw [show coefficient f i = _ from coefficient_sum w chosen offset i]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (nonneg ..)
  · obtain ⟨j, active, uses⟩ := used
    obtain ⟨i, hi⟩ := uses (fill c j)
    exact ⟨i,(supported_coefficient hw chosen (fun j i => nonneg ..) offset i).mpr ⟨j,active,hi⟩⟩

theorem packetRow_slack {E : J → Type*} [∀ j, Nonempty (E j)] (w : J → ℝ) (hw)
    (entry : ∀ j, E j → Point I →ᵃ[ℝ] ℝ) (nonneg used) (offset : ℝ) (c : Choices w E)
    (p : Point I) :
    (packetRow w hw entry nonneg used offset c).slack p =
      weightedExpansion w entry (AffineMap.const ℝ (Point I) offset) (fill c) p :=
  install_slack _ _ _ _

theorem choice_count {E : J → Type*} [∀ j, Fintype (E j)] (w : J → ℝ) :
    Fintype.card (Choices w E) = ∏ j : {j // 0 < w j}, Fintype.card (E j.val) := by
  classical
  exact Fintype.card_pi

end HirschJournal.ExpansionRows
