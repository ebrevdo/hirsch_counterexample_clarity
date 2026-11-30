import HirschJournal.SchedulerNormals

/-!
# The root red rows and constant pair rows

The physical output normals become exactly the red rows given to the
polygon driver. Their constant pair rows give a two-color gap throughout
the slab, with the red rows erased.
-/

noncomputable section

open Set AffineMap

namespace HirschJournal.Scheduler

variable {I K Color : Type} [Fintype I]

/-- A homogeneous family of actual physical outputs of a module root. -/
structure Outputs (I K Color : Type) where
  value : K → Color → (I → ℝ) →ₗ[ℝ] ℝ
  positive : ∀ k c y, 0 ≤ y → 0 ≤ value k c y
  uses : ∀ k c, ∃ y, 0 < value k c y

namespace Outputs

variable (family : Outputs I K Color)

private def constantRow (normal : (I → ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ y, 0 ≤ y → 0 ≤ normal y) (huses : ∃ y, 0 < normal y)
    (bound : ℝ) : BlockingRow I where
  coefficients := coefficient normal
  nonneg_coefficients := coefficient_nonnegative normal hpos
  exists_pos_coefficient := by
    obtain ⟨y, hy⟩ := huses
    exact coefficient_used_of_pos normal hpos hy
  bound := AffineMap.const ℝ ℝ bound

private theorem constant_slack (normal : (I → ℝ) →ₗ[ℝ] ℝ) (hpos huses) (bound : ℝ)
    (p : Point I) : (constantRow normal hpos huses bound).slack p = normal p.2 - bound := by
  rw [BlockingRow.slack_eq_sum]
  change Localization.evaluate (coefficient normal) p.2 - bound = _
  rw [evaluate_coefficient]

/-- The raised red output is the actual representative used by the driver. -/
def red (k : K) (c : Color) (raise : ℝ) : BlockingRow I :=
  constantRow (family.value k c) (family.positive k c) (family.uses k c) raise

theorem red_slack (k : K) (c : Color) (raise : ℝ) (p : Point I) :
    (family.red k c raise).slack p = family.value k c p.2 - raise :=
  constant_slack _ _ _ _ _

omit [Fintype I] in
private theorem nonnegative_sum (v w : (I → ℝ) →ₗ[ℝ] ℝ)
    (hv : ∀ y, 0 ≤ y → 0 ≤ v y) (hw : ∀ y, 0 ≤ y → 0 ≤ w y) :
    ∀ y, 0 ≤ y → 0 ≤ (v + w) y :=
  fun y hy => add_nonneg (hv y hy) (hw y hy)

/-- One constant ordinary pair bound for each class and distinct color pair. -/
def pair (gap : ℝ) (k : K) (c : ColorPair Color) : BlockingRow I :=
  constantRow (family.value k c.val.1 + family.value k c.val.2)
    (nonnegative_sum _ _ (family.positive k _) (family.positive k _))
    (by
      obtain ⟨i, hi⟩ := coefficient_used_of_pos _ (family.positive k c.val.1)
        (Classical.choose_spec (family.uses k c.val.1))
      refine ⟨Pi.basisFun ℝ I i, ?_⟩
      exact add_pos_of_pos_of_nonneg hi (coefficient_nonnegative _ (family.positive k c.val.2) _))
    gap

theorem pair_slack (gap : ℝ) (k : K) (c : ColorPair Color) (p : Point I) :
    (family.pair gap k c).slack p = family.value k c.val.1 p.2 + family.value k c.val.2 p.2 - gap :=
  constant_slack _ _ _ _ _

/-- The ordinary pair inequalities alone forbid simultaneously small
slacks for two raised representatives of a class. -/
theorem one_small_per_pair {gap threshold : ℝ} {k : K} {c : ColorPair Color}
    {raise₁ raise₂ : ℝ} {p : Point I}
    (feasible : 0 ≤ (family.pair gap k c).slack p)
    (small : raise₁ + raise₂ + 2 * threshold < gap) :
    ¬((family.red k c.val.1 raise₁).slack p ≤ threshold ∧
      (family.red k c.val.2 raise₂).slack p ≤ threshold) := by
  rw [family.pair_slack] at feasible
  rw [family.red_slack, family.red_slack]
  rintro ⟨h₁, h₂⟩
  linarith

end Outputs

end HirschJournal.Scheduler
