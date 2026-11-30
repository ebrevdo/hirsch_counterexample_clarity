import HirschJournal.MainStatement
import HirschJournal.StageConstruction

/-!
# The headline implication from the geometric invocations (§§1, 2, 6)

For a fixed accuracy, the site alphabet and local constants come before
the power of L. The verified stage recursion and cap then give the exact
proposition of Theorem 1.1 from the geometric invocation premise.
-/

noncomputable section

namespace HirschJournal.StageBudget

open Filter

/-- The local geometric assembly at a fixed accuracy provides one fixed
site alphabet and constants, together with data along powers of L. -/
structure GeometryAtAccuracy (k r : ℕ) where
  Label : Type
  [labels : Fintype Label]
  nonemptyLabels : 1 ≤ Fintype.card Label
  L : ℕ
  largeL : 2 ≤ L
  labelBudget : ((20 * Fintype.card Label : ℕ) : ℝ) ≤ (L : ℝ) ^ (4 / (r : ℝ))
  extra : ℕ
  signal : ℕ
  ordinary : ℕ
  full : ∀ j : ℕ, Fin ((L^j)^(k+2)) → Episode
  separated : ∀ j, Episode.Separated (full j)
  invokes : ∀ᶠ j : ℕ in atTop, let Q := L^j
    Geometry Label (Q^(k+2)*Q) Q ((k+3)*j) extra signal ordinary (full j)

attribute [instance] GeometryAtAccuracy.labels

/-- The exact manuscript proposition follows if the single-call geometry
is available at each accuracy. All recursively requested systems and the
ordinary geometric distance at the cap are conclusions of the Lean proof. -/
theorem manuscript_theorem_of_geometry
    (assemble : ∀ k ≥ 1, ∀ r ≥ 2, Nonempty (GeometryAtAccuracy k r)) :
    ManuscriptTheorem := by
  intro k hk threshold
  obtain ⟨r, hr, small⟩ := choose_accuracy k
  obtain ⟨scale⟩ := assemble k hk r hr
  have hard := eventual_hard_system_of_geometry scale.largeL scale.nonemptyLabels
    scale.labelBudget small scale.full scale.separated scale.invokes
  have large : ∀ᶠ j : ℕ in atTop, threshold ≤ (scale.L^j)^(k+2) := by
    filter_upwards [Filter.eventually_ge_atTop threshold] with j hj
    have hL : 0 < scale.L := (by decide : 0 < 2).trans_le scale.largeL
    have hQpos : 0 < scale.L^j := Nat.pow_pos hL
    calc
      _ ≤ j := hj
      _ ≤ scale.L^j := (Nat.lt_pow_self scale.largeL).le
      _ = (scale.L^j)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hQpos (by omega)
  obtain ⟨j, hsys, hscale⟩ := (hard.and large).exists
  obtain ⟨system, _, hardCrossings, rows⟩ := hsys
  exact ⟨(scale.L^j)^(k+2), hscale,
    counterexample_of_system system (scale.separated j) hardCrossings rows⟩

end HirschJournal.StageBudget
