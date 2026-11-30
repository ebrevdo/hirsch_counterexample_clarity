import HirschJournal.AllWindows
import HirschJournal.SingleWindow
import HirschJournal.NativeHeadline

/-!
# The polynomial Hirsch counterexample (Theorem 1.1)

Appendix A supplies a common marking law on each ordered window. Section 5
uses those laws to choose numerical states for any required accuracy. The
geometric construction in §§2–4 and the count in §6 then produce the two
vertices of the capped polytope.
-/

namespace HirschJournal

/-- Lemma 4.1. The numerical states and label bound are available at
arbitrarily large site counts, uniformly over subsequent ordered grids. -/
theorem arbitrarily_large_numerical_states {r : ℕ} (hr : 2 ≤ r) (minimum : ℕ) :
    ∃ data : NativeStates.AccuracyNumbers r, minimum ≤ data.L := by
  apply NativeStates.TermLegs.accuracyNumbers_from_windows_above hr minimum
  intro scale small n w boundaries
  exact scale.window boundaries small

/-- Theorem 1.1. For every integer exponent `k ≥ 1` and arbitrarily large
`N`, a bounded convex polytope has at most `N²` facets and two vertices
whose edge distance is at least `N^(k+1)`. -/
theorem polynomial_hirsch_counterexample : ManuscriptTheorem := by
  apply StageBudget.manuscript_theorem_of_numbers
  intro r hr
  obtain ⟨data,_⟩ := arbitrarily_large_numerical_states hr 0
  exact ⟨data⟩

end HirschJournal
