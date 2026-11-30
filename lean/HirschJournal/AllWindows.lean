import HirschJournal.MarkingScale
import HirschJournal.WindowDensity
import HirschJournal.AccuracyNumbers

/-!
# Uniform marking for the ordered hierarchy (§5.1, Appendix A.5)

Every numbered window with physical sites uses the one-scale experiment.
Unused block indices have no blank starting layer and can use the same
law. The resulting count of possible outcomes is independent of the
ordered probe grid and the number or widths of its layers.
-/

noncomputable section
open Classical

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.NativeStates.TermLegs

open HirschJournal.GateParameters HirschJournal.AppendixA2

namespace MarkingScale

variable (z : MarkingScale)

/-- A one-scale constructor on every block with its actual boundaries. -/
abbrev WindowSupplier :=
  ∀ {n : ℕ} {w : Block n z.sites}, (B : Boundaries w) →
    WindowMarking (Ω:=z.Outcome) w z.measure ((q z.C z.base : ℝ)⁻¹^5) (turnBound z.C z.base)

private theorem density_at_most_one : ((q z.C z.base : ℝ)⁻¹)^5 ≤ 1 := by
  have pos : 0 < q z.C z.base := Nat.pow_pos (Nat.zero_lt_two.trans_le z.large)
  have lower : (1:ℝ) ≤ q z.C z.base := by exact_mod_cast pos
  exact pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans lower)) (inv_le_one_of_one_le₀ lower)

/-- No new experiment is introduced when the number of sites is written
as a power of the manuscript's parameter q. -/
private def numbered_marking (windows : z.WindowSupplier) {children : ℕ} (same : children = z.sites)
    {n depth : ℕ} (grid : OrderedGrid (children^depth) n) (hc : 0 < children) (a : Fin depth) (id : ℕ) :
    WindowMarking (Ω:=z.Outcome) ((grid.hierarchy hc).block a id) z.measure
      ((q z.C z.base : ℝ)⁻¹^5) (turnBound z.C z.base) := by
  subst children
  change WindowMarking (Ω:=z.Outcome) (numberedBlock hc grid a id) z.measure
    ((q z.C z.base : ℝ)⁻¹^5) (turnBound z.C z.base)
  by_cases fits : (id+1)*z.sites^(a.val+1) ≤ z.sites^depth
  · exact windows (numberedBoundaries hc grid a id fits)
  · exact unusedMarking z.measure hc grid a id fits z.density_at_most_one (turnBound z.C z.base)

/-- The same finite law works for every ordered grid and every window at
this scale, including all formal block indices. -/
def uniformMarking (windows : z.WindowSupplier) : UniformMarking z.C (q z.C z.base) where
  outcomes := Fintype.card z.Outcome
  turns := turnBound z.C z.base
  provide depth n grid := by
    refine ⟨z.Outcome,inferInstance,le_rfl,z.measure,fun hc a id => ⟨?_⟩⟩
    exact z.numbered_marking windows (GateParameters.sites z.C z.base) grid hc a id

end MarkingScale

/-- Take a sufficiently large common base, then choose the multiscale
accuracy parameters once for all the physical probe grids. -/
theorem accuracyNumbers_from_windows_above {r : ℕ} (hr : 2 ≤ r) (minimum : ℕ)
    (provide : ∀ z : MarkingScale, (z.base:ℝ)⁻¹ ≤ WindowExperiment.σ z.C/8 → z.WindowSupplier) :
    ∃ data : AccuracyNumbers r, minimum ≤ data.L := by
  let C := max 50 (8*r)
  have Cpos : 0 < C := (Nat.zero_lt_succ 49).trans_le (le_max_left ..)
  obtain ⟨B,w,large,_,power,expLarge,_,small,screens⟩ :=
    WindowExperiment.choose_marking_parameters C Cpos 0
  let z : MarkingScale := ⟨C,B,Cpos,large,screens⟩
  have uniform := z.uniformMarking (provide z small)
  change UniformMarking C (q C B) at uniform
  rw [power] at uniform
  exact numbers_of_marking_above hr (le_max_right ..) expLarge uniform minimum

/-- The instance of Lemma 4.1 consumed by the final geometric recursion. -/
theorem accuracyNumbers_from_windows {r : ℕ} (hr : 2 ≤ r)
    (provide : ∀ z : MarkingScale, (z.base:ℝ)⁻¹ ≤ WindowExperiment.σ z.C/8 → z.WindowSupplier) :
    Nonempty (AccuracyNumbers r) := by
  obtain ⟨data,_⟩ := accuracyNumbers_from_windows_above hr 0 provide
  exact ⟨data⟩

end HirschJournal.NativeStates.TermLegs
