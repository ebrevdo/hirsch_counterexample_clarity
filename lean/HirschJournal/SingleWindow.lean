import HirschJournal.PhysicalGateBounds
import HirschJournal.WindowDensity

/-!
# The one-scale marking theorem (§5.1 and Appendix A)

The distribution, deterministic witness lists, and marking rule are now
fixed for the whole window. The good-depth count and the two gate
estimates give the probability at each genuine interior. The physical
escape theorem applies to every draw and every blank starting layer.
-/

noncomputable section
open Classical


namespace HirschJournal.NativeStates.TermLegs.MarkingScale

open HirschJournal.Marking Board HirschJournal.AppendixA2 HirschJournal.GateParameters
variable (z : MarkingScale) {n : ℕ} {w : Block n z.sites} (B : Boundaries w)

attribute [local instance 10000] Classical.propDecidable in
/-- The quantitative bound at any genuine interior subterm that fits the window. -/
theorem root_density (small : (z.base:ℝ)⁻¹ ≤ WindowExperiment.σ z.C/8) (a : Node n)
    (fit : B.panel.Fits a.term) (mid : Boundaries.micro w a.layer) :
    ((q z.C z.base : ℝ)⁻¹)^5 ≤ z.measure.mass (Finset.univ.filter fun o =>
      termMark B.panel (z.keep B) (z.limited B) (z.draw B o) z.budgetE a) := by
  let marked := fun o : z.Outcome => termMark B.panel (z.keep B) (z.limited B) (z.draw B o) z.budgetE a
  exact WindowExperiment.mark_density z.cap_positive z.rankLaw z.C z.base z.positive z.large small
    (z.Good B a fit) (z.survivalEvent B a) (z.flagged B a) marked (z.keyEvent B a fit)
    (goodAt_card (slots:=z.slots) B z.settings z.last z.budgetE a fit (z.keep B))
    (fun d hd => z.root_survives B a fit d hd mid) (z.rare_miss B a mid)
    (fun d bits gd _ _ => z.rank_passes B a fit d gd bits mid)
    (fun d bits r _ left right result => z.flag_mark B a fit d bits r mid left right result)

theorem turn_reserve : z.sites*(z.budgetE+3)+1 ≤ turnBound z.C z.base := by
  have positive : 0 < z.base := by have := z.large; omega
  have many : 1 ≤ z.sites := Nat.pow_pos (Nat.pow_pos positive)
  unfold turnBound
  rw [GateParameters.sites]
  calc
    _ ≤ z.sites*(z.budgetE+3)+z.sites := Nat.add_le_add_left many _
    _ = (z.budgetE+4)*z.sites := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by change budget z.C (rounds z.C-1)+3+4 ≤ budget z.C (rounds z.C-1)+9; omega)

attribute [local instance 10000] Classical.propDecidable in
/-- The actual finite marking required for one ordered window. -/
def window (small : (z.base:ℝ)⁻¹ ≤ WindowExperiment.σ z.C/8) :
    WindowMarking w z.measure (((q z.C z.base:ℕ):ℝ)⁻¹^5) (turnBound z.C z.base) :=
  B.windowMarking z.measure (z.keep B) (z.limited B) (z.draw B) z.budgetE (turnBound z.C z.base) z.turn_reserve _
    (fun t contains nonblank => z.root_density B small ⟨_,t.cut w.lower w.upper⟩ (B.cut_fits t contains)
      ⟨contains,nonblank⟩)

end HirschJournal.NativeStates.TermLegs.MarkingScale
