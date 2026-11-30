import HirschJournal.NumberedSites
import HirschJournal.SubtermMark
import HirschJournal.WitnessCompilation

/-!
# The one-scale law on the ordered hierarchy (§5.1, Appendix A.5)

Once the shared draws give the stated root probability, the term marking
supplies both fields of the paper's one-scale hypothesis. The escape part
uses the actual tree for each outcome and the same rule at every subterm.
-/

noncomputable section
open Classical

namespace HirschJournal.NativeStates.TermLegs

variable {n L slots : ℕ} {w : Block n L} (B : Boundaries w) {Ω : Type} [Fintype Ω]
  (law : FiniteLaw Ω)

/-- The quantitative input to the one-scale result is just the probability
of the concrete two-flag, two-final-key event on an interior root. -/
def Boundaries.windowMarking (keep : Bool → Node n → Bool) (bound : ListBudget (Boundaries.micro w) keep slots)
    (draw : Ω → NamedDecisions n) (E M : ℕ) (turnsFit : L*(E+3)+1 ≤ M) (p : ℝ)
    (density : ∀ {j} (t : Term n j), w.contains j → ¬w.blank j →
      p ≤ law.mass (Finset.univ.filter fun x => termMark B.panel keep bound (draw x) E ⟨j,t.cut w.lower w.upper⟩)) :
    WindowMarking w law p M where
  mark x j t := termMark B.panel keep bound (draw x) E ⟨j,t⟩
  dense := density
  escape x _ t inside blank := by
    obtain ⟨bad,foreign,word,num,path⟩ := B.mark_escape keep bound (draw x) E t inside blank
    exact ⟨bad,foreign,word,num.trans turnsFit,path⟩

/-- An unused block number in the hierarchy has no blank starting layers.
The constant marking realizes its formal fields on the same sample space. -/
def unusedMarking {children depth : ℕ} (hc : 0 < children) (grid : OrderedGrid (children^depth) n)
    (a : Fin depth) (id : ℕ) (absent : ¬(id+1)*children^(a.val+1) ≤ children^depth)
    {p : ℝ} (small : p ≤ 1) (M : ℕ) : WindowMarking (numberedBlock hc grid a id) law p M where
  mark _ _ _ := True
  dense := by
    intro j t _ _
    simpa [FiniteLaw.mass,law.normalized] using small
  escape := by
    intro x j t _ blank
    simp [numberedBlock,absent] at blank

end HirschJournal.NativeStates.TermLegs
