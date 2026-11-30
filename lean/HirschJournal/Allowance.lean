import HirschJournal.Systems

/-!
# Transverse certificates with a variable dimension bound (Appendix B)

The allowance is the dimension left free at fixed time. A move inside
an `s`-face will use allowance `s + 1` after the sum cap is removed.
-/

noncomputable section
open Set

namespace HirschJournal

universe u

/-- The two-direction predicate in the main theorem is the specialization
of the Appendix B predicate to allowance two. -/
theorem qualifiesAt_two {ι Γ : Type u} {R : Type*} [Fintype ι] {h : ℕ}
    (roots : List (Request ι Γ h)) (rows : R → BlockingRow ι) (p : Point ι) :
    QualifiesAt 2 roots rows p ↔ Qualifies roots rows p := Iff.rfl

namespace System

variable {Γ : Type} {h : ℕ}

/-- The Appendix B path cost agrees with the §2 path cost at allowance two. -/
theorem hardAt_two {N : ℕ} (s : System Γ h) (episodes : Fin N → Episode) (cost : ℕ) :
    HardAt 2 s episodes cost ↔ s.Hard episodes cost := Iff.rfl

end System
end HirschJournal
