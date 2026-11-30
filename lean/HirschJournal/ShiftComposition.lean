import HirschJournal.LowerTranslations
import HirschJournal.TemporalInstallation

/-! The installed offsets are exactly the disjoint height translations. -/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout

variable {Client L C : Type}

/-- The next installation adds precisely the new level to the physical
shift vector, leaving earlier and future levels untouched. -/
theorem prior_shift_successor (ownerHeight : Client → ℕ) (shift : ℕ → ℝ) (height : ℕ) :
    shiftVector (L := L) (C := C) ownerHeight (priorShift shift (height+1)) =
      shiftVector ownerHeight (priorShift shift height) +
        shift height • heightDirection ownerHeight height := by
  funext i
  obtain ⟨client,slot⟩ := i
  by_cases he : ownerHeight client = height
  · cases slot <;> simp [shiftVector, priorShift, heightDirection, he, div_eq_mul_inv]
  · have hsame : ownerHeight client < height+1 ↔ ownerHeight client < height := by omega
    cases slot <;> simp [shiftVector, priorShift, heightDirection, he, hsame]

/-- Initially no scheduler coordinate has been translated. -/
theorem prior_shift_zero (ownerHeight : Client → ℕ) (shift : ℕ → ℝ) :
    shiftVector (L := L) (C := C) ownerHeight (priorShift shift 0) = 0 := by
  funext i
  obtain ⟨client,slot⟩ := i
  cases slot <;> simp [shiftVector, priorShift]

end HirschJournal.Scheduler.Layout

namespace HirschJournal.Scheduler.Localization

/-- The unique root block has no intervening knots. -/
theorem single_block_no_knots (blocks : Blocks 1) : blocks.knots = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  have he := i.property
  omega

/-- Choosing zero quadratic curvature at the unshifted root gives zero
translation throughout its block. -/
theorem root_shift_zero (blocks : Blocks 1) (M x : ℝ) :
    shift blocks.knots M 0 x = 0 := by
  rw [single_block_no_knots]
  simp [shift, hingeSum]

end HirschJournal.Scheduler.Localization
