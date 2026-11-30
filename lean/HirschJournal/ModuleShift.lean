import HirschJournal.ModuleRows
import HirschJournal.ModuleLocalization

/-!
# The local translation in installed coordinates

Translating each of the four local coordinate types by D/2 translates
each directly produced and propagated output by D. Existing descendant
rows remain unchanged. These are the gains in §4.4's affine localization.
-/

noncomputable section

open scoped BigOperators

namespace HirschJournal.Scheduler

variable {L C D : Type}

/-- Local physical coordinates shift by one half. Child coordinates are fixed. -/
def halfShift : Space L C D
  | .inr (.inr (.inr (.inr _))) => 0
  | _ => 1/2

namespace ModuleData

variable {K T S B : Type} [Fintype L] (data : ModuleData L C D K T S B)

theorem row_gain (r : Row L C K T S B) :
    data.normal r (halfShift : Space L C D) =
      match r with
      | .wFloor _ | .pLink _ | .fLink _ _ | .gLink _ _ => 1/2
      | .pFloor _ | .fFloor _ _ | .gFloor _ _ | .yFloor _ _ => 1
      | .fPair _ _ | .gPair _ _ | .yPair _ _ => 2
      | .price t => ∑ i, data.testWeight t i
      | .signal t => (∑ i, data.signalWeight t i) / 2
      | .child _ => 0 := by
  have hchild : childProjection (halfShift : Space L C D) = 0 := by
    funext i
    rfl
  cases r <;> norm_num [normal, W, P, F, G, propagated, halfShift, wCoord, pCoord, fCoord,
    gCoord, hchild, LinearMap.sum_apply]
  case price t =>
    apply Finset.sum_congr rfl
    intro i _
    ring
  case signal t =>
    simp only [one_mul, div_eq_mul_inv, Finset.sum_mul]

/-- Normal values change by shift times the actual row gain. -/
theorem translated_row (r : Row L C K T S B) (x : Space L C D) (Dshift : ℝ) :
    data.normal r (x + Dshift • halfShift) =
      data.normal r x + Dshift * data.normal r halfShift := by
  simp

/-- Every installed local row has positive gain. Descendant rows are
installed at their own heights and are excluded here. -/
theorem row_gain_positive (r : Row L C K T S B) (localRow : ∀ b, r ≠ .child b)
    (price : ∀ t, 0 < ∑ i, data.testWeight t i)
    (signal : ∀ t, 0 < ∑ i, data.signalWeight t i) :
    0 < data.normal r halfShift := by
  rw [data.row_gain]
  cases r <;> try norm_num
  case price t => exact price t
  case signal t => exact signal t
  case child b => exact False.elim (localRow b rfl)

end ModuleData

end HirschJournal.Scheduler
