import HirschJournal.OrderedNumericTower

/-!
# Physical driver read from the ordered completed scheduler

The finite scheduler is already installed when the red floors are
raised. The jitter allowed in the final red bounds is measured against
the root allowance proved by the same numerical construction.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout.Panel

open NativeStates Numerics
open _root_.HirschJournal.Scheduler.Localization

variable {sites h H r b T : ℕ} {C Index A : Type}
variable [Fintype C] [Nonempty C] [Fintype Index] [Fintype A]
local notation "Label" => NativeStates.Label Index r (evaluationAlphabet r b)
variable [DecidableEq (NativeStates.Label Index r (evaluationAlphabet r b))]
variable (q : QueryGeometry sites h C)
variable (resource : System (Letter (NativeStates.Label Index r (evaluationAlphabet r b)) A) (h+2*H))
variable [DecidableEq resource.Coord]
variable (fallback : NativeStates.Label Index r (evaluationAlphabet r b)) (ownerHeight : resource.Coord → ℕ)

local notation "M" => placed (C := C) fallback resource.roots
variable (completed : ScheduledPrefix (Fin sites) (Fin sites × Index)
  (q.shape (ms := placed (C := C) (h := h) (H := H) fallback resource.roots) (Index := Index) (r := r) (b := b) T)
  fallback ownerHeight q.partition Prod.snd h h)

def QueryGeometry.driverConditions
    (distinct : ((M).map Prod.fst).Nodup)
    (owner : ∀ m ∈ (M), ownerHeight m.1 = m.2.height)
    (raise : ProducedClass (M) → C → ℝ)
    (nonneg : ∀ k c, 0 ≤ raise k c) (small : ∀ k c, raise k c ≤ completed.data.built.eta h) :
    TowerConditions (Site := Fin sites) (Bundle := Fin sites × Index) resource fallback completed.data.built :=
  completed.driverConditions resource fallback distinct owner
    (root_knots_empty q.base q.episode q.sorted q.inside) q.slope_pos.le q.slope_separates
    raise nonneg small (fun _ => rfl)

end HirschJournal.Scheduler.Layout.Panel
