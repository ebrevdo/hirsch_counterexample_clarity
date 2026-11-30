import HirschJournal.ScheduledTower

/-!
# Exact service of the scheduler assembled on the prescribed marked queries

The completed scheduled tower supplies all numerical vertex conditions.
The input geometry selects the actual query times and raises. One
compiled row system serves every query of this one tower.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout.Panel

variable {L C Alpha T P Site Bundle : Type} [DecidableEq L]
variable [Fintype L] [Fintype C] [Fintype Alpha] [Fintype T]
variable {h H : ℕ}
variable (resource : System (Letter L Alpha) (h+2*H)) [DecidableEq resource.Coord]
variable (first : L)
variable {shape : Layout.Panel (T := T) (P := P)
  (placed (C := C) (h := h) (H := H) first resource.roots)}
variable {ownerHeight : resource.Coord → ℕ}
variable {plan : ℕ → TimePartition shape.time} {color : P → C}
variable (completed : ScheduledPrefix Site Bundle shape first ownerHeight plan color h h)

local notation "M" => placed (C := C) first resource.roots

/-- The ordered queries, list forest and small raises determine a
complete concrete driver. The installed tower supplies vertex service. -/
def ScheduledPrefix.driverConditions
    (distinct : ((M).map Prod.fst).Nodup)
    (owner : ∀ n ∈ (M), ownerHeight n.1 = n.2.height)
    (unshiftedRoot : (plan h).blocks.knots = ∅)
    (slopeNonneg : 0 ≤ shape.slope)
    (separated : ∀ p c d, c ≠ d → 3 < shape.slope * |shape.probes p c - shape.probes p d|)
    (raise : ProducedClass (M) → C → ℝ)
    (nonneg : ∀ k c, 0 ≤ raise k c) (small : ∀ k c, raise k c ≤ completed.data.built.eta h)
    (time : ∀ p, shape.time p = shape.probes p (color p)) :
    TowerConditions (Site := Site) (Bundle := Bundle) resource first completed.data.built := by
  refine completed.data.conditions resource first distinct (reaches_root first h H resource.roots) owner
    ?_ ?_ slopeNonneg separated raise nonneg small color time ?_
  · change completed.data.built.last.partition.blocks.knots = ∅
    rw [completed.partition]
    exact unshiftedRoot
  · simpa using completed.curvature
  · intro p m hm
    exact completed.colors p m hm (modules_attach (h+2*H) resource.roots (Placement.initial h H) m hm).1

end HirschJournal.Scheduler.Layout.Panel
