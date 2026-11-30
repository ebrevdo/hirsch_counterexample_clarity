import HirschJournal.NumericalTower
import HirschJournal.TowerDriver

/-!
# The completed numerical tower supplies the driver's service contract

The final inputs describe the placed forest and physical probes, and
the small nonnegative raises. The vertex parameters are already proved
and retained by the finite numerical construction at each height.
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
variable (certified : NumericalPrefix Site Bundle shape first ownerHeight (h+1))

local notation "M" => placed (C := C) first resource.roots

/-- Read the actual uniform scheduler from the completed recursion. -/
def NumericalPrefix.conditions
    (distinct : ((M).map Prod.fst).Nodup)
    (attach : ∀ m ∈ (M), ∃ a ∈ (M), ∃ path, AttachmentChain (M) m a path)
    (owner : ∀ n ∈ (M), ownerHeight n.1 = n.2.height)
    (noKnots : certified.built.last.blocks.knots = ∅) (flat : certified.built.last.κ = 0)
    (slopeNonneg : 0 ≤ shape.slope)
    (separated : ∀ p c d, c ≠ d → 3 < shape.slope * |shape.probes p c - shape.probes p d|)
    (raise : ProducedClass (M) → C → ℝ)
    (nonneg : ∀ k c, 0 ≤ raise k c) (small : ∀ k c, raise k c ≤ certified.built.eta h)
    (probe : P → C) (time : ∀ p, shape.time p = shape.probes p (probe p))
    (colors : ∀ p m, m ∈ (M) → (certified.built.load p m).data.color = probe p) :
    TowerConditions (Site := Site) (Bundle := Bundle) resource first certified.built where
  distinct := distinct
  attach := attach
  owner := owner
  zeroRoot := by simpa using certified.built.root_zero noKnots flat
  slopeNonneg := slopeNonneg
  separated := separated
  raise := raise
  raiseNonneg := nonneg
  raiseSmall := small
  probe := probe
  probeTime := time
  probeColor := colors
  positive p height m hm hh raises := by
    have bound := (modules_attach (h+2*H) resource.roots (Placement.initial h H) m hm).1
    change m.2.height ≤ h at bound
    exact Classical.choice (certified.numbers p height m hm hh (by omega) raises)

end HirschJournal.Scheduler.Layout.Panel
