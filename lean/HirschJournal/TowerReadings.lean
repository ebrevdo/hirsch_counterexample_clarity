import HirschJournal.PanelTower
import HirschJournal.RedSliceEquality
import HirschJournal.HeightGap

/-!
# The completed tower uses one physical output family at every probe

The offsets in the root readings are the very offsets installed by
the complete ordinary-row compiler. The linear forms themselves only
use the fixed attachment forest and the uniform height scales.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout.Panel

variable {Client L C Alpha T P : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T]
variable {ms : List (ModulePlacement Client L C Alpha)}
variable {shape : Panel (T := T) (P := P) ms} {fallback : L}
variable {ownerHeight : Client → ℕ} {depth : ℕ}
variable (built : Prefix shape fallback ownerHeight depth)

local notation "Final" => shape.withLoad built.load

/-- The single root block is unshifted when its chosen curvature is zero. -/
theorem Prefix.root_zero (noKnots : built.last.blocks.knots = ∅) (flat : built.last.κ = 0) :
    built.trans (depth-1) = 0 := by
  rw [built.last_eq]
  funext x
  simp [TranslationPlan.value, Localization.shift, Localization.hingeSum, noKnots, flat]

/-- Root readings from the actual uniform scalars after localization. -/
def Prefix.readData (p : P) (distinct : (ms.map Prod.fst).Nodup)
    (attach : ∀ m ∈ ms, ∃ a ∈ ms, ∃ path, AttachmentChain ms m a path)
    (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (ε : ℕ → ℝ) (heps : ∀ h, 0 < ε h)
    (scale : ∀ n ∈ ms, 0 < n.2.height → (built.load p n).data.ε = ε n.2.height)
    (childShift : ∀ n ∈ ms, 0 < n.2.height →
      (built.load p n).data.childShift = built.trans (n.2.height-1) (shape.time p))
    (rootShift : ∀ a : Roots ms, built.trans a.val.2.height (shape.time p) = 0) :
    RootReadData fallback ms (shape.time p) shape.slope (shape.probes p) (built.load p) where
  distinct := distinct
  attach := attach
  ownerHeight := ownerHeight
  owner := owner
  ε := ε
  heps := heps
  shift h := built.trans h (shape.time p)
  scale := scale
  childShift := childShift
  zeroRoot := rootShift

/-- The completed panel is translated by the exact final ledger used
by the red readings, on every scheduler coordinate. -/
theorem Prefix.readData_offset (p : P) (distinct : (ms.map Prod.fst).Nodup)
    (attach : ∀ m ∈ ms, ∃ a ∈ ms, ∃ path, AttachmentChain ms m a path)
    (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (ε : ℕ → ℝ) (heps : ∀ h, 0 < ε h)
    (scale : ∀ n ∈ ms, 0 < n.2.height → (built.load p n).data.ε = ε n.2.height)
    (childShift : ∀ n ∈ ms, 0 < n.2.height →
      (built.load p n).data.childShift = built.trans (n.2.height-1) (shape.time p))
    (rootShift : ∀ a : Roots ms, built.trans a.val.2.height (shape.time p) = 0)
    (bound : ∀ n ∈ ms, n.2.height < depth) :
    built.stage.stage.installed.offset p =
      (built.readData p distinct attach owner ε heps scale childShift rootShift).offset :=
  OffsetLedger.full (Final) fallback built.ledger owner bound p

/-- The eta gaps of the installed tower come from its actual pair
rows and leaf arms. The same recorded eta determines the child raises. -/
def Prefix.gaps (p : P) (bound : ∀ n ∈ ms, n.2.height < depth)
    (nonneg : 0 ≤ shape.slope)
    (separated : ∀ c d, c ≠ d → 3 < shape.slope * |shape.probes p c - shape.probes p d|) :
    UniformGaps ms shape.slope (shape.probes p) (built.load p) where
  eta := built.eta
  positive := built.eta_pos
  leaf := by rw [built.eta_leaf]; norm_num
  slopeNonneg := nonneg
  separated := separated
  localEta m hm hp := (built.measured p m hm hp (bound m hm)).2.2.1
  δ m hm hp := (built.measured p m hm hp (bound m hm)).2.2.2

/-- Specialize the reading identities using the data already tracked
by the actual finite construction. -/
def Prefix.towerReading (p : P) (distinct : (ms.map Prod.fst).Nodup)
    (attach : ∀ m ∈ ms, ∃ a ∈ ms, ∃ path, AttachmentChain ms m a path)
    (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (bound : ∀ n ∈ ms, n.2.height < depth)
    (rootShift : ∀ a : Roots ms, built.trans a.val.2.height (shape.time p) = 0) :
    RootReadData fallback ms (shape.time p) shape.slope (shape.probes p) (built.load p) :=
  built.readData p distinct attach owner built.ε built.eps_pos
    (fun n hn hp => (built.measured p n hn hp (bound n hn)).1)
    (fun n hn hp => (built.measured p n hn hp (bound n hn)).2.1) rootShift

theorem Prefix.towerReading_offset (p : P) (distinct : (ms.map Prod.fst).Nodup)
    (attach : ∀ m ∈ ms, ∃ a ∈ ms, ∃ path, AttachmentChain ms m a path)
    (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (bound : ∀ n ∈ ms, n.2.height < depth)
    (rootShift : ∀ a : Roots ms, built.trans a.val.2.height (shape.time p) = 0) :
    built.stage.stage.installed.offset p = (built.towerReading p distinct attach owner bound rootShift).offset :=
  built.readData_offset p distinct attach owner _ _ _ _ rootShift bound

end HirschJournal.Scheduler.Layout.Panel
