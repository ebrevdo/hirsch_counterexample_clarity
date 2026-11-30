import HirschJournal.TowerReadings
import HirschJournal.CompiledDriver

/-!
# A single actual driver is served at every prescribed probe

The complete tower and its uniform scalars determine one row system
and one red family. At a probe the root reading and the quantitative
vertex proof use those same rows, including the generic output raises.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout.Panel

variable {L C Alpha T P Site Bundle Jump : Type} [DecidableEq L]
variable [Fintype L] [Fintype C] [Fintype Alpha] [Fintype T]
variable {h H : ℕ}
variable (resource : System (Letter L Alpha) (h+2*H)) [DecidableEq resource.Coord]
variable (clock : System Alpha H) (first : L)
variable {shape : Layout.Panel (T := T) (P := P)
  (placed (C := C) (h := h) (H := H) first resource.roots)}
variable {ownerHeight : resource.Coord → ℕ}
variable (built : Prefix shape first ownerHeight (h+1))

local notation "M" => placed (C := C) first resource.roots
local notation "Final" => shape.withLoad built.load

omit [Fintype C] [DecidableEq resource.Coord] in
private theorem tower_height (m : ModulePlacement resource.Coord L C Alpha) (hm : m ∈ (M)) :
    m.2.height < h+1 :=
  Nat.lt_succ_of_le (modules_attach (h+2*H) resource.roots (Placement.initial h H) m hm).1

/-- A single family's hypotheses hold on the finished tower. All gap,
offset and child-raise bounds are derived from its numeric ledger. -/
structure TowerConditions where
  distinct : ((M).map Prod.fst).Nodup
  attach : ∀ m ∈ (M), ∃ a ∈ (M), ∃ path, AttachmentChain (M) m a path
  owner : ∀ n ∈ (M), ownerHeight n.1 = n.2.height
  zeroRoot : built.trans h = 0
  slopeNonneg : 0 ≤ shape.slope
  separated : ∀ p c d, c ≠ d → 3 < shape.slope * |shape.probes p c - shape.probes p d|
  raise : ProducedClass (M) → C → ℝ
  raiseNonneg : ∀ k c, 0 ≤ raise k c
  raiseSmall : ∀ k c, raise k c ≤ built.eta h
  probe : P → C
  probeTime : ∀ p, shape.time p = shape.probes p (probe p)
  probeColor : ∀ p m, m ∈ (M) → (built.load p m).data.color = probe p
  positive : ∀ p height m, m ∈ (M) → m.2.height = height+1 → ∀ raises,
    PositiveParameters (Site := Site) (Bundle := Bundle)
      (nodeData first (M) (shape.time p) shape.slope (shape.probes p) (built.load p) m height raises)

variable {resource first built}
variable (g : TowerConditions (Site := Site) (Bundle := Bundle) resource first built)

include g in
private theorem tower_root_shift (p : P) (a : Roots (M)) :
    built.trans a.val.2.height (shape.time p) = 0 := by
  rw [roots_have_initial_height first h H resource.roots a]
  exact congrFun g.zeroRoot _

def TowerConditions.readings (p : P) :
    RootReadData first (M) (shape.time p) shape.slope (shape.probes p) (built.load p) :=
  built.towerReading p g.distinct g.attach g.owner (tower_height resource first) (tower_root_shift g p)

def TowerConditions.atProbe (p : P) :
    ProbeData (Site := Site) (Bundle := Bundle) resource first (Final) built.stage p (g.readings p) where
  offset := built.towerReading_offset p g.distinct g.attach g.owner (tower_height resource first)
    (tower_root_shift g p)
  gap := built.eta h
  pairGaps := (built.gaps p (tower_height resource first) g.slopeNonneg (g.separated p)).root_pair
    first (shape.time p) h H resource.roots
  raise := g.raise
  nonnegative := g.raiseNonneg
  allowance m := built.eta m.2.height
  probe := g.probe p
  probeTime := g.probeTime p
  probeColor := g.probeColor p
  margin m hm positive := (built.measured p m hm positive (tower_height resource first m hm)).2.2.1
  numbers := g.positive p
  pairGap := (built.gaps p (tower_height resource first) g.slopeNonneg (g.separated p)).child_pair first (shape.time p)
  cap := (built.gaps p (tower_height resource first) g.slopeNonneg (g.separated p)).child_cap
  ranges a k c := by
    exact (g.raiseSmall ((g.readings p).classId a k) c).trans
      (congrArg built.eta (roots_have_initial_height first h H resource.roots a)).ge

/-- The independent ordinary scheduler rows and red classes are shared
by all probes of the time slab. -/
def TowerConditions.driver (anchor : P) (clockFloor : C → Bool → ClockFloors.Jumps Jump)
    (cap ε : ℝ) (eps : 0 < ε) (Q : ℕ)
    (clockSmall : ∀ r, |4*ε*(clock.rows r).bound.linear 1| ≤ 1/8)
    (resSmall : ∀ r, |4*ε*(resource.rows r).bound.linear 1| ≤ 1/8) :=
  compiledDriver resource clock first (Final) built.stage anchor (g.readings anchor) (g.atProbe anchor)
    clockFloor cap ε eps Q clockSmall resSmall

theorem TowerConditions.serves
    [Nonempty (RepresentedClient (M))]
    (anchor p : P) (clockFloor : C → Bool → ClockFloors.Jumps Jump)
    (cap ε : ℝ) (eps : 0 < ε) (Q : ℕ)
    (clockSmall : ∀ r, |4*ε*(clock.rows r).bound.linear 1| ≤ 1/8)
    (resSmall : ∀ r, |4*ε*(resource.rows r).bound.linear 1| ≤ 1/8) :
    (g.driver clock anchor clockFloor cap ε eps Q clockSmall resSmall).ServesVertices
      (shape.time p) (g.probe p) := by
  exact compiled_driver_serves resource clock first (Final) built.stage p (g.readings p) (g.atProbe p)
    clockFloor cap ε eps Q clockSmall resSmall

end HirschJournal.Scheduler.Layout.Panel
