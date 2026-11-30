import HirschJournal.CompiledSchedulerService
import HirschJournal.DriverServiceAdapter
import HirschJournal.InstalledFloors

/-! The compiled scheduler satisfies the driver's actual probe-service
contract under the prescribed numerical and scale inputs of §4. -/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout.Panel

variable {L C Alpha T P Site Bundle Jump : Type} [DecidableEq L]
variable [Fintype L] [Fintype C] [Fintype Alpha] [Fintype T] [Fintype P] [Fintype Jump]
variable {h H : ℕ}
variable (resource : System (Letter L Alpha) (h+2*H)) [DecidableEq resource.Coord]
variable (clock : System Alpha H)
variable (first : L)

local notation "M" => placed (C := C) first resource.roots

variable (panel : Layout.Panel (T := T) (P := P) (placed (C := C) (h := h) (H := H) first resource.roots))
variable (stage : ExactStage panel first (h+1)) (p : P)
variable (d : RootReadData first (placed (C := C) (h := h) (H := H) first resource.roots)
  (panel.time p) panel.slope (panel.probes p) (panel.load p))

local notation "Aux" => panel.time p
local notation "Load" => panel.load p

/-- The fields give the quantitative data at a compiled physical probe. -/
structure ProbeData where
  offset : stage.stage.installed.offset p = d.offset
  gap : ℝ
  pairGaps : ∀ a : Roots (M),
    (rootChild first (M) (Aux) panel.slope (panel.probes p) (Load) a).PairGap gap
  raise : ProducedClass (M) → C → ℝ
  nonnegative : ∀ k c, 0 ≤ raise k c
  allowance : ModulePlacement resource.Coord L C Alpha → ℝ
  probe : C
  probeTime : (Aux) = panel.probes p probe
  probeColor : ∀ m ∈ (M), ((Load) m).data.color = probe
  margin : ∀ m ∈ (M), 0 < m.2.height →
    allowance m = ((Load) m).data.ε * ((Load) m).data.lambda / 4
  numbers : ∀ height m, m ∈ (M) → m.2.height = height+1 → ∀ raises,
    PositiveParameters (Site := Site) (Bundle := Bundle)
      (nodeData first (M) (Aux) panel.slope (panel.probes p) (Load) m height raises)
  pairGap : ∀ height m, m ∈ (M) → m.2.height = height+1 → ∀ j : kids (M) m height,
    (childSlice first (M) (Aux) panel.slope (panel.probes p) (Load) m height j).PairGap
      (16 * ((Load) m).data.δ)
  cap : ∀ height m, m ∈ (M) → m.2.height = height+1 → ∀ j : kids (M) m height,
    2 * ((Load) m).data.δ ≤ allowance (childAt (M) m height j)
  ranges : ∀ (a : Roots (M)) (k : (rootChild first (M) (Aux) panel.slope (panel.probes p) (Load) a).Class) c,
    raise (d.classId a k) c ≤ allowance a.val

omit [Fintype C] [DecidableEq resource.Coord] in
private theorem all_levels (m : ModulePlacement resource.Coord L C Alpha) (hm : m ∈ (M)) :
    m.2.height < h+1 :=
  Nat.lt_succ_of_le (modules_attach (h+2*H) resource.roots (Placement.initial h H) m hm).1

def compiledDriver (g : ProbeData (Site := Site) (Bundle := Bundle) resource first panel stage p d)
    (clockFloor : C → Bool → ClockFloors.Jumps Jump) (cap ε : ℝ) (eps : 0 < ε) (Q : ℕ)
    (clockSmall : ∀ r, |4*ε*(clock.rows r).bound.linear 1| ≤ 1/8)
    (resSmall : ∀ r, |4*ε*(resource.rows r).bound.linear 1| ≤ 1/8) :=
  assembledDriver clock resource (M) d.outputs stage.stage.installed.rows g.gap
    (fun i => by
      obtain ⟨r,hr⟩ := stage.individual_floors panel first p (all_levels resource first) i
      exact ⟨r,1,zero_lt_one,by simpa using hr⟩)
    g.raise clockFloor cap ε eps Q clockSmall resSmall

omit [Fintype P] [Fintype Jump] in
/-- The §4 native hierarchy gives the exact probe service consumed by
the one-chord resource crossing. -/
theorem compiled_driver_serves
    [Nonempty (RepresentedClient (M))]
    (g : ProbeData (Site := Site) (Bundle := Bundle) resource first panel stage p d)
    (clockFloor : C → Bool → ClockFloors.Jumps Jump) (cap ε : ℝ) (eps : 0 < ε) (Q : ℕ)
    (clockSmall : ∀ r, |4*ε*(clock.rows r).bound.linear 1| ≤ 1/8)
    (resSmall : ∀ r, |4*ε*(resource.rows r).bound.linear 1| ≤ 1/8) :
    (compiledDriver resource clock first panel stage p d g clockFloor cap ε eps Q clockSmall resSmall).ServesVertices
      (Aux) g.probe := by
  classical
  let driver := compiledDriver resource clock first panel stage p d g clockFloor cap ε eps Q clockSmall resSmall
  refine driver_services_of_layout clock resource (M) d.outputs stage.stage.installed.rows
    g.gap _ g.raise clockFloor cap ε eps Q clockSmall resSmall (Aux) g.probe ?_
  dsimp only
  intro U viable y feasible rigid
  let nativeRows := panel.probeRows first stage p d g.gap g.raise
  have child : ∀ r, ∃ s, nativeRows r = driver.probeRow s := by
    rintro (r | ⟨k,c⟩)
    · exact ⟨.inl r,rfl⟩
    · let client : RepresentedClient (M) := ⟨(origin (M) k).1,k,rfl⟩
      exact ⟨.inr (c,⟨client,⟨k,rfl⟩⟩),rfl⟩
  have parent : ∀ s, ∃ r, nativeRows r = driver.probeRow s := by
    rintro (r | ⟨c,i,k⟩)
    · exact ⟨.inl r,rfl⟩
    · exact ⟨.inr (k.val,c),rfl⟩
  have hF : ∀ r, (nativeRows r).SupportedOn U → 0 ≤ (nativeRows r).slack (Aux,y) := by
    intro r
    obtain ⟨s,hs⟩ := child r
    rw [hs]
    exact feasible s
  have hV : ∀ v : PointCoord (ms := (M)) → ℝ, (∀ i ∉ U, v i = 0) →
      (∀ r, (nativeRows r).SupportedOn U →
        (nativeRows r).slack (Aux,y) = 0 → (nativeRows r).normal v = 0) → v = 0 := by
    intro v hout ht
    apply rigid v hout
    intro s
    obtain ⟨r,hr⟩ := parent s
    change (driver.probeRow s).SupportedOn U → (driver.probeRow s).slack (Aux,y) = 0 →
      (driver.probeRow s).normal v = 0
    rw [← hr]
    exact ht r
  exact compiled_vertex_service first h H resource.roots panel stage p d g.offset g.gap g.pairGaps
    g.raise g.nonnegative g.allowance g.probe g.probeTime g.probeColor g.margin g.numbers
    g.pairGap g.cap g.ranges U y viable hF hV

end HirschJournal.Scheduler.Layout.Panel
