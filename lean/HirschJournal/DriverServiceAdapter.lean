import HirschJournal.CompleteProbeService
import HirschJournal.SliceService

/-!
# The exact physical driver service interface

The driver uses coordinates indexed by the retained subtype. Zero
extension identifies that criterion with the full-coordinate version
proved by the module hierarchy. The actual tight red labels give
the same selected resource clients.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler

open Classical in
theorem physical_rigid_from_restricted {I R : Type} [Fintype I]
    (rows : R → BlockingRow I) (x : ℝ) (U : Set I) (y : I → ℝ)
    (literal : ∀ v : U → ℝ,
      (∀ r ∈ tightSupported rows U (x,y), (rows r).normalOn U v = 0) → v = 0) :
    ∀ d : I → ℝ, (∀ i ∉ U, d i = 0) →
      (∀ r, (rows r).SupportedOn U → (rows r).slack (x,y) = 0 → (rows r).normal d = 0) → d = 0 := by
  intro d outside upstairs
  let e : U ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  let localDir : U → ℝ := d ∘ e
  have he : Coordinate.extend e localDir = d := by
    funext i
    by_cases hi : i ∈ U
    · let j : U := ⟨i,hi⟩
      exact Coordinate.extend_at e localDir j
    · rw [Coordinate.extend_outside e localDir (fun ⟨j, hj⟩ => hi (hj ▸ j.property)), outside i hi]
  have hz := literal localDir fun r hr => by
    have hh := Coordinate.sum_extend e (rows r).coefficients localDir
    rw [he] at hh
    have heq : (rows r).normalOn U localDir = (rows r).normal d := by
      simpa only [BlockingRow.normalOn, BlockingRow.normal, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, e, Function.Embedding.coeFn_mk] using hh.symm
    exact heq.trans (upstairs r hr.1 hr.2)
  rw [← he, hz, map_zero]

namespace Layout

variable {Client L C Alpha : Type} [Fintype Client] [Fintype L] [Fintype C]
variable (ms : List (ModulePlacement Client L C Alpha))

/-- The driver's represented image is exactly the tight physical class
criterion used by the scheduler request induction. -/
theorem tightClients_eq_driver_image
    (outputs : Outputs (CoordinateType ms) (ProducedClass ms) C)
    (raise : ProducedClass ms → C → ℝ) (U : Set (CoordinateType ms))
    (p : Point (CoordinateType ms)) (probe : C) :
    tightClients ms outputs U p raise probe =
      (clientIn ms) '' {i : RepresentedClient ms | ∃ k : ClientClass ms i,
        (driverRed ms outputs raise i k probe).SupportedOn U ∧
         (driverRed ms outputs raise i k probe).slack p = 0} := by
  ext i
  constructor
  · rintro ⟨k,hi,hkeep,htight⟩
    let j : RepresentedClient ms := ⟨i,k,hi⟩
    exact ⟨j, ⟨⟨k,hi⟩,hkeep,htight⟩, rfl⟩
  · rintro ⟨j,⟨k,hkeep,htight⟩,rfl⟩
    exact ⟨k.val,k.property,hkeep,htight⟩

variable {H h : ℕ} {R Jump : Type} [Fintype R] [Fintype Jump]
variable (clock : System Alpha H) (resource : System (Letter L Alpha) (h+2*H))

def assembledDriver (ms : List (ModulePlacement resource.Coord L C Alpha))
    (outputs : Outputs (CoordinateType ms) (ProducedClass ms) C)
    (ordinary : R → BlockingRow (CoordinateType ms)) (gap : ℝ)
    (floors : ∀ i, ∃ r, ∃ w : ℝ, 0 < w ∧ (ordinary r).normal = w • LinearMap.proj i)
    (raise : ProducedClass ms → C → ℝ)
    (clockFloor : C → Bool → ClockFloors.Jumps Jump) (cap ε : ℝ) (eps : 0 < ε) (Q : ℕ)
    (clockSmall : ∀ r, |4*ε*(clock.rows r).bound.linear 1| ≤ 1/8)
    (resSmall : ∀ r, |4*ε*(resource.rows r).bound.linear 1| ≤ 1/8) :
    Driver.Data (ordinarySystem ms outputs H ordinary gap floors) clock resource
      C (RepresentedClient ms) Jump where
  represented := clientIn ms
  Class := ClientClass ms
  red i k c := driverRed ms outputs raise i k c
  floor := clockFloor
  cap := cap
  ε := ε
  positive := eps
  q := Q
  clockSmall := clockSmall
  resSmall := resSmall

omit [Fintype Jump] in
/-- The conclusion of service_from_exact_rows has exactly the driver
probe-vertex interface when its physical rows are the probe rows. -/
theorem driver_services_of_layout (ms : List (ModulePlacement resource.Coord L C Alpha))
    [Nonempty (RepresentedClient ms)]
    (outputs : Outputs (CoordinateType ms) (ProducedClass ms) C)
    (ordinary : R → BlockingRow (CoordinateType ms)) (gap : ℝ)
    (floors : ∀ i, ∃ r, ∃ w : ℝ, 0 < w ∧ (ordinary r).normal = w • LinearMap.proj i)
    (raise : ProducedClass ms → C → ℝ)
    (clockFloor : C → Bool → ClockFloors.Jumps Jump) (cap ε : ℝ) (eps : 0 < ε) (Q : ℕ)
    (clockSmall : ∀ r, |4*ε*(clock.rows r).bound.linear 1| ≤ 1/8)
    (resSmall : ∀ r, |4*ε*(resource.rows r).bound.linear 1| ≤ 1/8)
    (time : ℝ) (probe : C)
    (service :
      let d := assembledDriver clock resource ms outputs ordinary gap floors raise clockFloor cap ε
        eps Q clockSmall resSmall
      ∀ U, Viable (declaredList (entries ms) H .root) U → ∀ y,
        (∀ r, (d.probeRow r).SupportedOn U → 0 ≤ (d.probeRow r).slack (time,y)) →
        (∀ motion : CoordinateType ms → ℝ, (∀ i ∉ U, motion i = 0) →
          (∀ r, (d.probeRow r).SupportedOn U → (d.probeRow r).slack (time,y) = 0 →
            (d.probeRow r).normal motion = 0) → motion = 0) →
        Viable resource.roots (tightClients ms outputs U (time,y) raise probe)) :
    (assembledDriver clock resource ms outputs ordinary gap floors raise clockFloor cap ε
      eps Q clockSmall resSmall).ServesVertices time probe := by
  classical
  let d := assembledDriver clock resource ms outputs ordinary gap floors raise clockFloor cap ε
    eps Q clockSmall resSmall
  change d.ServesVertices time probe
  intro U hU y feasible rigid
  have h := service U hU y feasible (physical_rigid_from_restricted d.probeRow time U y rigid)
  have he := tightClients_eq_driver_image ms outputs raise U (time,y) probe
  change Viable resource.roots ((clientIn ms) '' {i : RepresentedClient ms | ∃ k : ClientClass ms i,
    (driverRed ms outputs raise i k probe).SupportedOn U ∧
      (driverRed ms outputs raise i k probe).slack (time,y) = 0})
  exact he ▸ h

end Layout

end HirschJournal.Scheduler
