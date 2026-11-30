import HirschJournal.PhysicalOutputs

/-!
# The scheduler as a transverse system

The ordinary system uses the declared coordinates and root request code,
plus the constant pair rows. The red rows are separate outputs of that
system and are available as entries of the polygon driver.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha : Type}
variable [Fintype Client] [Fintype L] [Fintype C]
variable (ms : List (ModulePlacement Client L C Alpha))

abbrev CoordinateType := Declared (entries ms)

variable (output : Outputs (CoordinateType ms) (ProducedClass ms) C)

def ordinaryRows {R : Type} (ordinary : R → BlockingRow (CoordinateType ms)) (gap : ℝ) :
    R ⊕ (ProducedClass ms × ColorPair C) → BlockingRow (CoordinateType ms)
  | .inl r => ordinary r
  | .inr (k,c) => output.pair gap k c

/-- The actual output class fibers and red rows for the polygon driver. -/
def driverRed (raise : ProducedClass ms → C → ℝ) (i : RepresentedClient ms)
    (k : ClientClass ms i) (c : C) : BlockingRow (CoordinateType ms) :=
  output.red k.val c (raise k.val c)

/-- Add the constant ordinary pair bounds to the compiled native rows.
These remain in effect with the red floors removed. -/
def ordinarySystem {R : Type} [Fintype R] (H : ℕ)
    (ordinary : R → BlockingRow (CoordinateType ms)) (gap : ℝ)
    (floor : ∀ i, ∃ r, ∃ w : ℝ, 0 < w ∧ (ordinary r).normal = w • LinearMap.proj i) :
    System Alpha H :=
  schedulerSystem (entries ms) H (ordinaryRows ms output ordinary gap) (by
    intro i
    obtain ⟨r,w,hw,he⟩ := floor i
    exact ⟨.inl r,w,hw,he⟩)

/-- The constant ordinary rows supply the two-color separation at every
feasible point of the physical system. -/
theorem ordinary_separation {R : Type} (ordinary : R → BlockingRow (CoordinateType ms))
    {gap threshold : ℝ} (raise : ProducedClass ms → C → ℝ) (p : Point (CoordinateType ms))
    (hfeasible : Feasible (ordinaryRows ms output ordinary gap) p)
    (small : ∀ k (pair : ColorPair C), raise k pair.val.1 + raise k pair.val.2 + 2 * threshold < gap)
    (k : ProducedClass ms) (pair : ColorPair C) :
    ¬((output.red k pair.val.1 (raise k pair.val.1)).slack p ≤ threshold ∧
      (output.red k pair.val.2 (raise k pair.val.2)).slack p ≤ threshold) :=
  output.one_small_per_pair (hfeasible (.inr (k,pair))) (small k pair)

/-- The resource coordinates actually exhibited by tight, supported red rows. -/
def tightClients (U : Set (CoordinateType ms)) (p : Point (CoordinateType ms))
    (raise : ProducedClass ms → C → ℝ) (color : C) : Set Client :=
  {i | ∃ k : ProducedClass ms, (origin ms k).1 = i ∧
    (output.red k color (raise k color)).SupportedOn U ∧
    (output.red k color (raise k color)).slack p = 0}

/-- The selected clients are represented. This is the exact set used by the
resource projection rather than all of the original resource coordinates. -/
theorem tightClients_represented (U : Set (CoordinateType ms)) (p : Point (CoordinateType ms))
    (raise : ProducedClass ms → C → ℝ) (color : C) :
    tightClients ms output U p raise color ⊆ range (clientIn ms) := by
  rintro i ⟨k, hi, _, _⟩
  exact ⟨⟨i, k, hi⟩, rfl⟩

variable [DecidableEq L] [Fintype Alpha]

/-- Assemble geometric attachment data with the actual tight red rows and
declared scheduler root list. The attachment invariant is supplied by the
vertex geometry at the same physical probe. -/
theorem viable_from_attachments (first : L) (h H : ℕ)
    (roots : List (ResourceRequest Client L Alpha (h + 2 * H)))
    (output : Outputs
      (CoordinateType (modules first (h + 2 * H) roots (Placement.initial (Color := C) h H)))
      (ProducedClass (modules first (h + 2 * H) roots (Placement.initial (Color := C) h H))) C)
    (U : Set (CoordinateType (modules first (h + 2 * H) roots (Placement.initial (Color := C) h H))))
    (p : Point (CoordinateType (modules first (h + 2 * H) roots (Placement.initial (Color := C) h H))))
    (raise : ProducedClass (modules first (h + 2 * H) roots (Placement.initial (Color := C) h H)) →
      C → ℝ) (probe : C)
    (schedulerViable :
      let ms := modules first (h + 2 * H) roots (Placement.initial h H)
      Viable (declaredList (entries ms) H .root) U)
    (geometry :
      let ms := modules first (h + 2 * H) roots (Placement.initial h H)
      VertexData ms (declaredIn (entries ms) '' U) probe (tightClients ms output U p raise probe))
    (top : geometry.good h none) :
    Viable roots (tightClients _ output U p raise probe) := by
  exact tight_clients_viable first h H roots _ probe _ geometry top
    ((declaredList_viable_iff _ H .root U).mp schedulerViable)

end HirschJournal.Scheduler.Layout
