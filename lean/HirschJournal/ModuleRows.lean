import HirschJournal.Cap
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# The local scheduler rows at a probe

The physical coordinates in §4.1 are W, p-W, F-W, and G-p/2,
together with the child coordinates. The same row labels are used
for the exact slices, the support restriction, and the vertex argument.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler

abbrev Coord (L C D : Type) := L ⊕ L ⊕ (L × C) ⊕ (L × C) ⊕ D
abbrev Space (L C D : Type) := Coord L C D → ℝ

def wCoord {L C D : Type} (i : L) : Coord L C D := .inl i
def pCoord {L C D : Type} (i : L) : Coord L C D := .inr (.inl i)
def fCoord {L C D : Type} (i : L) (c : C) : Coord L C D := .inr (.inr (.inl (i, c)))
def gCoord {L C D : Type} (i : L) (c : C) : Coord L C D := .inr (.inr (.inr (.inl (i, c))))
def childCoord {L C D : Type} (i : D) : Coord L C D := .inr (.inr (.inr (.inr i)))

def W {L C D : Type} (i : L) : Space L C D →ₗ[ℝ] ℝ :=
  LinearMap.proj (wCoord i)

def P {L C D : Type} (i : L) : Space L C D →ₗ[ℝ] ℝ :=
  W i + LinearMap.proj (pCoord i)

def F {L C D : Type} (i : L) (c : C) : Space L C D →ₗ[ℝ] ℝ :=
  W i + LinearMap.proj (fCoord i c)

def G {L C D : Type} (i : L) (c : C) : Space L C D →ₗ[ℝ] ℝ :=
  (1/2 : ℝ) • P i + LinearMap.proj (gCoord i c)

def childProjection {L C D : Type} : Space L C D →ₗ[ℝ] (D → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj (childCoord i)

abbrev ColorPair (C : Type) := {pair : C × C // pair.1 ≠ pair.2}

instance {C : Type} [Fintype C] : Fintype (ColorPair C) := Fintype.ofFinite _

/-- The rows described in §4.1, with labels retained even for coincident inequalities. -/
inductive Row (L C K T S B : Type)
  | wFloor (i : L)
  | pFloor (i : L)
  | pLink (i : L)
  | fLink (i : L) (c : C)
  | gLink (i : L) (c : C)
  | fFloor (i : L) (c : C)
  | gFloor (i : L) (c : C)
  | yFloor (k : K) (c : C)
  | fPair (i : L) (pair : ColorPair C)
  | gPair (i : L) (pair : ColorPair C)
  | yPair (k : K) (pair : ColorPair C)
  | price (test : T)
  | signal (test : S)
  | child (row : B)
  deriving Fintype

/-- The data of one positive-height local slice in the manuscript.
Each `K` labels one child output class. -/
structure ModuleData (L C D K T S B : Type) where
  probeColor : C
  ε : ℝ
  lambda : ℝ
  δ : ℝ
  K₀ : ℝ
  baseline : ℝ
  childShift : ℝ
  signalLevel : ℝ
  testShift : T → ℝ
  testWeight : T → L → ℝ
  signalWeight : S → L → ℝ
  attach : K → L
  output : K → C → (D → ℝ) →ₗ[ℝ] ℝ
  outputOffset : K → C → ℝ
  fRaise : L → C → ℝ
  gRaise : L → C → ℝ
  yRaise : K → C → ℝ
  childNormal : B → (D → ℝ) →ₗ[ℝ] ℝ
  childBound : B → ℝ

namespace ModuleData

variable {L C D K T S B : Type} (data : ModuleData L C D K T S B)

def eta : ℝ := data.ε * data.lambda / 4

def mu : ℝ := (data.K₀ + 1) * data.ε

def o (c : C) : ℝ := by
  classical
  exact if c = data.probeColor then 1 else 0

theorem o_probe : data.o data.probeColor = 1 := by
  classical
  simp [o]

theorem o_other {c : C} (hc : c ≠ data.probeColor) : data.o c = 0 := by
  classical
  simp [o, hc]

def z (point : Space L C D) (i : L) : ℝ := W i point - data.baseline

def childValue (point : Space L C D) (k : K) (c : C) : ℝ :=
  data.output k c (childProjection point) + data.outputOffset k c

def propagated (k : K) (c : C) : Space L C D →ₗ[ℝ] ℝ :=
  P (data.attach k) + data.ε • (data.output k c).comp childProjection

/-- Recursive outputs already have affine offsets before this level's shift. -/
def yOffset (k : K) (c : C) : ℝ :=
  data.ε * (data.childShift + data.outputOffset k c)

def Y (point : Space L C D) (k : K) (c : C) : ℝ :=
  data.propagated k c point + data.yOffset k c

theorem Y_eq (point : Space L C D) (k : K) (c : C) :
    data.Y point k c = P (data.attach k) point +
      data.ε * (data.childShift + data.childValue point k c) := by
  simp [Y, yOffset, childValue, propagated, mul_add, add_assoc, add_left_comm, add_comm]

/-- The amount of the child floor raise induced by the parent's price. -/
def theta (point : Space L C D) (i : L) : ℝ :=
  -P i point / data.ε - data.childShift

variable [Fintype L]

def normal : Row L C K T S B → Space L C D →ₗ[ℝ] ℝ
  | .wFloor i => W i
  | .pFloor i => P i
  | .pLink i => LinearMap.proj (pCoord i)
  | .fLink i c => LinearMap.proj (fCoord i c)
  | .gLink i c => LinearMap.proj (gCoord i c)
  | .fFloor i c => F i c
  | .gFloor i c => G i c
  | .yFloor k c => data.propagated k c
  | .fPair i p => F i p.val.1 + F i p.val.2
  | .gPair i p => G i p.val.1 + G i p.val.2
  | .yPair k p => data.propagated k p.val.1 + data.propagated k p.val.2
  | .price t => ∑ i, data.testWeight t i • P i
  | .signal t => ∑ i, data.signalWeight t i • W i
  | .child r => (data.childNormal r).comp childProjection

def bound : Row L C K T S B → ℝ
  | .wFloor _ => 0
  | .pFloor _ => -data.K₀ * data.ε
  | .pLink _ => -data.baseline - 3 * data.mu
  | .fLink _ c => -data.baseline - data.o c
  | .gLink _ c => data.ε * data.childShift / 2 + data.ε * data.lambda * (1 - 2 * data.o c)
  | .fFloor i c => data.fRaise i c
  | .gFloor i c => data.gRaise i c
  | .yFloor k c => data.yRaise k c - data.yOffset k c
  | .fPair _ _ | .gPair _ _ => data.eta
  | .yPair k p => data.eta - data.yOffset k p.val.1 - data.yOffset k p.val.2
  | .price t => -data.ε * ∑ i, data.testWeight t i * (data.testShift t + data.δ)
  | .signal t => data.signalLevel + data.baseline * ∑ i, data.signalWeight t i
  | .child r => data.childBound r

def system : HirschNative.Halfspaces (Space L C D) (Row L C K T S B) where
  normal := data.normal
  bound := data.bound

/-- The support condition means that any motion outside the retained
coordinates leaves the row unchanged. -/
def Retained (U : Set (Coord L C D)) (row : Row L C K T S B) : Prop :=
  ∀ v : Space L C D, (∀ i ∈ U, v i = 0) → data.normal row v = 0

abbrev RetainedRow (U : Set (Coord L C D)) := {row : Row L C K T S B // data.Retained U row}

/-- The supported rows together with equations fixing every omitted coordinate.
The equations implement the retained-coordinate slice in the full space. -/
def restrictedSystem (U : Set (Coord L C D)) (point : Space L C D) :
    HirschNative.Halfspaces (Space L C D) (data.RetainedRow U ⊕ (↥(Uᶜ) × Bool)) where
  normal
    | .inl r => data.normal r.val
    | .inr (i, false) => LinearMap.proj i.val
    | .inr (i, true) => -LinearMap.proj i.val
  bound
    | .inl r => data.bound r.val
    | .inr (i, false) => point i.val
    | .inr (i, true) => -point i.val

def Feasible (U : Set (Coord L C D)) (point : Space L C D) : Prop :=
  ∀ r, data.Retained U r → data.bound r ≤ data.normal r point

def Tight (U : Set (Coord L C D)) (point : Space L C D) (row : Row L C K T S B) : Prop :=
  data.Retained U row ∧ data.normal row point = data.bound row

/-- The two-sided directions detected by the finite retained rows. -/
def NoMotion (U : Set (Coord L C D)) (point : Space L C D) : Prop :=
  ∀ v : Space L C D, (∀ i ∉ U, v i = 0) →
    (∀ r, data.Tight U point r → data.normal r v = 0) → v = 0

/-- A vertex of the actual finite restricted row system has no nonzero
two-sided direction of the displayed kind. -/
theorem noMotion_of_vertex [Fintype C] [Fintype D]
    [Finite (Row L C K T S B)] (U : Set (Coord L C D)) (point : Space L C D)
    (hvertex : point ∈ (data.restrictedSystem U point).body.extremePoints ℝ) :
    data.NoMotion U point := by
  intro v hout htight
  have h : IsExtreme ℝ (data.restrictedSystem U point).body {point} :=
    isExtreme_singleton.mpr hvertex
  have hdir := (data.restrictedSystem U point).direction_mem_span h (mem_singleton point)
    (d := v) (fun row he => by
      rcases row with r | ⟨i, side⟩
      · exact htight r.val ⟨r.property, he⟩
      · cases side <;> simp [restrictedSystem, hout i.val i.property])
  simpa using hdir

end ModuleData

end HirschJournal.Scheduler
