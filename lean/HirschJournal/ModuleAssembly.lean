import HirschJournal.ChildBlocks
import HirschJournal.SchedulerNormals

/-!
# Assembling one physical module from its installed children

The child coordinates and rows are disjoint indexed sums. Its classes
keep their child and class labels, and all colors share the same
attachment. This construction is the positive-height module operation.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler

/-- The affine readings and native rows of an already built child. -/
structure ChildSlice (Color : Type) where
  Coord : Type
  Class : Type
  Row : Type
  [coordinateFinite : Fintype Coord]
  [classFinite : Fintype Class]
  [rowFinite : Fintype Row]
  output : Class → Color → (Coord → ℝ) →ₗ[ℝ] ℝ
  offset : Class → Color → ℝ
  normal : Row → (Coord → ℝ) →ₗ[ℝ] ℝ
  bound : Row → ℝ
  outputPositive : ∀ k c v, 0 ≤ v → 0 ≤ output k c v
  ordinaryPositive : ∀ r v, 0 ≤ v → 0 ≤ normal r v
  outputFloor : ∀ k c, ∃ r, normal r = output k c ∧ 0 ≤ bound r + offset k c

attribute [instance] ChildSlice.coordinateFinite ChildSlice.classFinite ChildSlice.rowFinite

/-- The parent scalar and test data, independent of the chosen number
and sizes of the children. -/
structure ParentSlice (L C T S : Type) where
  color : C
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

namespace ParentSlice

variable {L C T S A : Type} (parent : ParentSlice L C T S)
variable (child : A → ChildSlice C) (attached : A → L)

abbrev ChildCoords := Σ a, (child a).Coord
abbrev ChildClasses := Σ a, (child a).Class
abbrev ChildRows := Σ a, (child a).Row

abbrev Classes := (L × Bool) ⊕ ChildClasses child

/-- The native ModuleData for precisely the children at this attachment. -/
def install (raise : Classes (L := L) child → C → ℝ) :
    ModuleData L C (ChildCoords child) (ChildClasses child) T S (ChildRows child) where
  probeColor := parent.color
  ε := parent.ε
  lambda := parent.lambda
  δ := parent.δ
  K₀ := parent.K₀
  baseline := parent.baseline
  childShift := parent.childShift
  signalLevel := parent.signalLevel
  testShift := parent.testShift
  testWeight := parent.testWeight
  signalWeight := parent.signalWeight
  attach k := attached k.1
  output k c := ((child k.1).output k.2 c).comp (Blocks.projection k.1)
  outputOffset k c := (child k.1).offset k.2 c
  fRaise i c := raise (.inl (i, false)) c
  gRaise i c := raise (.inl (i, true)) c
  yRaise k c := raise (.inr k) c
  childNormal r := ((child r.1).normal r.2).comp (Blocks.projection r.1)
  childBound r := (child r.1).bound r.2

theorem installed_child_positive (raise : Classes (L := L) child → C → ℝ)
    (k : ChildClasses child) (c : C) (v : ChildCoords child → ℝ) (hv : 0 ≤ v) :
    0 ≤ (parent.install child attached raise).output k c v :=
  (child k.1).outputPositive k.2 c _ (fun i => hv ⟨k.1, i⟩)

theorem installed_row_positive (raise : Classes (L := L) child → C → ℝ)
    (r : ChildRows child) (v : ChildCoords child → ℝ) (hv : 0 ≤ v) :
    0 ≤ (parent.install child attached raise).childNormal r v :=
  (child r.1).ordinaryPositive r.2 _ (fun i => hv ⟨r.1, i⟩)

theorem installed_child_floor (raise : Classes (L := L) child → C → ℝ)
    (k : ChildClasses child) (c : C) :
    ∃ r, (parent.install child attached raise).childNormal r =
      (parent.install child attached raise).output k c ∧
      0 ≤ (parent.install child attached raise).childBound r +
        (parent.install child attached raise).outputOffset k c := by
  obtain ⟨r, hrow, hbound⟩ := (child k.1).outputFloor k.2 c
  exact ⟨⟨k.1, r⟩, congrArg (fun (f : ((child k.1).Coord → ℝ) →ₗ[ℝ] ℝ) =>
      f.comp (Blocks.projection (X := fun a => (child a).Coord) k.1)) hrow, hbound⟩

variable [Fintype L] [Fintype C] [Fintype A] [Fintype T] [Fintype S]

/-- A built module again supplies the same child-slice interface at the
next higher attachment. This operation is used with zero output floors
for installed descendants and independently raised top output floors. -/
def toChildSlice (raise : Classes (L := L) child → C → ℝ)
    (raiseNonnegative : ∀ k c, 0 ≤ raise k c)
    (ε : 0 ≤ parent.ε) (price : ∀ t i, 0 ≤ parent.testWeight t i)
    (signal : ∀ t i, 0 ≤ parent.signalWeight t i) : ChildSlice C := by
  let data := parent.install child attached raise
  refine {
    Coord := Coord L C (ChildCoords child)
    Class := Classes (L := L) child
    Row := Row L C (ChildClasses child) T S (ChildRows child)
    output := fun k c => match k with
      | .inl (i, false) => F i c
      | .inl (i, true) => G i c
      | .inr k => data.propagated k c
    offset := fun k c => match k with
      | .inl _ => 0
      | .inr k => data.yOffset k c
    normal := data.normal
    bound := data.bound
    outputPositive := ?_
    ordinaryPositive := data.normal_nonnegative ε price signal
      (parent.installed_child_positive child attached raise)
      (parent.installed_row_positive child attached raise)
    outputFloor := ?_ }
  · rintro (⟨i, part⟩ | k) c v hv
    · cases part
      · exact add_nonneg (hv (wCoord i)) (hv (fCoord i c))
      · exact add_nonneg (mul_nonneg (by norm_num)
          (add_nonneg (hv (wCoord i)) (hv (pCoord i)))) (hv (gCoord i c))
    · exact data.propagated_nonnegative ε (parent.installed_child_positive child attached raise k c) v hv
  · rintro (⟨i, part⟩ | k) c
    · cases part
      · exact ⟨.fFloor i c, rfl, by simpa [data, install, ModuleData.bound] using (raiseNonnegative (.inl (i, false)) c)⟩
      · exact ⟨.gFloor i c, rfl, by simpa [data, install, ModuleData.bound] using (raiseNonnegative (.inl (i, true)) c)⟩
    · exact ⟨.yFloor k c, rfl, by simpa [data, install, ModuleData.bound] using (raiseNonnegative (.inr k) c)⟩

end ParentSlice

/-- The leaf has the two affine arms at the fixed time and a separate
output floor. Its output is the coordinate itself. -/
def leafSlice {C : Type} [Fintype C] (time slope : ℝ) (probeAt raise : C → ℝ)
    (hraise : ∀ c, 0 ≤ raise c) : ChildSlice C where
  Coord := C
  Class := Unit
  Row := C × Option Bool
  output _ c := LinearMap.proj c
  offset _ _ := 0
  normal r := LinearMap.proj r.1
  bound r :=
    match r.2 with
    | none => raise r.1
    | some false => slope * (time - probeAt r.1) - 1
    | some true => slope * (probeAt r.1 - time) - 1
  outputPositive _ c _ hv := hv c
  ordinaryPositive r _ hv := hv r.1
  outputFloor _ c := ⟨(c, none), rfl, by simpa using hraise c⟩

end HirschJournal.Scheduler
