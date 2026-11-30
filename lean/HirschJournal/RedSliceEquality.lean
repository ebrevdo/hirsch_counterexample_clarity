import HirschJournal.ClassCoverage
import HirschJournal.NativeOrdinarySlice
import HirschJournal.ProbeRowSupports

/-! Red rows of the compiled scheduler match the native root outputs. -/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha T S : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype S]

omit [Fintype L] in
/-- The actual direct label uniquely determines the local class at a
fixed module height. -/
theorem direct_injective (height : ℕ) :
    Function.Injective (directOfLocal (L := L) (height := height)) := by
  cases height with
  | zero =>
    intro a b _
    cases a
    cases b
    rfl
  | succ h =>
    rintro ⟨b,i⟩ ⟨c,j⟩ he
    cases b <;> cases c
    · have hh : DirectClass.f i = DirectClass.f j := he
      exact congrArg (false, ·) (DirectClass.f.inj hh)
    · have hh : DirectClass.f i = DirectClass.g j := he
      cases hh
    · have hh : DirectClass.g i = DirectClass.f j := he
      cases hh
    · have hh : DirectClass.g i = DirectClass.g j := he
      exact congrArg (true, ·) (DirectClass.g.inj hh)

omit [DecidableEq Client] [Fintype Client] [Fintype L] [Fintype C] in
private theorem produced_unique (ms : List (ModulePlacement Client L C Alpha))
    (distinct : (ms.map Prod.fst).Nodup) {k j : ProducedClass ms}
    (sameClient : (origin ms k).1 = (origin ms j).1)
    (sameDirect : directOfLocal k.2 = directOfLocal j.2) : k = j := by
  rcases k with ⟨k,kc⟩
  rcases j with ⟨j,jc⟩
  have h := unique_client_of_nodup ms distinct _ (origin_mem ms ⟨k,kc⟩)
    _ (origin_mem ms ⟨j,jc⟩) sameClient
  change ms.get k = ms.get j at h
  have hj := (distinct.of_map Prod.fst).injective_get h
  subst j
  have hc : kc = jc := direct_injective _ sameDirect
  subst jc
  rfl

variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C Alpha → LevelSlice L C T S)

local notation "Native" => nativeSlice fallback ms time slope probes load
local notation "Names" => declaredNames fallback ms time slope probes load
local notation "Route" => classRoute fallback ms time slope probes load
local notation "Product" => nativeProduct fallback ms time slope probes load

/-- The semantic data identifying the root chart readings. These equalities
are precisely those proved from the uniform height parameters. -/
structure RootReadData (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
    (time slope : ℝ) (probes : C → ℝ)
    (load : ModulePlacement Client L C Alpha → LevelSlice L C T S) where
  distinct : (ms.map Prod.fst).Nodup
  attach : ∀ m ∈ ms, ∃ root ∈ ms, ∃ path, AttachmentChain ms m root path
  ε : ℕ → ℝ
  heps : ∀ h, 0 < ε h
  shift : ℕ → ℝ
  ownerHeight : Client → ℕ
  owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height
  scale : ∀ n ∈ ms, 0 < n.2.height → (load n).data.ε = ε n.2.height
  childShift : ∀ n ∈ ms, 0 < n.2.height → (load n).data.childShift = shift (n.2.height-1)
  zeroRoot : ∀ a : Roots ms, shift a.val.2.height = 0

variable {fallback ms time slope probes load}
variable (d : RootReadData fallback ms time slope probes load)

def RootReadData.outputs : Outputs (Declared (entries ms)) (ProducedClass ms) C :=
  allPhysicalOutputs ms d.attach d.ε d.heps

def RootReadData.offset : Declared (entries ms) → ℝ :=
  fun i => shiftVector d.ownerHeight d.shift i.val

omit [Fintype Client] in
private theorem RootReadData.native_witness
    (a : Roots ms) (k : (rootChild fallback ms time slope probes load a).Class) :
    ∃ j : ProducedClass ms,
      (origin ms j).1 = ((Route) a.val.2.height a.val k).client ∧
      directOfLocal j.2 = ((Route) a.val.2.height a.val k).direct ∧
      ∀ c (y : Declared (entries ms) → ℝ),
        d.outputs.value j c y =
          ((Native) a.val.2.height a.val).output k c ((y-d.offset) ∘ (Names) a.property.1 rfl) +
            ((Native) a.val.2.height a.val).offset k c := by
  obtain ⟨j,ho,hd,h⟩ := native_root_reading fallback ms time slope probes load
    d.distinct d.attach d.ε d.shift d.heps d.ownerHeight d.owner d.scale d.childShift
    a.val a.property.1 a.property.2 (d.zeroRoot a) k
  refine ⟨j,ho,hd,fun c y => ?_⟩
  have he := h c y
  dsimp only at he
  have hp : ((Coordinate.extend (declaredIn (entries ms)) y - shiftVector d.ownerHeight d.shift)
        ∘ (coordinateNames fallback ms time slope probes load a.val.2.height a.val)) =
      (y-d.offset) ∘ (Names) a.property.1 rfl := by
    funext i
    change Coordinate.extend (declaredIn (entries ms)) y
      ((declaredIn (entries ms)) ((Names) a.property.1 rfl i)) - d.offset ((Names) a.property.1 rfl i) =
      y ((Names) a.property.1 rfl i) - d.offset ((Names) a.property.1 rfl i)
    rw [Coordinate.extend_at]
  rw [hp] at he
  exact he

/-- Class index and color are preserved from the native root to the
physical driver. -/
def RootReadData.classId (a : Roots ms)
    (k : (rootChild fallback ms time slope probes load a).Class) : ProducedClass ms :=
  Classical.choose (d.native_witness a k)

omit [Fintype Client] in
theorem RootReadData.reading (a : Roots ms)
    (k : (rootChild fallback ms time slope probes load a).Class) (c : C)
    (y : Declared (entries ms) → ℝ) :
    d.outputs.value (d.classId a k) c y =
      ((Native) a.val.2.height a.val).output k c ((y-d.offset) ∘ (Names) a.property.1 rfl) +
        ((Native) a.val.2.height a.val).offset k c :=
  (Classical.choose_spec (d.native_witness a k)).2.2 c y

omit [Fintype Client] in
theorem RootReadData.origin_eq (a : Roots ms)
    (k : (rootChild fallback ms time slope probes load a).Class) :
    (origin ms (d.classId a k)).1 = ((Route) a.val.2.height a.val k).client :=
  (Classical.choose_spec (d.native_witness a k)).1

omit [Fintype Client] in
theorem RootReadData.classes_covered (j : ProducedClass ms) :
    ∃ (a : Roots ms) (k : (rootChild fallback ms time slope probes load a).Class), d.classId a k = j := by
  obtain ⟨root,hroot,path,hchain,k,hroute⟩ :=
    actual_class_covered fallback ms time slope probes load d.attach j
  let a : Roots ms := ⟨root,hroot,hchain.ends_at_root⟩
  refine ⟨a,k, produced_unique ms d.distinct ?_ ?_⟩
  · exact (d.origin_eq a k).trans (congrArg ClassRoute.client hroute)
  · have h := (Classical.choose_spec (d.native_witness a k)).2.1
    exact h.trans (congrArg ClassRoute.direct hroute)

/-- Pull the physical raises back to the same finite root-class family. -/
def RootReadData.raises (raise : ProducedClass ms → C → ℝ) (k : (Product).Class) (c : C) : ℝ :=
  raise (d.classId k.1 k.2) c

omit [Fintype Client] in
private theorem RootReadData.normal_eq (a : Roots ms)
    (k : (rootChild fallback ms time slope probes load a).Class) (c : C) :
    d.outputs.value (d.classId a k) c =
      (((Native) a.val.2.height a.val).output k c).comp
        (LinearMap.pi fun i => LinearMap.proj ((Names) a.property.1 rfl i)) := by
  apply LinearMap.ext
  intro y
  have hy := d.reading a k c y
  have hz := d.reading a k c 0
  let n := ((Native) a.val.2.height a.val).output k c
  let e := (Names) a.property.1 rfl
  change d.outputs.value (d.classId a k) c y = n ((y-d.offset) ∘ e) + _ at hy
  change d.outputs.value (d.classId a k) c 0 = n ((0-d.offset) ∘ e) + _ at hz
  change d.outputs.value (d.classId a k) c y = n (y ∘ e)
  rw [show (y-d.offset) ∘ e = (y ∘ e) - (d.offset ∘ e) from rfl, map_sub] at hy
  rw [show (0-d.offset) ∘ e = 0 - (d.offset ∘ e) from rfl, map_zero, map_sub, map_zero] at hz
  linarith

theorem RootReadData.red_supported (a : Roots ms)
    (k : (rootChild fallback ms time slope probes load a).Class) (c : C)
    (raise : ProducedClass ms → C → ℝ) (U : Set (Declared (entries ms))) :
    (d.outputs.red (d.classId a k) c (raise (d.classId a k) c)).SupportedOn U ↔
      Supported ((Names) a.property.1 rfl ⁻¹' U) (((Native) a.val.2.height a.val).output k c) := by
  change Localization.supports (coefficient (d.outputs.value (d.classId a k) c)) U ↔ _
  rw [d.normal_eq]
  exact supported_reading_iff _ (declaredEmbedding fallback ms time slope probes load
    d.distinct a.property.1 rfl) (((Native) a.val.2.height a.val).outputPositive k c)

/-- Both ways of testing the red rows agree, on every restriction.
Every native raised output has its real representative, and every
representative in the driver occurs in a native root. -/
theorem RootReadData.red_exact (raise : ProducedClass ms → C → ℝ)
    (U : Set (Declared (entries ms))) (y : Declared (entries ms) → ℝ) :
    RootRaisesFeasible fallback ms time slope probes load U (y-d.offset) (d.raises raise) ↔
      ∀ j c, (d.outputs.red j c (raise j c)).SupportedOn U →
        0 ≤ (d.outputs.red j c (raise j c)).slack (time,y) := by
  constructor
  · intro h j c hj
    obtain ⟨a,k,he⟩ := d.classes_covered j
    rw [← he] at hj ⊢
    have hn := h a k c ((d.red_supported a k c raise U).mp hj)
    rw [d.outputs.red_slack, sub_nonneg, d.reading]
    exact hn
  · intro h a k c
    dsimp only
    intro hr
    have hh := h (d.classId a k) c ((d.red_supported a k c raise U).mpr hr)
    rwa [d.outputs.red_slack, sub_nonneg, d.reading] at hh

/-- A supported ordinary color-pair row retains both of its outputs. -/
theorem pair_retains_outputs {I K Color : Type} [Fintype I]
    (out : Outputs I K Color) (gap : ℝ) (k : K) (pair : ColorPair Color)
    (U : Set I) (ret : (out.pair gap k pair).SupportedOn U) :
    (out.red k pair.val.1 0).SupportedOn U ∧ (out.red k pair.val.2 0).SupportedOn U := by
  constructor
  · intro i hi
    apply ret i
    change coefficient (out.value k pair.val.1) i + coefficient (out.value k pair.val.2) i > 0
    exact add_pos_of_pos_of_nonneg hi ((out.red k pair.val.2 0).nonneg_coefficients i)
  · intro i hi
    apply ret i
    change coefficient (out.value k pair.val.1) i + coefficient (out.value k pair.val.2) i > 0
    exact add_pos_of_nonneg_of_pos ((out.red k pair.val.1 0).nonneg_coefficients i) hi

/-- The constant global pair rows are redundant in the native probe
slices, where the actual pair gap is already supplied locally. -/
theorem RootReadData.pair_redundant (raise : ProducedClass ms → C → ℝ)
    (gap : ℝ) (gaps : ∀ a : Roots ms,
      (rootChild fallback ms time slope probes load a).PairGap gap)
    (U : Set (Declared (entries ms))) (y : Declared (entries ms) → ℝ)
    (feasible : (Product).RaisedFeasible
      ((productNames fallback ms time slope probes load) ⁻¹' U)
      ((y-d.offset) ∘ productNames fallback ms time slope probes load) (d.raises raise))
    (j : ProducedClass ms) (p : ColorPair C)
    (retained : (d.outputs.pair gap j p).SupportedOn U) :
    0 ≤ (d.outputs.pair gap j p).slack (time,y) := by
  obtain ⟨a,k,he⟩ := d.classes_covered j
  rw [← he] at retained ⊢
  let f := rootChild fallback ms time slope probes load
  have hlocal (r : (f a).Row)
      (hr : Supported ((Names) a.property.1 rfl ⁻¹' U) ((f a).normal r)) :
      (f a).bound r ≤ (f a).normal r ((y-d.offset) ∘ (Names) a.property.1 rfl) := by
    have he := (Blocks.supported_composed_projection
      (X := fun a => (f a).Coord) (a := a)
      (U := (productNames fallback ms time slope probes load) ⁻¹' U) ((f a).normal r)).mpr hr
    exact feasible.1 ⟨a,r⟩ he
  obtain ⟨hL,hR⟩ := pair_retains_outputs d.outputs gap (d.classId a k) p U retained
  have hlo := gaps a _ _ hlocal k p
    ((d.red_supported a k p.val.1 (fun _ _ => 0) U).mp hL)
    ((d.red_supported a k p.val.2 (fun _ _ => 0) U).mp hR)
  rw [d.outputs.pair_slack, sub_nonneg, d.reading, d.reading]
  exact hlo

end HirschJournal.Scheduler.Layout
