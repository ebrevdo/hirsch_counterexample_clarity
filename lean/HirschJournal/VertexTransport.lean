import HirschJournal.RootProduct
import HirschJournal.ProbeRowSupports

/-!
# Exact supported slices preserve the raised vertex invariant

The installed family can have redundant rows. Equality of the physical
slice with the translated native slice is sufficient, because both
tight-row criteria detect the extreme points of that slice.
-/

noncomputable section

open Set AffineMap

namespace HirschJournal.Scheduler

def restrictedBody {I R : Type} [Fintype I] (rows : R → BlockingRow I)
    (x : ℝ) (U : Set I) (y : I → ℝ) : Set (I → ℝ) :=
  {p | (∀ r, (rows r).SupportedOn U → 0 ≤ (rows r).slack (x,p)) ∧ ∀ i ∉ U, p i = y i}

/-- The physical supported tight-row condition implies an extreme point
on the corresponding restricted body. -/
theorem extreme_of_physical_motion {I R : Type} [Fintype I]
    (rows : R → BlockingRow I) (x : ℝ) (U : Set I) (y : I → ℝ)
    (feasible : ∀ r, (rows r).SupportedOn U → 0 ≤ (rows r).slack (x,y))
    (noMotion : ∀ d : I → ℝ, (∀ i ∉ U, d i = 0) →
      (∀ r, (rows r).SupportedOn U → (rows r).slack (x,y) = 0 → (rows r).normal d = 0) → d = 0) :
    y ∈ (restrictedBody rows x U y).extremePoints ℝ := by
  refine ⟨⟨feasible, fun _ _ => rfl⟩, ?_⟩
  intro left hleft right hright hseg
  obtain ⟨a,b,ha,hb,hab,hpoint⟩ := hseg
  have hz : left - y = 0 := by
    apply noMotion
    · intro i hi
      change left i - y i = 0
      rw [hleft.2 i hi, sub_self]
    · intro r hr ht
      have hleft₀ := hleft.1 r hr
      have hright₀ := hright.1 r hr
      have hvalue := congrArg (rows r).normal hpoint
      simp only [map_add, map_smul, smul_eq_mul] at hvalue
      change (rows r).normal y - (rows r).bound x = 0 at ht
      change 0 ≤ (rows r).normal left - (rows r).bound x at hleft₀
      change 0 ≤ (rows r).normal right - (rows r).bound x at hright₀
      have hp := mul_nonneg hb.le hright₀
      have hm := mul_nonneg ha.le hleft₀
      have hh := congrArg (fun w : ℝ => w * (rows r).bound x) hab
      have he : a * ((rows r).normal left - (rows r).bound x) = 0 := by linarith
      have hL := (mul_eq_zero.mp he).resolve_left ha.ne'
      rw [map_sub]
      linarith
  exact sub_eq_zero.mp hz

namespace ChildSlice

variable {C : Type} (slice : ChildSlice C)

abbrev RaisedLabel (U : Set slice.Coord) :=
  {r : slice.Row // Supported U (slice.normal r)} ⊕
    ({k : slice.Class × C // Supported U (slice.output k.1 k.2)} ⊕
      (↥(Uᶜ) × Bool))

/-- The fixed-time finite system of the native subtree, additional
raises, and equations freezing omitted coordinate values. -/
def raisedSystem (U : Set slice.Coord) (y : slice.Coord → ℝ) (raise : slice.Class → C → ℝ) :
    HirschNative.Halfspaces (slice.Coord → ℝ) (slice.RaisedLabel U) where
  normal
    | .inl r => slice.normal r.val
    | .inr (.inl k) => slice.output k.val.1 k.val.2
    | .inr (.inr (i,false)) => LinearMap.proj i.val
    | .inr (.inr (i,true)) => -LinearMap.proj i.val
  bound
    | .inl r => slice.bound r.val
    | .inr (.inl k) => raise k.val.1 k.val.2 - slice.offset k.val.1 k.val.2
    | .inr (.inr (i,false)) => y i.val
    | .inr (.inr (i,true)) => -y i.val

theorem raisedSystem_body (U : Set slice.Coord) (y : slice.Coord → ℝ) (raise : slice.Class → C → ℝ) :
    (slice.raisedSystem U y raise).body =
      {p | slice.RaisedFeasible U p raise ∧ ∀ i ∉ U, p i = y i} := by
  ext p
  constructor
  · intro h
    refine ⟨⟨fun r hr => h (.inl ⟨r,hr⟩), fun k c hr => ?_⟩, fun i hi => ?_⟩
    · exact sub_le_iff_le_add.mp (h (.inr (.inl ⟨(k,c),hr⟩)))
    · have hp : y i ≤ p i := h (.inr (.inr (⟨i,hi⟩,false)))
      have hn : -y i ≤ -p i := h (.inr (.inr (⟨i,hi⟩,true)))
      linarith
  · rintro ⟨⟨hF,hR⟩,hFix⟩ (r | k | ⟨i, b⟩)
    · exact hF r.val r.property
    · exact sub_le_iff_le_add.mpr (hR k.val.1 k.val.2 k.property)
    · cases b
      · exact (hFix i.val i.property).ge
      · change -y i.val ≤ -p i.val
        rw [hFix i.val i.property]

/-- A native restricted extreme point gives the precise no-motion
condition used by the module hierarchy. -/
theorem raised_noMotion_of_extreme [Finite C] (U : Set slice.Coord) (y : slice.Coord → ℝ)
    (raise : slice.Class → C → ℝ)
    (vertex : y ∈ ({p | slice.RaisedFeasible U p raise ∧ ∀ i ∉ U, p i = y i}).extremePoints ℝ) :
    slice.RaisedNoMotion U y raise := by
  classical
  have hV : y ∈ (slice.raisedSystem U y raise).body.extremePoints ℝ := by
    rwa [slice.raisedSystem_body]
  intro d outside hOld hRaised
  have h := (slice.raisedSystem U y raise).direction_mem_span
    (isExtreme_singleton.mpr hV) (mem_singleton y) (d := d) (fun row hr => by
      rcases row with r | k | ⟨i,b⟩
      · exact hOld r.val ⟨r.property,hr⟩
      · have he : slice.output k.val.1 k.val.2 y =
            raise k.val.1 k.val.2 - slice.offset k.val.1 k.val.2 := hr
        exact hRaised k.val.1 k.val.2 k.property (eq_sub_iff_add_eq.mp he)
      · cases b <;> simp [raisedSystem, outside i.val i.property])
  simpa using h

end ChildSlice

/-- The exact affine substitution used in the root chart. -/
def chartPoint {I J : Type} (e : J ≃ I) (shift : I → ℝ) (p : J → ℝ) : I → ℝ :=
  fun i => p (e.symm i) + shift i

theorem chartPoint_injective {I J : Type} (e : J ≃ I) (shift : I → ℝ) :
    Function.Injective (chartPoint e shift) := by
  intro a b h
  funext j
  have he := congrFun h (e j)
  simpa [chartPoint] using he

/-- Equality of installed and native supported slices transfers the
physical tight-row vertex to the native raised root product. -/
theorem native_root_vertex {I R C : Type} [Fintype I] [Finite C]
    (rows : R → BlockingRow I) (x : ℝ) (U : Set I)
    (slice : ChildSlice C) (chart : slice.Coord ≃ I) (offset : I → ℝ)
    (raise : slice.Class → C → ℝ) (native : slice.Coord → ℝ)
    (exactSlice : ∀ z,
      slice.RaisedFeasible (chart ⁻¹' U) z raise ↔
        ∀ r, (rows r).SupportedOn U → 0 ≤ (rows r).slack (x,chartPoint chart offset z))
    (hFeas : ∀ r, (rows r).SupportedOn U → 0 ≤ (rows r).slack (x,chartPoint chart offset native))
    (hVertex : ∀ d : I → ℝ, (∀ i ∉ U, d i = 0) →
      (∀ r, (rows r).SupportedOn U → (rows r).slack (x,chartPoint chart offset native) = 0 →
        (rows r).normal d = 0) → d = 0) :
    slice.RaisedFeasible (chart ⁻¹' U) native raise ∧
      slice.RaisedNoMotion (chart ⁻¹' U) native raise := by
  refine ⟨(exactSlice native).mpr hFeas, slice.raised_noMotion_of_extreme _ _ _ ?_⟩
  let physical := chartPoint chart offset
  have hv := extreme_of_physical_motion rows x U (physical native) hFeas hVertex
  refine ⟨⟨(exactSlice native).mpr hFeas,fun _ _ => rfl⟩, ?_⟩
  intro left hl right hr hseg
  have hmember (w : slice.Coord → ℝ)
      (hw : slice.RaisedFeasible (chart ⁻¹' U) w raise ∧ ∀ i ∉ chart ⁻¹' U, w i = native i) :
      physical w ∈ restrictedBody rows x U (physical native) := by
    refine ⟨(exactSlice w).mp hw.1, fun i hi => ?_⟩
    change w (chart.symm i) + offset i = native (chart.symm i) + offset i
    rw [hw.2]
    change chart (chart.symm i) ∉ U
    rwa [chart.apply_symm_apply]
  have hline : physical native ∈ openSegment ℝ (physical left) (physical right) := by
    obtain ⟨a,b,ha,hb,hab,he⟩ := hseg
    refine ⟨a,b,ha,hb,hab,?_⟩
    funext i
    have heq := congrFun he (chart.symm i)
    have h := congrArg (fun t : ℝ => t * offset i) hab
    change a * left (chart.symm i) + b * right (chart.symm i) = native (chart.symm i) at heq
    change a * (left (chart.symm i) + offset i) + b * (right (chart.symm i) + offset i) =
      native (chart.symm i) + offset i
    linarith
  exact chartPoint_injective chart offset (hv.2 (hmember left hl) (hmember right hr) hline)

end HirschJournal.Scheduler
