import HirschJournal.ModuleMotions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The local scheduler vertex alternative

These lemmas use the actual §4.1 inequalities. They first detect the
small and large labels and then prove positive child descent at the
price label supplied by the selected bundle.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler.ModuleData

variable {L C D K T S B : Type} [Fintype L] (data : ModuleData L C D K T S B)

theorem f_link_retained {U : Set (Coord L C D)} {i : L} {c : C} (h : fCoord i c ∈ U) :
    data.Retained U (.fLink i c) :=
  data.retained_single h rfl

theorem g_link_retained {U : Set (Coord L C D)} {i : L} {c : C} (h : gCoord i c ∈ U) :
    data.Retained U (.gLink i c) :=
  data.retained_single h rfl

theorem p_floor_retained {U : Set (Coord L C D)} {i : L}
    (hw : wCoord i ∈ U) (hp : pCoord i ∈ U) :
    data.Retained U (.pFloor i) := by
  intro direction hz
  simp [normal, P, W, hz _ hw, hz _ hp]

theorem f_pair_retained_colors {U : Set (Coord L C D)} {i : L}
    (pair : ColorPair C) (h : data.Retained U (.fPair i pair)) :
    fCoord i pair.val.1 ∈ U ∧ fCoord i pair.val.2 ∈ U := by
  classical
  constructor
  · apply data.retained_of_unit h
    rw [data.f_unit_normal]
    simp [indicator, Ne.symm pair.property]
  · apply data.retained_of_unit h
    rw [data.f_unit_normal]
    simp [indicator, pair.property]

theorem g_pair_retained_colors {U : Set (Coord L C D)} {i : L}
    (pair : ColorPair C) (h : data.Retained U (.gPair i pair)) :
    gCoord i pair.val.1 ∈ U ∧ gCoord i pair.val.2 ∈ U := by
  classical
  constructor
  · apply data.retained_of_unit h
    rw [data.g_unit_normal]
    simp [indicator, Ne.symm pair.property]
  · apply data.retained_of_unit h
    rw [data.g_unit_normal]
    simp [indicator, pair.property]

theorem f_link_other_lower {U : Set (Coord L C D)} {point : Space L C D}
    (hf : data.Feasible U point) {i : L} {c : C}
    (hret : fCoord i c ∈ U) (hc : c ≠ data.probeColor) :
    data.z point i ≤ F i c point := by
  have h := hf (.fLink i c) (data.f_link_retained hret)
  simp only [bound, data.o_other hc, sub_zero, normal, LinearMap.proj_apply] at h
  change W i point - data.baseline ≤ W i point + point (fCoord i c)
  linarith

/-- A label is small when a pair with the probed F output is tight. -/
def Small (U : Set (Coord L C D)) (point : Space L C D) (i : L) : Prop :=
  ∃ pair : ColorPair C, (pair.val.1 = data.probeColor ∨ pair.val.2 = data.probeColor) ∧
    data.Tight U point (.fPair i pair)

/-- §4.3, the gap. Tight pairs give z ≤ μ. All other labels have z > 1
when the probed F floors are slack. -/
theorem label_gap {U : Set (Coord L C D)} {point : Space L C D}
    (hf : data.Feasible U point) (hv : data.NoMotion U point)
    (hη : data.eta ≤ data.mu) {i : L}
    (hret : fCoord i data.probeColor ∈ U)
    (hraise : 0 ≤ data.fRaise i data.probeColor)
    (hslack : data.fRaise i data.probeColor < F i data.probeColor point) :
    (data.Small U point i → data.z point i ≤ data.mu) ∧
      (¬data.Small U point i → 1 < data.z point i) := by
  have hpos : 0 < F i data.probeColor point := hraise.trans_lt hslack
  constructor
  · rintro ⟨pair, hcolor, hPair⟩
    have hretains := data.f_pair_retained_colors pair hPair.1
    have he : F i pair.val.1 point + F i pair.val.2 point = data.eta := hPair.2
    rcases hcolor with h | h
    · have hother : pair.val.2 ≠ data.probeColor := fun he => pair.property (h.trans he.symm)
      have hl := data.f_link_other_lower hf hretains.2 hother
      rw [h] at he
      linarith
    · have hother : pair.val.1 ≠ data.probeColor := fun he => pair.property (he.trans h.symm)
      have hl := data.f_link_other_lower hf hretains.1 hother
      rw [h] at he
      linarith
  · intro hlarge
    have hlink : data.Tight U point (.fLink i data.probeColor) := by
      rcases data.f_unit_tight hv hret with h | h | h
      · exact h
      · exact False.elim (hslack.ne' h.2)
      · exact False.elim (hlarge h)
    have h := hlink.2
    simp only [normal, bound, data.o_probe, LinearMap.proj_apply] at h
    change 1 < W i point - data.baseline
    change 0 < W i point + point (fCoord i data.probeColor) at hpos
    linarith

/-- The G link in terms of the child-raise variable. -/
theorem G_sub_link {point : Space L C D} {i : L} {c : C} (hε : data.ε ≠ 0) :
    G i c point - data.ε * (-data.theta point i / 2 + data.lambda * (1 - 2 * data.o c)) =
      data.normal (.gLink i c) point - data.bound (.gLink i c) := by
  simp only [G, theta, normal, bound, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  field_simp
  ring

theorem G_link_lower {U : Set (Coord L C D)} {point : Space L C D}
    (hf : data.Feasible U point) (hε : data.ε ≠ 0) {i : L} {c : C}
    (hc : gCoord i c ∈ U) :
    data.ε * (-data.theta point i / 2 + data.lambda * (1 - 2 * data.o c)) ≤ G i c point := by
  have h := hf (.gLink i c) (data.g_link_retained hc)
  have he := data.G_sub_link (point := point) (i := i) (c := c) hε
  linarith

omit [Fintype L] in
theorem Y_sub_raise {point : Space L C D} {k : K} {c : C} (hε : data.ε ≠ 0) :
    data.Y point k c - data.yRaise k c =
      data.ε * (data.childValue point k c -
        (data.theta point (data.attach k) + data.yRaise k c / data.ε)) := by
  simp only [Y, yOffset, propagated, childValue, theta, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, smul_eq_mul]
  field_simp
  ring

omit [Fintype L] in
/-- The induced child raise is within the allowance, and the old and new
floor slacks vanish at exactly the same points. -/
theorem child_raise_transfers {point : Space L C D} {k : K} {c : C}
    (hε : 0 < data.ε) (hLambda : 0 < data.lambda) (hδ : data.lambda < data.δ / 4)
    (hθ : 0 < data.theta point (data.attach k))
    (hθupper : data.theta point (data.attach k) ≤ data.δ)
    (hraise : 0 ≤ data.yRaise k c ∧ data.yRaise k c ≤ data.eta) :
    let raise := data.theta point (data.attach k) + data.yRaise k c / data.ε
    0 < raise ∧ raise ≤ 2 * data.δ ∧
      (data.yRaise k c ≤ data.Y point k c ↔ raise ≤ data.childValue point k c) ∧
      (data.Y point k c = data.yRaise k c ↔ data.childValue point k c = raise) := by
  let raise := data.theta point (data.attach k) + data.yRaise k c / data.ε
  have hsmall : data.yRaise k c / data.ε ≤ data.lambda / 4 := by
    apply (div_le_iff₀ hε).mpr
    unfold eta at hraise
    linarith [hraise.2]
  have hrpos : 0 < raise := add_pos_of_pos_of_nonneg hθ (div_nonneg hraise.1 hε.le)
  have hrbound : raise ≤ 2 * data.δ := by
    dsimp only [raise]
    linarith
  have hs := data.Y_sub_raise (point := point) (k := k) (c := c) hε.ne'
  change data.Y point k c - data.yRaise k c = data.ε * (data.childValue point k c - raise) at hs
  refine ⟨hrpos, hrbound, ?_, ?_⟩
  · rw [← sub_nonneg, hs, mul_nonneg_iff_of_pos_left hε, sub_nonneg]
  · rw [← sub_eq_zero, hs, mul_eq_zero, or_iff_right hε.ne', sub_eq_zero]

omit [Fintype L] in
/-- The pair row propagated from a child is strict after the selected
positive raise. The child's own pair gap is sixteen times δ. -/
theorem propagated_pair_strict {point : Space L C D} {k : K} (pair : ColorPair C)
    (hε : 0 < data.ε) (hLambda : data.lambda < data.δ / 4) (hδ : 0 < data.δ)
    (hθ : data.theta point (data.attach k) ≤ data.δ)
    (hchild : 16 * data.δ ≤ data.childValue point k pair.val.1 +
      data.childValue point k pair.val.2) :
    data.eta < data.Y point k pair.val.1 + data.Y point k pair.val.2 := by
  have hprop (c : C) : data.Y point k c = data.ε *
      (data.childValue point k c - data.theta point (data.attach k)) := by
    simp only [Y, yOffset, propagated, childValue, theta, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, smul_eq_mul]
    field_simp
    ring
  rw [hprop, hprop, ← mul_add]
  unfold eta
  rw [show data.ε * data.lambda / 4 = data.ε * (data.lambda / 4) by ring]
  apply mul_lt_mul_of_pos_left _ hε
  linarith

end HirschJournal.Scheduler.ModuleData
