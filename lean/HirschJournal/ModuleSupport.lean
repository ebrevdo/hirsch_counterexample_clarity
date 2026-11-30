import HirschJournal.ModuleMotions

/-!
# Support of propagated output rows

Because the physical output normals have nonnegative coefficients, a
retained propagated floor or pair retains its constituent child floors.
This formalizes the support claim at the end of §4.1.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler

/-- A linear form depends only on the retained coordinates. -/
def Supported {I : Type} (U : Set I) (m : (I → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ v, (∀ i ∈ U, v i = 0) → m v = 0

private theorem support_left_of_add {I : Type} {U : Set I}
    {a b : (I → ℝ) →ₗ[ℝ] ℝ} (ha : ∀ v, 0 ≤ v → 0 ≤ a v)
    (hb : ∀ v, 0 ≤ v → 0 ≤ b v) (hs : Supported U (a + b)) : Supported U a := by
  intro v hv
  let p : I → ℝ := fun i => max (v i) 0
  let n : I → ℝ := fun i => max (-v i) 0
  have he : v = p - n := by
    funext i
    change v i = max (v i) 0 - max (-v i) 0
    by_cases h : 0 ≤ v i
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · have hn := le_of_not_ge h
      rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_sub, neg_neg]
  have hzero x (hx : ∀ i ∈ U, x i = 0) (hpos : 0 ≤ x) : a x = 0 := by
    have hsum : a x + b x = 0 := hs x hx
    linarith [ha x hpos, hb x hpos]
  have hp : a p = 0 := hzero p (fun i hi => by simp [p, hv i hi])
    (fun i => le_max_right _ _)
  have hn : a n = 0 := hzero n (fun i hi => by simp [n, hv i hi])
    (fun i => le_max_right _ _)
  rw [he, map_sub, hp, hn, sub_zero]

namespace ModuleData

variable {L C D K T S B : Type} [Fintype L] (data : ModuleData L C D K T S B)

omit [Fintype L] in
theorem propagated_nonnegative (hε : 0 ≤ data.ε)
    {k : K} {c : C} (houtput : ∀ v, 0 ≤ v → 0 ≤ data.output k c v)
    (v : Space L C D) (hv : 0 ≤ v) : 0 ≤ data.propagated k c v := by
  have hp : 0 ≤ P (data.attach k) v := add_nonneg (hv _) (hv _)
  have ho := houtput (childProjection v) (fun i => hv (childCoord i))
  exact add_nonneg hp (mul_nonneg hε ho)

/-- Each constituent output of a supported propagated pair is supported. -/
theorem y_pair_retained_floors {U : Set (Coord L C D)} {k : K} (pair : ColorPair C)
    (hε : 0 ≤ data.ε)
    (houtput : ∀ c v, 0 ≤ v → 0 ≤ data.output k c v)
    (hret : data.Retained U (.yPair k pair)) :
    data.Retained U (.yFloor k pair.val.1) ∧ data.Retained U (.yFloor k pair.val.2) := by
  have hl := data.propagated_nonnegative hε (houtput pair.val.1)
  have hr := data.propagated_nonnegative hε (houtput pair.val.2)
  change Supported U (data.propagated k pair.val.1 + data.propagated k pair.val.2) at hret
  refine ⟨support_left_of_add hl hr hret, ?_⟩
  change Supported U (data.propagated k pair.val.2)
  exact support_left_of_add hr hl (by rwa [add_comm])

/-- The ordinary child floor is retained whenever its propagated floor
is retained, for a child output with nonnegative coefficients. -/
theorem child_floor_retained_of_y_floor {U : Set (Coord L C D)} {k : K} {c : C}
    (hε : 0 < data.ε)
    (houtput : ∀ v, 0 ≤ v → 0 ≤ data.output k c v)
    (hret : data.Retained U (.yFloor k c))
    {r : B} (hrow : data.childNormal r = data.output k c) :
    data.Retained U (.child r) := by
  let a := data.ε • (data.output k c).comp (childProjection (L := L) (C := C))
  let b := P (D := D) (C := C) (data.attach k)
  have hs : Supported U (a + b) := by
    change Supported U (b + a) at hret
    rwa [add_comm]
  have ha : ∀ v, 0 ≤ v → 0 ≤ a v := fun v hv =>
    mul_nonneg hε.le (houtput _ (fun i => hv (childCoord i)))
  have hb : ∀ v, 0 ≤ v → 0 ≤ b v := fun v hv => add_nonneg (hv _) (hv _)
  have h := support_left_of_add ha hb hs
  intro v hv
  have hz : data.ε * data.output k c (childProjection v) = 0 := h v hv
  rw [normal, hrow]
  exact (mul_eq_zero.mp hz).resolve_left hε.ne'

/-- A nonnegative ordinary child floor gives a nonnegative child reading
wherever the propagated floor is in the retained system. -/
theorem child_value_nonnegative_of_retained {U : Set (Coord L C D)}
    {point : Space L C D} (hf : data.Feasible U point) {k : K} {c : C}
    (hε : 0 < data.ε)
    (houtput : ∀ v, 0 ≤ v → 0 ≤ data.output k c v)
    (hret : data.Retained U (.yFloor k c))
    {r : B} (hrow : data.childNormal r = data.output k c)
    (hfloor : 0 ≤ data.childBound r + data.outputOffset k c) : 0 ≤ data.childValue point k c := by
  have he := hf (.child r) (data.child_floor_retained_of_y_floor hε houtput hret hrow)
  simp only [normal, hrow, LinearMap.comp_apply] at he
  exact hfloor.trans (add_le_add_left he _)

end ModuleData

end HirschJournal.Scheduler
