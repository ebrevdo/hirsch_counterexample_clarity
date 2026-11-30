import HirschJournal.Signal
import HirschJournal.Cap

/-!
# The state selected by a probe vertex (§4.3)

The upper hull is obtained by adding the positive orthant to a convex hull.
Consequently its extreme points are states. Fixing some coordinates at zero
gives an extreme subset of this hull, so its vertices are still states.
-/

noncomputable section

open Set
open scoped Pointwise

namespace HirschJournal.Signal

variable {I : Type}

private theorem hull_subset_upper (states : Set (I → ℝ)) : convexHull ℝ states ⊆ upperHull states :=
  fun x hx => Set.mem_add.mpr ⟨x,hx,0,(show (0 : I → ℝ) ≤ 0 from le_rfl),add_zero x⟩

/-- §4.3. A positive orthant contribution gives a nontrivial segment through
the point. Every extreme point therefore comes from the original state set. -/
theorem extreme_upperHull_is_state {states : Set (I → ℝ)} {x : I → ℝ}
    (extreme : x ∈ (upperHull states).extremePoints ℝ) : x ∈ states := by
  obtain ⟨s, hs, r, hr, hrx⟩ := Set.mem_add.mp extreme.1
  have other : s + (r+r) ∈ upperHull states :=
    Set.mem_add.mpr ⟨s,hs,r+r,(show 0 ≤ r+r from add_nonneg hr hr),rfl⟩
  have inside : x ∈ openSegment ℝ s (s+(r+r)) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    rw [← hrx]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsx := extreme.2 (hull_subset_upper states hs) other inside
  apply extremePoints_convexHull_subset (𝕜 := ℝ)
  exact inter_extremePoints_subset_extremePoints_of_subset (hull_subset_upper states)
    ⟨hsx ▸ hs,extreme⟩

/-- §4.3. The zero slice is a face. A positive convex combination of
nonnegative coordinates can vanish only when both endpoint coordinates vanish. -/
theorem zeroSlice_extreme {states : Set (I → ℝ)} (nonnegative : states ⊆ Ici 0)
    (fixed : Set I) : IsExtreme ℝ (upperHull states)
      {q ∈ upperHull states | ∀ i ∈ fixed, q i = 0} := by
  have upperNonnegative {q : I → ℝ} (hq : q ∈ upperHull states) : 0 ≤ q := by
    obtain ⟨s, hs, r, hr, rfl⟩ := Set.mem_add.mp hq
    exact add_nonneg (convexHull_min nonnegative (convex_Ici _) hs) hr
  refine ⟨fun _ h => h.1, ?_⟩
  rintro x hx y hy q hq ⟨a,b,ha,hb,_,hcombo⟩
  refine ⟨hx, fun i hi => ?_⟩
  have eq : a*x i + b*y i = 0 := (congrFun hcombo i).trans (hq.2 i hi)
  have hax := mul_nonneg ha.le (upperNonnegative hx i)
  have hby := mul_nonneg hb.le (upperNonnegative hy i)
  exact (mul_eq_zero.mp (show a*x i = 0 by linarith)).resolve_left ha.ne'

/-- §4.3. Sending the fixed coordinates to zero at a feasible vertex of the slice
selects a state vanishing on those coordinates. -/
theorem zeroSlice_vertex_is_state {states : Set (I → ℝ)} (nonnegative : states ⊆ Ici 0)
    {fixed : Set I} {x : I → ℝ}
    (vertex : x ∈ ({q ∈ upperHull states | ∀ i ∈ fixed, q i = 0}).extremePoints ℝ) :
    x ∈ states ∧ ∀ i ∈ fixed, x i = 0 :=
  ⟨extreme_upperHull_is_state ((zeroSlice_extreme nonnegative fixed).extremePoints_subset_extremePoints
    vertex), vertex.1.2⟩

variable [Fintype I]

/-- §4.2. The signal coefficient polyhedron has two box rows per coordinate
and one additional row per state. Its extreme points label the signal rows. -/
def coefficientSystem (states : Set (I → ℝ)) : HirschNative.Halfspaces (I → ℝ) (I ⊕ I ⊕ states) where
  normal
    | .inl i => LinearMap.proj i
    | .inr (.inl i) => -LinearMap.proj i
    | .inr (.inr s) => price s.val
  bound
    | .inl _ => 0
    | .inr (.inl _) => -1
    | .inr (.inr _) => 1

private theorem coefficientSystem_body (states : Set (I → ℝ)) :
    (coefficientSystem states).body = testBody states := by
  ext c
  constructor
  · intro hc
    refine ⟨fun i => ⟨hc (.inl i), ?_⟩, fun s hs => ?_⟩
    · simpa [coefficientSystem] using hc (.inr (.inl i))
    · rw [price_comm c s]
      exact hc (.inr (.inr ⟨s,hs⟩))
  · rintro ⟨bounds, valid⟩ (i | i | s)
    · exact (bounds i).1
    · simpa [coefficientSystem] using (bounds i).2
    · change 1 ≤ price s.val c
      rw [price_comm]
      exact valid _ s.property

/-- §4.2. There really are finitely many signal rows. -/
theorem finite_signal_rows {states : Set (I → ℝ)} (finite : states.Finite) :
    ((testBody states).extremePoints ℝ).Finite := by
  let _ := finite.fintype
  have hclosed := (coefficientSystem states).closed_body
  have hcompact : IsCompact (coefficientSystem states).body := isCompact_Icc.of_isClosed_subset
    hclosed (fun x hx => by
      rw [coefficientSystem_body] at hx
      exact ⟨fun i => (hx.1 i).1, fun i => (hx.1 i).2⟩)
  rw [← coefficientSystem_body]
  exact ((coefficientSystem states).finite_vertex_hull hcompact).1

end HirschJournal.Signal
