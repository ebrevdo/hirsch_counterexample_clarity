import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The signal at a probe (§4.2)

The rows at a probe test vectors in the unit cube against the finite state set.
They detect membership in the convex hull of the states plus the positive orthant,
after the positive part of the signal is divided by its mass. All constructions
in this file use the states and inequalities of the journal manuscript.
-/

noncomputable section

namespace HirschJournal.Signal

open Set
open scoped Pointwise BigOperators

variable {I : Type*} [Fintype I]

/-- §4.2. The upper hull of the states permits an arbitrary nonnegative addition. -/
def upperHull (states : Set (I → ℝ)) : Set (I → ℝ) :=
  convexHull ℝ states + Ici 0

/-- §4.2. The linear reading of a state by coefficients indexed by its labels. -/
def price (c : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, c i • LinearMap.proj i

theorem price_apply (c x : I → ℝ) : price c x = ∑ i, c i * x i := by
  simp [price, LinearMap.sum_apply]

/-- §4.2. Membership in the compact polyhedron of coefficients denoted by Dₓ. -/
def IsTest (states : Set (I → ℝ)) (c : I → ℝ) : Prop :=
  (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ ∀ s ∈ states, 1 ≤ price c s

/-- §4.2. Each test is valid on the convex upper hull of the states. -/
theorem test_upperHull {states : Set (I → ℝ)} {c q : I → ℝ}
    (test : IsTest states c) (hq : q ∈ upperHull states) : 1 ≤ price c q := by
  obtain ⟨s, hs, r, hr, rfl⟩ := Set.mem_add.mp hq
  have hull : convexHull ℝ states ⊆ (price c) ⁻¹' Ici 1 :=
    convexHull_min test.2 ((convex_Ici (1 : ℝ)).linear_preimage (price c))
  have nonneg : 0 ≤ price c r := by
    rw [price_apply]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (test.1 i).1 (hr i)
  exact (hull hs).trans (by rw [map_add]; linarith)

private theorem dual_apply (f : StrongDual ℝ (I → ℝ)) (x : I → ℝ) :
    f x = ∑ i, f (Pi.basisFun ℝ I i) * x i := by
  conv_lhs => rw [← (Pi.basisFun ℝ I).sum_repr x]
  simp only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm]

/-- §4.2. A vector outside the upper hull is separated by nonnegative prices.
The positive coordinate rays rule out every negative coefficient. -/
private theorem separating_prices {states : Set (I → ℝ)} (finite : states.Finite)
    (inhabited : states.Nonempty) {q : I → ℝ} (hq : 0 ≤ q) (outside : q ∉ upperHull states) :
    ∃ c : I → ℝ, (∀ i, 0 ≤ c i) ∧ price c q < 1 ∧ ∀ s ∈ states, 1 ≤ price c s := by
  classical
  have hc : Convex ℝ (upperHull states) := (convex_convexHull ..).add (convex_Ici _)
  have hclosed : IsClosed (upperHull states) :=
    isClosed_Ici.add_left_of_isCompact (finite.isCompact_convexHull ℝ)
  obtain ⟨f, u, hqf, hstates⟩ := geometric_hahn_banach_point_closed hc hclosed outside
  let d i := f (Pi.basisFun ℝ I i)
  have embed {s : I → ℝ} (hs : s ∈ states) : s ∈ upperHull states :=
    Set.mem_add.mpr ⟨s, subset_convexHull ℝ _ hs, 0, (show (0 : I → ℝ) ≤ 0 from le_rfl), add_zero _⟩
  have hd (i : I) : 0 ≤ d i := by
    by_contra! hneg
    obtain ⟨s, hs⟩ := inhabited
    let t := (f s - u + 1) / (-d i)
    have hfs := hstates s (embed hs)
    have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ray : t • Pi.basisFun ℝ I i ∈ Ici (0 : I → ℝ) := by
      intro j
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply, Pi.single_apply]
      split <;> simp [ht]
    have bound := hstates _ (Set.mem_add.mpr ⟨s, subset_convexHull ℝ _ hs,
      _, ray, rfl⟩)
    rw [map_add, map_smul, smul_eq_mul] at bound
    change u < f s + t * d i at bound
    have ht' : t * (-d i) = f s - u + 1 := div_mul_cancel₀ _ (by linarith)
    linarith
  have hu : 0 < u := lt_of_le_of_lt (by
    rw [dual_apply]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (hq i)) hqf
  let c i := d i / u
  have normalize (x : I → ℝ) : price c x = f x / u := by
    rw [price_apply, dual_apply, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by dsimp [c, d]; ring
  exact ⟨c, fun i => div_nonneg (hd i) hu.le, by rwa [normalize, div_lt_one hu],
    fun s hs => by rw [normalize, le_div_iff₀ hu, one_mul]; exact (hstates s (embed hs)).le⟩

/-- §4.2. Clipping a separating coefficient to one preserves every state test,
since every positive state entry is at least one. -/
theorem clamp_isTest {states : Set (I → ℝ)} (entries : ∀ s ∈ states, ∀ i, s i = 0 ∨ 1 ≤ s i)
    {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) (tests : ∀ s ∈ states, 1 ≤ price c s) :
    IsTest states (fun i => min (c i) 1) := by
  refine ⟨fun i => ⟨le_min (hc i) zero_le_one, min_le_right ..⟩, fun s hs => ?_⟩
  by_cases clipped : ∃ i, 1 < c i ∧ s i ≠ 0
  · obtain ⟨i, large, present⟩ := clipped
    have ge := (entries s hs i).resolve_left present
    rw [price_apply]
    calc
      1 ≤ min (c i) 1 * s i := by simpa [min_eq_right large.le] using ge
      _ ≤ _ := Finset.single_le_sum (f := fun j => min (c j) 1 * s j)
        (fun j _ => mul_nonneg (le_min (hc j) zero_le_one)
          ((entries s hs j).elim (fun h => h.ge) (fun h => zero_le_one.trans h)))
        (Finset.mem_univ _)
  · convert tests s hs using 1
    rw [price_apply, price_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : c i ≤ 1
    · simp [min_eq_left hi]
    · have hz : s i = 0 := by_contra fun h => clipped ⟨i, lt_of_not_ge hi, h⟩
      simp [hz]

/-- §4.2. On the positive orthant the unit-cube state tests cut out the upper hull. -/
theorem upperHull_iff_tests {states : Set (I → ℝ)} (finite : states.Finite)
    (inhabited : states.Nonempty) (entries : ∀ s ∈ states, ∀ i, s i = 0 ∨ 1 ≤ s i)
    {q : I → ℝ} (hq : 0 ≤ q) :
    q ∈ upperHull states ↔ ∀ c, IsTest states c → 1 ≤ price c q := by
  refine ⟨fun h _ test => test_upperHull test h, fun all => ?_⟩
  by_contra outside
  obtain ⟨c, hc, separates, tests⟩ := separating_prices finite inhabited hq outside
  apply separates.not_ge
  refine (all _ (clamp_isTest entries hc tests)).trans ?_
  rw [price_apply, price_apply]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (min_le_left ..) (hq i)

/-- §4.2. The nonnegative and negative parts of the signal use the sign convention
of the manuscript, so their difference is the original signal. -/
def positivePart (z : I → ℝ) (i : I) : ℝ := max (z i) 0

def negativePart (z : I → ℝ) (i : I) : ℝ := max (-z i) 0

/-- §4.2. The mass used in the normalized positive part. -/
def mass (A : ℝ) (z : I → ℝ) : ℝ := A + ∑ i, negativePart z i

/-- §4.2. All signal rows at a probe hold exactly when the normalized positive
part belongs to the states' upper hull. The coefficients on negative coordinates
are raised to one in the separating test. -/
theorem signal_iff {states : Set (I → ℝ)} (finite : states.Finite)
    (inhabited : states.Nonempty) (entries : ∀ s ∈ states, ∀ i, s i = 0 ∨ 1 ≤ s i)
    (A : ℝ) (hA : 0 < A) (z : I → ℝ) :
    (∀ c, IsTest states c → A ≤ price c z) ↔
      (fun i => positivePart z i / mass A z) ∈ upperHull states := by
  let C := mass A z
  have hm : 0 < C := add_pos_of_pos_of_nonneg hA
    (Finset.sum_nonneg fun _ _ => le_max_right ..)
  have scaled (c : I → ℝ) :
      price c (fun i => positivePart z i / C) = price c (positivePart z) / C := by
    simp only [price_apply, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  change _ ↔ (fun i => positivePart z i / C) ∈ upperHull states
  rw [upperHull_iff_tests finite inhabited entries (q := fun i => positivePart z i / C)
    (fun i => div_nonneg (le_max_right ..) hm.le)]
  constructor
  · intro signal c test
    rw [scaled, le_div_iff₀ hm, one_mul]
    let raised i := if z i < 0 then 1 else c i
    have larger (i : I) : c i ≤ raised i := by
      dsimp [raised]; split <;> first | exact (test.1 i).2 | exact le_rfl
    have isTest : IsTest states raised := by
      refine ⟨fun i => ⟨(test.1 i).1.trans (larger i), ?_⟩, fun s hs => ?_⟩
      · dsimp [raised]; split <;> first | exact le_rfl | exact (test.1 i).2
      · refine (test.2 s hs).trans ?_
        rw [price_apply, price_apply]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (larger i)
          ((entries s hs i).elim (fun h => h.ge) (fun h => zero_le_one.trans h))
    have splitSignal : price raised z + ∑ i, negativePart z i = price c (positivePart z) := by
      rw [price_apply, price_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : z i < 0
      · simp [raised, positivePart, negativePart, hi, max_eq_right hi.le, max_eq_left (neg_nonneg.mpr hi.le)]
      · have h := le_of_not_gt hi
        simp [raised, positivePart, negativePart, hi, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    change A + _ ≤ _
    rw [← splitSignal]
    linarith only [signal _ isTest]
  · intro signal c test
    have bound := signal c test
    rw [scaled, le_div_iff₀ hm, one_mul] at bound
    have upper : price c (positivePart z) ≤ price c z + ∑ i, negativePart z i := by
      rw [price_apply, price_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : z i < 0
      · simp only [positivePart, negativePart, max_eq_right hi.le,
          max_eq_left (neg_nonneg.mpr hi.le), mul_zero]
        linarith [mul_le_mul_of_nonpos_right (test.1 i).2 hi.le]
      · have h := le_of_not_gt hi
        simp [positivePart, negativePart, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    exact le_of_add_le_add_right (bound.trans upper)

/-- §4.2. The admissible coefficients form the intersection of the unit cube
with the closed halfspaces given by the states. -/
def testBody (states : Set (I → ℝ)) : Set (I → ℝ) := {c | IsTest states c}

/-- §4.2. The same pairing reads a state at a price, or a price at a state. -/
theorem price_comm (c z : I → ℝ) : price c z = price z c := by
  simp only [price_apply, mul_comm]

private theorem testBody_eq (states : Set (I → ℝ)) :
    testBody states = Icc 0 1 ∩ ⋂ s : states, (price s.val) ⁻¹' Ici 1 := by
  ext c
  simp only [testBody, IsTest, mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_iInter,
    mem_preimage, mem_Ici, Subtype.forall]
  constructor
  · rintro ⟨bounds, valid⟩
    exact ⟨⟨fun i => (bounds i).1, fun i => (bounds i).2⟩, fun s hs => (price_comm c s) ▸ valid s hs⟩
  · rintro ⟨⟨lower, upper⟩, valid⟩
    exact ⟨fun i => ⟨lower i, upper i⟩, fun s hs => (price_comm s c) ▸ valid s hs⟩

/-- §4.2. It suffices to impose the actual signal rows at the vertices of Dₓ.
The asserted inequality persists over closed convex combinations of the vertices. -/
theorem signal_vertices_iff {states : Set (I → ℝ)} (finite : states.Finite)
    (inhabited : states.Nonempty) (entries : ∀ s ∈ states, ∀ i, s i = 0 ∨ 1 ≤ s i)
    (A : ℝ) (hA : 0 < A) (z : I → ℝ) :
    (∀ c ∈ (testBody states).extremePoints ℝ, A ≤ price c z) ↔
      (fun i => positivePart z i / mass A z) ∈ upperHull states := by
  have closed : IsClosed (testBody states) := by
    rw [testBody_eq]
    exact isClosed_Icc.inter (isClosed_iInter fun s => isClosed_Ici.preimage
      (price s.val).continuous_of_finiteDimensional)
  have compact : IsCompact (testBody states) := isCompact_Icc.of_isClosed_subset closed (by
    rw [testBody_eq]; exact inter_subset_left)
  have convex : Convex ℝ (testBody states) := by
    rw [testBody_eq]
    exact (convex_Icc _ _).inter (convex_iInter fun s => (convex_Ici _).linear_preimage (price s.val))
  rw [← signal_iff finite inhabited entries A hA z]
  constructor
  · intro vertices c test
    let halfspace := (price z) ⁻¹' Ici A
    have vertexSubset : (testBody states).extremePoints ℝ ⊆ halfspace := by
      intro v hv
      change A ≤ price z v
      rw [price_comm z v]
      exact vertices v hv
    have halfClosed : IsClosed halfspace := isClosed_Ici.preimage (price z).continuous_of_finiteDimensional
    have contains := closure_minimal
      (convexHull_min vertexSubset ((convex_Ici _).linear_preimage (price z))) halfClosed
    rw [closure_convexHull_extremePoints compact convex] at contains
    rw [price_comm c z]
    exact contains test
  · intro all c hc
    exact all c hc.1

end HirschJournal.Signal


