import HirschJournal.Cap
import HirschJournal.ProbeFaces

/-!
# Appendix B. Preserving faces and knot times under a small perturbation

For fixed normals, return each perturbed vertex to its basis point at the
old bounds. A face containing perturbed vertices has one old face containing
all their images. Its space of directions is contained in the perturbed
face's space of directions. The same map preserves every knot comparison.
-/

noncomputable section

open Filter Set HirschNative HirschJournal.FixedNormals
open scoped Topology

namespace HirschJournal.RelaxedFaces

variable {X R : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [Fintype R]

/-- The halfspace system at the indicated right-hand side. -/
abbrev system (normal : R → X →ₗ[ℝ] ℝ) (b : R → ℝ) : Halfspaces X R :=
  ⟨normal, b⟩

/-- Appendix B. Every geometric vertex is the solution to some tight row basis. -/
theorem vertex_has_basis (normal : R → X →ₗ[ℝ] ℝ) (b : R → ℝ)
    (v : (system normal b).body.extremePoints ℝ) :
    ∃ B : RowBasis normal, B.point b = v.val := by
  let P := system normal b
  have zero (d : X) (h : ∀ i, normal i v.val = b i → normal i d = 0) : d = 0 := by
    have hf : IsExtreme ℝ P.body {v.val} := isExtreme_singleton.mpr v.property
    simpa using P.direction_mem_span hf (mem_singleton _) h
  have separates (d : X) (hd : d ≠ 0) : ∃ i, normal i d ≠ 0 := by
    by_contra! vanish
    exact hd (zero d fun i _ => vanish i)
  obtain ⟨B, _, retain⟩ := feasible_basis_in_face normal b {i | normal i v.val = b i}
    v.property.1 (fun _ hi => hi) separates
  refine ⟨B, sub_eq_zero.mp (zero (B.point b - v.val) ?_)⟩
  intro i hi
  rw [map_sub, hi]
  exact retain i hi

/-- Appendix B. A feasible basis point is a geometric vertex. -/
theorem basis_point_vertex (normal : R → X →ₗ[ℝ] ℝ) (b : R → ℝ)
    (B : RowBasis normal) (feasible : ∀ i, 0 ≤ B.slack i b) :
    B.point b ∈ (system normal b).body.extremePoints ℝ := by
  let P := system normal b
  have hp : B.point b ∈ P.body := fun i => sub_nonneg.mp (feasible i)
  have exposed := P.equalities_exposed (rows := (B.val : Set R)) hp
    (fun i hi => B.point_eq b ⟨i, hi⟩)
  have single : {q ∈ P.body | ∀ i ∈ (B.val : Set R), normal i q = b i} = {B.point b} := by
    ext q
    constructor
    · intro hq
      apply B.property.injective
      funext i
      exact (hq.2 i.val i.property).trans (B.point_eq b i).symm
    · rintro rfl
      exact ⟨hp, fun i hi => B.point_eq b ⟨i, hi⟩⟩
  exact isExtreme_singleton.mp (single ▸ exposed.isExtreme)

omit [FiniteDimensional ℝ X] in
/-- Appendix B. Weak comparisons with a finite set of knots transfer
from each nearby basis point to its old value, including equality at a knot. -/
theorem stable_knot_comparisons (normal : R → X →ₗ[ℝ] ℝ) (b : R → ℝ)
    (time : X →ₗ[ℝ] ℝ) (knots : Finset ℝ) :
    ∀ᶠ b' in 𝓝 b, ∀ B : RowBasis normal, ∀ c ∈ knots,
      (time (B.point b') ≤ c → time (B.point b) ≤ c) ∧
      (c ≤ time (B.point b') → c ≤ time (B.point b)) := by
  apply eventually_all.mpr
  intro B
  have cont : Continuous (time.comp B.point) := (time.comp B.point).continuous_of_finiteDimensional
  have atKnot (c : ℝ) : ∀ᶠ b' in 𝓝 b,
      (time (B.point b') ≤ c → time (B.point b) ≤ c) ∧
      (c ≤ time (B.point b') → c ≤ time (B.point b)) := by
    rcases lt_trichotomy (time (B.point b)) c with below | equal | above
    · filter_upwards [cont.continuousAt.eventually_lt continuousAt_const below] with b' near
      exact ⟨fun _ => below.le, fun h => (near.not_ge h).elim⟩
    · exact Eventually.of_forall fun _ => ⟨fun _ => equal.le, fun _ => equal.ge⟩
    · filter_upwards [continuousAt_const.eventually_lt cont.continuousAt above] with b' near
      exact ⟨fun h => (near.not_ge h).elim, fun _ => above.le⟩
  exact (knots.finite_toSet.eventually_all).mpr fun c _ => atKnot c

/-- Appendix B, common old face. For all sufficiently small changes of the
bounds, one vertex map preserves tight rows and the sides of every knot.
All vertices on a perturbed face map into a single old face of at most the
same dimension. In particular moves along low-dimensional faces are preserved. -/
theorem common_old_face (normal : R → X →ₗ[ℝ] ℝ) (b : R → ℝ)
    (time : X →ₗ[ℝ] ℝ) (knots : Finset ℝ) :
    ∀ᶠ b' in 𝓝 b,
      ∃ φ : (system normal b').body.extremePoints ℝ → (system normal b).body.extremePoints ℝ,
        (∀ v i, normal i v.val = b' i → normal i (φ v).val = b i) ∧
        (∀ v c, c ∈ knots →
          (time v.val ≤ c → time (φ v).val ≤ c) ∧ (c ≤ time v.val → c ≤ time (φ v).val)) ∧
        ∀ F, Convex ℝ F → IsExtreme ℝ (system normal b').body F →
          (∃ v : (system normal b').body.extremePoints ℝ, v.val ∈ F) →
          ∃ F₀, Convex ℝ F₀ ∧ IsExtreme ℝ (system normal b).body F₀ ∧
            Module.finrank ℝ (vectorSpan ℝ F₀) ≤ Module.finrank ℝ (vectorSpan ℝ F) ∧
            ∀ v, v.val ∈ F → (φ v).val ∈ F₀ := by
  classical
  filter_upwards [stable_near_all_bases normal b, stable_knot_comparisons normal b time knots]
    with b' stable sides
  let P := system normal b
  let Q := system normal b'
  let basis (v : Q.body.extremePoints ℝ) := (vertex_has_basis normal b' v).choose
  have solves (v : Q.body.extremePoints ℝ) : (basis v).point b' = v.val :=
    (vertex_has_basis normal b' v).choose_spec
  have feasible (v : Q.body.extremePoints ℝ) (i : R) : 0 ≤ (basis v).slack i b' := by
    rw [RowBasis.slack_apply, solves]
    exact sub_nonneg.mpr (v.property.1 i)
  let φ (v : Q.body.extremePoints ℝ) : P.body.extremePoints ℝ :=
    ⟨(basis v).point b, basis_point_vertex normal b (basis v) (stable (basis v) (feasible v)).1⟩
  have tight (v : Q.body.extremePoints ℝ) (i : R) (h : normal i v.val = b' i) :
      normal i (φ v).val = b i := by
    apply sub_eq_zero.mp ((stable (basis v) (feasible v)).2 i ?_)
    rw [RowBasis.slack_apply, solves, h, sub_self]
  refine ⟨φ, tight, ?_, ?_⟩
  · intro v c hc
    simpa only [← solves v] using sides (basis v) c hc
  · intro F convex extreme hasVertex
    obtain ⟨first, inFace⟩ := hasVertex
    obtain ⟨p, hp, common⟩ :=
      Q.point_with_common_tight_rows ⟨first.val, inFace⟩ convex extreme.subset
    let rows := {i | normal i p = b' i}
    let F₀ := {z ∈ P.body | ∀ i ∈ rows, normal i z = b i}
    have lands (v : Q.body.extremePoints ℝ) (hv : v.val ∈ F) : (φ v).val ∈ F₀ :=
      ⟨(φ v).property.1, fun i hi => tight v i (common ⟨i, hi⟩ _ hv)⟩
    have exposed : IsExposed ℝ P.body F₀ :=
      P.equalities_exposed (φ first).property.1 (lands first inFace).2
    have directions : vectorSpan ℝ F₀ ≤ vectorSpan ℝ F := by
      intro d hd
      apply Q.direction_mem_span extreme hp
      intro i hi
      exact Halfspaces.linear_constant_on_span (normal i) (s := F₀) (fun _ hz => hz.2 i hi) hd
    exact ⟨F₀, exposed.convex P.convex_body, exposed.isExtreme,
      Submodule.finrank_mono directions, lands⟩

/-- Give each varying row its own group; the other bounds are held fixed. -/
def rowGroup (vary : Finset R) (i : R) : Option R := by
  classical
  exact if i ∈ vary then some i else none

omit [Fintype R] in
private theorem bound_at_row (b δ : R → ℝ) (vary : Finset R) (i : R) :
    groupedBounds b (rowGroup vary) δ i = ((rowGroup vary i).elim 0 δ) + b i := by
  change ((rowGroup vary i).elim (0 : (R → ℝ) →ₗ[ℝ] ℝ) LinearMap.proj) δ + b i = _
  cases rowGroup vary i <;> rfl

omit [FiniteDimensional ℝ X] [Fintype R] in
/-- Appendix B, simplicity. A generic perturbation makes the tight rows equal
to the chosen basis if at most one fixed row is tight and its normal is nonzero.
For the two fixed time bounds these conditions hold at every point. -/
theorem tight_iff_mem_basis (normal : R → X →ₗ[ℝ] ℝ) (b : R → ℝ)
    (vary : Finset R) {δ : R → ℝ}
    (generic : δ ∈ genericParameters (groupedSlack normal b (rowGroup vary)))
    (B : RowBasis normal)
    (fixed : ∀ i ∉ vary, normal i (B.point (groupedBounds b (rowGroup vary) δ)) = b i →
      normal i ≠ 0 ∧ ∀ j ∉ vary, normal j (B.point (groupedBounds b (rowGroup vary) δ)) = b j → j = i) :
    ∀ i, B.slack i (groupedBounds b (rowGroup vary) δ) = 0 ↔ i ∈ B.val := by
  classical
  let b' := groupedBounds b (rowGroup vary) δ
  obtain ⟨lift, velocity⟩ := grouped_velocity_lift generic B
  have tight (i : B.val) : B.slack i.val b' = 0 := sub_eq_zero.mpr (B.point_eq b' i)
  intro i
  refine ⟨fun hit => ?_, fun hi => tight ⟨i, hi⟩⟩
  by_contra absent
  by_cases shifted : i ∈ vary
  · let unit (j : R) : ℝ := if j = i then 1 else 0
    have vanishes : lift unit = 0 := by
      apply B.property.injective
      funext j
      change normal j.val (lift unit) = normal j.val 0
      have different : j.val ≠ i := fun eq => absent (eq ▸ j.property)
      rw [velocity _ (tight j), map_zero]
      by_cases hj : j.val ∈ vary <;> simp [rowGroup, hj, unit, different]
    have contradiction := velocity i hit unit
    simp [vanishes, rowGroup, shifted, unit] at contradiction
  · have oldFixed (j : R) (hj : j ∉ vary) : b' j = b j := by
      simp [b', bound_at_row, rowGroup, hj]
    have fixedRow := fixed i shifted ((sub_eq_zero.mp hit).trans (oldFixed _ shifted))
    have shiftedBasis (j : B.val) : j.val ∈ vary := by
      by_contra h
      have equal := fixedRow.2 j.val h ((B.point_eq b' j).trans (oldFixed _ h))
      exact absent (equal ▸ j.property)
    apply fixedRow.1
    ext y
    let rates (j : R) := normal j y
    have tracks : lift rates = y := by
      apply B.property.injective
      funext j
      change normal j.val (lift rates) = normal j.val y
      rw [velocity _ (tight j)]
      simp [rowGroup, shiftedBasis, rates]
    have value := velocity i hit rates
    simpa [tracks, rowGroup, shifted] using value

/-- Appendix B. In any prescribed neighborhood of the old bounds take
strictly outward rational shifts on the varying rows, holding other rows
fixed. Each geometric vertex then has exactly the rows of one basis tight,
provided the fixed tight rows at each point consist of at most one nonzero
normal. Taking the neighborhood in the common old-face theorem gives the
same perturbation both properties. -/
theorem exists_rational_relaxation (normal : R → X →ₗ[ℝ] ℝ) (b : R → ℝ) (vary : Finset R)
    (fixed : ∀ (x : X) i, i ∉ vary → normal i x = b i →
      normal i ≠ 0 ∧ ∀ j ∉ vary, normal j x = b j → j = i)
    (condition : (R → ℝ) → Prop) (near : ∀ᶠ b' in 𝓝 b, condition b') :
    ∃ δ : R → ℚ, (∀ i, δ i < 0) ∧
      let b' := groupedBounds b (rowGroup vary) (fun i => (δ i : ℝ))
      condition b' ∧ (∀ i ∈ vary, b' i = (δ i : ℝ) + b i) ∧ (∀ i ∉ vary, b' i = b i) ∧
        ∀ v : (system normal b').body.extremePoints ℝ, ∃ B : RowBasis normal,
          B.point b' = v.val ∧ ∀ i, normal i v.val = b' i ↔ i ∈ B.val := by
  classical
  let change := groupedBounds b (rowGroup vary)
  have zero : change 0 = b := by
    funext i
    rw [show change 0 i = _ from bound_at_row _ _ _ _]
    cases rowGroup vary i <;> simp
  have continuous : Continuous change :=
    AffineMap.continuous_linear_iff.mp change.linear.continuous_of_finiteDimensional
  obtain ⟨U, subset, opened, mem⟩ := mem_nhds_iff.mp near
  let allowed := change ⁻¹' U ∩ {d : R → ℝ | ∀ i, d i < 0}
  have openNegative : IsOpen {d : R → ℝ | ∀ i, d i < 0} := by
    simp_rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have openAllowed : IsOpen allowed := (opened.preimage continuous).inter openNegative
  let down (t : ℝ) : R → ℝ := fun _ => -t
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), change (down t) ∈ U := by
    apply (continuous.comp (continuous_pi fun _ => continuous_neg)).continuousAt.eventually_mem
    apply opened.mem_nhds
    change change (fun _ => -(0 : ℝ)) ∈ U
    rw [show (fun _ : R => -(0 : ℝ)) = 0 by ext; simp, zero]
    exact mem
  have positive : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0 := eventually_mem_nhdsWithin
  obtain ⟨t, ht, good⟩ := (positive.and (small.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨δ, eligible, generic⟩ :=
    exists_rational_generic (groupedSlack normal b (rowGroup vary)) allowed openAllowed
      ⟨down t, good, fun _ => neg_neg_of_pos ht⟩
  have negative (i : R) : δ i < 0 := by
    have val : (δ i : ℝ) < 0 := eligible.2 i
    exact_mod_cast val
  refine ⟨δ, negative, subset eligible.1, ?_, ?_, ?_⟩
  · intro i hi
    simp [bound_at_row, rowGroup, hi]
  · intro i hi
    simp [bound_at_row, rowGroup, hi]
  · intro v
    obtain ⟨B, solves⟩ := vertex_has_basis normal _ v
    refine ⟨B, solves, fun i => ?_⟩
    have iff := tight_iff_mem_basis normal b vary generic B (fixed _) i
    simpa only [RowBasis.slack_apply, solves, sub_eq_zero] using iff

omit [FiniteDimensional ℝ X] in
/-- Appendix B. Release whichever active rows are outside a prescribed set. The other
inequalities have positive slack and remain strict on a sufficiently short step. -/
private theorem retain_basis_rows (normal : R → X →ₗ[ℝ] ℝ) (b : R → ℝ) (B : RowBasis normal)
    (feasible : B.point b ∈ (system normal b).body)
    (active : ∀ i, normal i (B.point b) = b i ↔ i ∈ B.val) (keep : Set R) :
    ∃ q ∈ (system normal b).body, ∀ i, normal i q = b i ↔ i ∈ B.val ∧ i ∈ keep := by
  classical
  let rates (i : B.val) : ℝ := if i.val ∈ keep then 0 else 1
  obtain ⟨d, hd⟩ := B.property.surjective rates
  have step (t : ℝ) (i : R) :
      normal i (B.point b + t • d) = normal i (B.point b) + t * normal i d := by simp
  have inactive : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, i ∉ B.val →
      b i < normal i (B.point b + t • d) := by
    apply eventually_all.mpr
    intro i
    by_cases hb : i ∈ B.val
    · exact Eventually.of_forall fun _ h => (h hb).elim
    · have strict := lt_of_le_of_ne (feasible i) (fun eq => hb ((active i).mp eq.symm))
      have cont : Continuous (fun t : ℝ => normal i (B.point b) + t * normal i d) := by fun_prop
      filter_upwards [(cont.tendsto 0).eventually (eventually_gt_nhds
        (show b i < normal i (B.point b) + 0 * normal i d by simpa using strict))]
        with t near
      exact fun _ => (step t i).symm ▸ near
  have positive : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0 := eventually_mem_nhdsWithin
  obtain ⟨t, ht, near⟩ := (positive.and (inactive.filter_mono nhdsWithin_le_nhds)).exists
  change 0 < t at ht
  have moved (i : R) (hi : i ∈ B.val) :
      normal i (B.point b + t • d) = b i + t * rates ⟨i, hi⟩ := by
    rw [step, (active i).mpr hi, show normal i d = rates ⟨i, hi⟩ from congrFun hd ⟨i, hi⟩]
  refine ⟨B.point b + t • d, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ B.val
    · rw [moved i hi]
      exact le_add_of_nonneg_right (mul_nonneg ht.le (by simp [rates]; split <;> norm_num))
    · exact (near i hi).le
  · intro i
    by_cases hi : i ∈ B.val
    · rw [moved i hi]
      by_cases held : i ∈ keep <;> simp [rates, hi, held, ht.ne']
    · exact ⟨fun eq => ((near i hi).ne' eq).elim, fun h => (hi h.1).elim⟩

/-- Appendix B, incident facets. When the active rows at a feasible point
are exactly a row basis, their hyperplanes cut out its distinct incident
geometric facets. In particular the number of these facets is the dimension. -/
theorem incident_facet_count (normal : R → X →ₗ[ℝ] ℝ) (b : R → ℝ) (B : RowBasis normal)
    (feasible : B.point b ∈ (system normal b).body)
    (active : ∀ i, normal i (B.point b) = b i ↔ i ∈ B.val) :
    {F ∈ Halfspaces.geometricFacets (system normal b).body | B.point b ∈ F}.ncard =
      Module.finrank ℝ X := by
  classical
  let P := system normal b
  let facets := {F ∈ Halfspaces.geometricFacets P.body | B.point b ∈ F}
  let wall (i : R) := {z ∈ P.body | normal i z = b i}
  obtain ⟨inside, feasibleInside, strict⟩ := retain_basis_rows normal b B feasible active ∅
  have full : vectorSpan ℝ P.body = ⊤ := by
    apply top_unique
    intro d _
    apply P.direction_mem_span (IsExtreme.refl ℝ P.body) feasibleInside
    intro i hit
    exact False.elim ((strict i).mp hit).2
  have wallAt (i : B.val) : ∃ q ∈ wall i.val, ∀ j, normal j q = b j → j = i.val := by
    obtain ⟨q, feasibleQ, tight⟩ := retain_basis_rows normal b B feasible active {i.val}
    exact ⟨q, ⟨feasibleQ, (tight i.val).mpr ⟨i.property, rfl⟩⟩, fun j hj => ((tight j).mp hj).2⟩
  have isFacet (i : B.val) : wall i.val ∈ facets := by
    have atVertex : B.point b ∈ wall i.val := ⟨feasible, B.point_eq b i⟩
    obtain ⟨q, hq, only⟩ := wallAt i
    have exposed : IsExposed ℝ P.body (wall i.val) := by
      simpa [wall] using P.equalities_exposed (rows := {i.val}) feasible
        (by simpa using B.point_eq b i)
    have span : vectorSpan ℝ (wall i.val) = (normal i.val).ker := by
      refine le_antisymm (Halfspaces.linear_constant_on_span _ fun _ hz => hz.2) ?_
      intro d hd
      apply P.direction_mem_span exposed.isExtreme hq
      intro j hj
      exact (only j hj).symm ▸ hd
    have nonzero : normal i.val ≠ 0 := by
      obtain ⟨v, hv⟩ := B.property.surjective (fun _ => 1)
      have one : normal i.val v = 1 := congrFun hv i
      intro zero
      simp [zero] at one
    refine ⟨⟨⟨_, atVertex⟩, exposed.convex P.convex_body, exposed.isExtreme, ?_⟩, atVertex⟩
    rw [span, full, finrank_top]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero nonzero
  let index (i : B.val) : facets := ⟨wall i.val, isFacet i⟩
  have injective : Function.Injective index := by
    intro i j equal
    have same : wall i.val = wall j.val := congrArg Subtype.val equal
    obtain ⟨q, belongs, only⟩ := wallAt i
    exact Subtype.ext (only j.val (same ▸ belongs).2).symm
  have surjective : Function.Surjective index := by
    intro f
    obtain ⟨i, face⟩ := P.facet_is_row_hyperplane f.property.1
    have wallEq : f.val = wall i := face
    have inWall : B.point b ∈ wall i := by rw [← wallEq]; exact f.property.2
    exact ⟨⟨i, (active i).mp inWall.2⟩, Subtype.ext face.symm⟩
  have rows := (LinearEquiv.ofBijective _ B.property).finrank_eq
  change facets.ncard = _
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective index ⟨injective, surjective⟩)]
  simpa using rows.symm

end HirschJournal.RelaxedFaces
