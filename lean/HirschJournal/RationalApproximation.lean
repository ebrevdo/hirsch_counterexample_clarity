import HirschJournal.RelaxedFaces

/-!
# Appendix B. Moving the normals of a simple realization

A compactness argument transfers tight rows and weak knot comparisons to
the real realization. At a simple vertex these incidences determine the
old vertex and bound the dimension of the old face.
-/

noncomputable section

open Filter Set HirschNative HirschJournal.FixedNormals HirschJournal.RelaxedFaces
open scoped Topology

namespace HirschJournal.RationalApproximation

variable {X R : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [Fintype R] {P : Type} [TopologicalSpace P]

/-- Appendix B. The old point retains every tight row and each weak relation
between the new point's time and one of the specified knots. -/
def Retains (old new : Halfspaces X R) (time : X →ₗ[ℝ] ℝ) (knots : Finset ℝ) (x y : X) : Prop :=
  (∀ i, new.normal i x = new.bound i → old.normal i y = old.bound i) ∧
  ∀ c ∈ knots, (time x ≤ c → time y ≤ c) ∧ (c ≤ time x → c ≤ time y)

variable (family : P → Halfspaces X R) (p : P)
  (continuousSlack : ∀ i, Continuous (fun z : P × X => (family z.1).normal i z.2 - (family z.1).bound i))

include continuousSlack

/-- Appendix B. On a compact set every local pattern of tight rows and knot
sides that occurs after a sufficiently small perturbation already occurs,
possibly with additional equalities, at an old feasible point. -/
theorem compact_transfer (K : Set X) (compact : IsCompact K) (time : X →ₗ[ℝ] ℝ) (knots : Finset ℝ) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ K, x ∈ (family q).body →
      ∃ y ∈ K, y ∈ (family p).body ∧ Retains (family p) (family q) time knots x y := by
  apply compact.eventually_forall_of_forall_eventually
  intro y hy
  by_cases feasible : y ∈ (family p).body
  · have tight : ∀ᶠ z : P × X in 𝓝 (p, y), ∀ i,
        (family z.1).normal i z.2 = (family z.1).bound i →
        (family p).normal i y = (family p).bound i := by
      apply eventually_all.mpr
      intro i
      by_cases eq : (family p).normal i y = (family p).bound i
      · exact Eventually.of_forall fun _ _ => eq
      · filter_upwards [(continuousSlack i).continuousAt.eventually_ne (sub_ne_zero.mpr eq)] with z hz
        exact fun h => (hz (sub_eq_zero.mpr h)).elim
    have clock : Continuous (fun z : P × X => time z.2) := time.continuous_of_finiteDimensional.comp continuous_snd
    have sides : ∀ᶠ z : P × X in 𝓝 (p, y), ∀ c ∈ knots,
        (time z.2 ≤ c → time y ≤ c) ∧ (c ≤ time z.2 → c ≤ time y) := by
      apply knots.finite_toSet.eventually_all.mpr
      intro c _
      rcases lt_trichotomy (time y) c with below | equal | above
      · filter_upwards [clock.continuousAt.eventually_lt continuousAt_const below] with z near
        exact ⟨fun _ => below.le, fun h => (near.not_ge h).elim⟩
      · exact Eventually.of_forall fun _ => ⟨fun _ => equal.le, fun _ => equal.ge⟩
      · filter_upwards [continuousAt_const.eventually_lt clock.continuousAt above] with z near
        exact ⟨fun h => (near.not_ge h).elim, fun _ => above.le⟩
    filter_upwards [tight, sides] with z equalities comparisons
    exact fun _ => ⟨y, hy, feasible, equalities, comparisons⟩
  · change ¬ ∀ i, (family p).bound i ≤ (family p).normal i y at feasible
    obtain ⟨i, fails⟩ := not_forall.mp feasible
    filter_upwards [(continuousSlack i).continuousAt.eventually_lt continuousAt_const
      (sub_neg.mpr (lt_of_not_ge fails))] with z hz
    exact fun hx => (hz.not_ge (sub_nonneg.mpr (hx i))).elim

/-- Appendix B. A sphere enclosing a compact polytope remains free of
feasible points for all nearby matrices. A strictly feasible point persists
inside; convexity then bounds the whole nearby feasible set by the same ball. -/
theorem bounded_transfer (compact : IsCompact (family p).body) {center : X}
    (strict : ∀ i, (family p).bound i < (family p).normal i center)
    (time : X →ₗ[ℝ] ℝ) (knots : Finset ℝ) :
    ∀ᶠ q in 𝓝 p, IsCompact (family q).body ∧
      (∀ i, (family q).bound i < (family q).normal i center) ∧
      ∀ x ∈ (family q).body, ∃ y ∈ (family p).body,
        Retains (family p) (family q) time knots x y := by
  obtain ⟨r, pos, enclosed⟩ := compact.isBounded.subset_ball_lt 0 center
  have sphere := compact_transfer family p continuousSlack _ (isCompact_sphere center r) time knots
  have ball := compact_transfer family p continuousSlack _ (isCompact_closedBall center r) time knots
  have persists : ∀ᶠ q in 𝓝 p, ∀ i, (family q).bound i < (family q).normal i center := by
    apply eventually_all.mpr
    intro i
    have cont := (continuousSlack i).comp (continuous_id.prodMk (continuous_const (y := center)))
    filter_upwards [continuousAt_const.eventually_lt cont.continuousAt (sub_pos.mpr (strict i))]
      with q good
    exact sub_pos.mp good
  filter_upwards [sphere, ball, persists] with q noBoundary onBall centerInside
  have contained : (family q).body ⊆ Metric.closedBall center r := by
    intro x hx
    by_contra outside
    have far : r < ‖x - center‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using outside
    let t := r / ‖x - center‖
    have normPos := pos.trans far
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg pos.le normPos.le, (div_le_one normPos).mpr far.le⟩
    let z := AffineMap.lineMap center x t
    have feasible : z ∈ (family q).body :=
      (family q).convex_body.lineMap_mem (fun i => (centerInside i).le) hx ht
    have edge : z ∈ Metric.sphere center r := by
      change dist z center = r
      rw [dist_eq_norm, show z = t • (x - center) + center from AffineMap.lineMap_apply_module' ..,
        add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact div_mul_cancel₀ _ normPos.ne'
    obtain ⟨y, hy, old, _⟩ := noBoundary z edge feasible
    exact (enclosed old).ne (Metric.mem_sphere.mp hy)
  refine ⟨(isCompact_closedBall center r).of_isClosed_subset (family q).closed_body contained, centerInside, ?_⟩
  intro x hx
  obtain ⟨y, _, old, retains⟩ := onBall x (contained hx) hx
  exact ⟨y, old, retains⟩

omit continuousSlack

/-- Appendix B. Simplicity in terms of the tight rows of a finite description. -/
def SimpleRows (A : Halfspaces X R) : Prop :=
  ∀ v : A.body.extremePoints ℝ, ∃ B : RowBasis A.normal,
    B.point A.bound = v.val ∧ ∀ i, A.normal i v.val = A.bound i ↔ i ∈ B.val

omit [FiniteDimensional ℝ X] [Fintype R] in
private theorem card_basis (A : Halfspaces X R) (B : RowBasis A.normal) :
    B.val.card = Module.finrank ℝ X := by
  simpa using (LinearEquiv.ofBijective _ B.property).finrank_eq.symm

private theorem extend_active (A : Halfspaces X R) (vertex : A.body.extremePoints ℝ)
    (simple : SimpleRows A) {y : X} (feasible : y ∈ A.body) :
    ∃ B : RowBasis A.normal, activeRows A.normal A.bound y ⊆ B.val := by
  obtain ⟨V, _, _⟩ := simple vertex
  have separates (d : X) (hd : d ≠ 0) : ∃ i, A.normal i d ≠ 0 := by
    by_contra! vanish
    apply hd
    apply V.property.injective
    funext i
    change A.normal i.val d = A.normal i.val 0
    rw [vanish, map_zero]
  obtain ⟨B, ok, tight⟩ := feasible_basis_in_face A.normal A.bound
    {i | A.normal i y = A.bound i} feasible (fun _ hi => hi) separates
  let atBasis : A.body.extremePoints ℝ := ⟨B.point A.bound, basis_point_vertex _ _ B ok⟩
  obtain ⟨full, _, exactRows⟩ := simple atBasis
  exact ⟨full, fun i hi => (exactRows i).mp (sub_eq_zero.mp (tight i (mem_activeRows.mp hi)))⟩

private theorem kernel_dimension (old new : Halfspaces X R) (T : Finset R)
    (B : RowBasis old.normal) (sub : T ⊆ B.val) :
    Module.finrank ℝ ((evaluation old.normal T).ker) ≤ Module.finrank ℝ ((evaluation new.normal T).ker) := by
  classical
  have onto : Function.Surjective (evaluation old.normal T) := by
    intro f
    let values (i : B.val) := if hi : i.val ∈ T then f ⟨i.val, hi⟩ else 0
    obtain ⟨d, hd⟩ := B.property.surjective values
    refine ⟨d, funext fun i => ?_⟩
    have assigned := congrFun hd ⟨i.val, sub i.property⟩
    simpa only [evaluation, LinearMap.pi_apply, values, dite_eq_left i.property] using assigned
  have a := (evaluation old.normal T).finrank_range_add_finrank_ker
  have b := (evaluation new.normal T).finrank_range_add_finrank_ker
  have c := (evaluation new.normal T).range.finrank_le
  rw [LinearMap.range_eq_top.mpr onto, finrank_top] at a
  omega

/-- Appendix B. What must be preserved to pull low-dimensional-face moves
and whole-cell endpoint bounds back to the real polytope. -/
def PreservesFaces (old new : Halfspaces X R) (time : X →ₗ[ℝ] ℝ) (knots : Finset ℝ) : Prop :=
  ∃ φ : new.body.extremePoints ℝ → old.body.extremePoints ℝ,
    (∀ v, Retains old new time knots v.val (φ v).val) ∧
      ∀ F, Convex ℝ F → IsExtreme ℝ new.body F →
        (∃ v : new.body.extremePoints ℝ, v.val ∈ F) →
        ∃ F₀, Convex ℝ F₀ ∧ IsExtreme ℝ old.body F₀ ∧
          Module.finrank ℝ (vectorSpan ℝ F₀) ≤ Module.finrank ℝ (vectorSpan ℝ F) ∧
          ∀ v, v.val ∈ F → (φ v).val ∈ F₀

omit [FiniteDimensional ℝ X] [Fintype R] in
/-- Appendix B. In the two successive perturbations the vertex maps,
their common-face bounds and the weak knot comparisons compose. -/
theorem PreservesFaces.trans {A B C : Halfspaces X R} {time : X →ₗ[ℝ] ℝ} {knots : Finset ℝ}
    (old : PreservesFaces A B time knots) (new : PreservesFaces B C time knots) :
    PreservesFaces A C time knots := by
  obtain ⟨φ, left, firstFaces⟩ := old
  obtain ⟨ψ, right, nextFaces⟩ := new
  refine ⟨φ ∘ ψ, fun v => ⟨fun i eq => (left (ψ v)).1 i ((right v).1 i eq), ?_⟩, ?_⟩
  · intro c hc
    exact ⟨((left (ψ v)).2 c hc).1 ∘ ((right v).2 c hc).1,
      ((left (ψ v)).2 c hc).2 ∘ ((right v).2 c hc).2⟩
  · intro F convex extreme hasVertex
    obtain ⟨F₁, cv, ex, dim, land⟩ := nextFaces F convex extreme hasVertex
    obtain ⟨v, hv⟩ := hasVertex
    obtain ⟨F₀, cv₀, ex₀, dim₀, land₀⟩ := firstFaces F₁ cv ex ⟨ψ v, land v hv⟩
    exact ⟨F₀, cv₀, ex₀, dim₀.trans dim, fun z hz => land₀ _ (land z hz)⟩

/-- Appendix B. If a perturbation specializes every feasible point to the
old body preserving tight row labels and knot sides, simplicity supplies
a vertex map and the dimension bound for whole faces. -/
theorem faces_of_specialization (A Q : Halfspaces X R) (vertex : A.body.extremePoints ℝ)
    (simple : SimpleRows A) (time : X →ₗ[ℝ] ℝ) (knots : Finset ℝ)
    (specialize : ∀ x ∈ Q.body, ∃ y ∈ A.body, Retains A Q time knots x y) :
    SimpleRows Q ∧ PreservesFaces A Q time knots := by
  classical
  have atVertex (v : Q.body.extremePoints ℝ) : ∃ w : A.body.extremePoints ℝ,
      Retains A Q time knots v.val w.val ∧ ∃ B : RowBasis Q.normal,
        B.point Q.bound = v.val ∧ ∀ i, Q.normal i v.val = Q.bound i ↔ i ∈ B.val := by
    obtain ⟨y, oldFeasible, tracks⟩ := specialize v.val v.property.1
    obtain ⟨C, covers⟩ := extend_active A vertex simple oldFeasible
    obtain ⟨B, solves⟩ := vertex_has_basis Q.normal Q.bound v
    have incl (i : R) (hi : i ∈ B.val) : Q.normal i v.val = Q.bound i :=
      solves ▸ B.point_eq Q.bound ⟨i, hi⟩
    have tightOld (i : R) (hi : Q.normal i v.val = Q.bound i) : i ∈ C.val :=
      covers (mem_activeRows.mpr (tracks.1 i hi))
    have equal : B.val = C.val := Finset.eq_of_subset_of_card_le
      (fun i hi => tightOld i (incl i hi)) (by rw [card_basis, card_basis])
    have evaluates : C.point A.bound = y := by
      apply C.property.injective
      funext i
      exact (C.point_eq _ i).trans (tracks.1 _ (incl _ (equal.symm ▸ i.property))).symm
    have returned : y ∈ A.body.extremePoints ℝ := by
      rw [← evaluates]
      apply basis_point_vertex
      intro i
      rw [RowBasis.slack_apply, evaluates]
      exact sub_nonneg.mpr (oldFeasible i)
    refine ⟨⟨y, returned⟩, tracks, B, solves, fun i => ⟨?_, incl i⟩⟩
    exact fun h => equal.symm ▸ tightOld i h
  choose φ tracks basis solves active using atVertex
  refine ⟨fun v => ⟨basis v, solves v, active v⟩, φ, tracks, ?_⟩
  intro F convex extreme hasVertex
  obtain ⟨first, inFace⟩ := hasVertex
  obtain ⟨p, hp, common⟩ := Q.point_with_common_tight_rows ⟨first.val, inFace⟩ convex extreme.subset
  let T := activeRows Q.normal Q.bound p
  let F₀ := {z ∈ A.body | ∀ i ∈ T, A.normal i z = A.bound i}
  have lands (v : Q.body.extremePoints ℝ) (hv : v.val ∈ F) : (φ v).val ∈ F₀ :=
    ⟨(φ v).property.1, fun i hi => (tracks v).1 i (common ⟨i, mem_activeRows.mp hi⟩ _ hv)⟩
  have exposed : IsExposed ℝ A.body F₀ := A.equalities_exposed (φ first).property.1 (lands first inFace).2
  have oldDirections : vectorSpan ℝ F₀ ≤ (evaluation A.normal T).ker := by
    intro d hd
    apply funext
    intro i
    exact Halfspaces.linear_constant_on_span (A.normal i.val) (s := F₀) (fun _ h => h.2 _ i.property) hd
  have newDirections : (evaluation Q.normal T).ker ≤ vectorSpan ℝ F := by
    intro d hd
    apply Q.direction_mem_span extreme hp
    intro i hi
    exact congrFun hd ⟨i, mem_activeRows.mpr hi⟩
  obtain ⟨B, cover⟩ := extend_active A vertex simple (φ first).property.1
  have included : T ⊆ B.val := fun i hi => cover (mem_activeRows.mpr ((lands first inFace).2 i hi))
  exact ⟨F₀, exposed.convex A.convex_body, exposed.isExtreme,
    (Submodule.finrank_mono oldDirections).trans
      ((kernel_dimension A Q T B included).trans (Submodule.finrank_mono newDirections)), lands⟩

variable {D : Type} [Fintype D]

/-- A coefficient table stores each right-hand side at the index none and
each normal coefficient at its coordinate index. -/
def coefficientSystem (coords : Module.Basis D ℝ X) (a : R × Option D → ℝ) : Halfspaces X R where
  normal i := ∑ j, a (i, some j) • coords.coord j
  bound i := a (i, none)

/-- The coordinates of a given real halfspace description. -/
def coefficients (coords : Module.Basis D ℝ X) (A : Halfspaces X R) (key : R × Option D) : ℝ :=
  key.2.elim (A.bound key.1) (fun j => A.normal key.1 (coords j))

omit [FiniteDimensional ℝ X] [Fintype R] in
/-- Appendix B. Reading all rows in the chosen basis recovers the original system. -/
theorem coefficientSystem_coefficients (coords : Module.Basis D ℝ X) (A : Halfspaces X R) :
    coefficientSystem coords (coefficients coords A) = A := by
  obtain ⟨normal, bound⟩ := A
  apply congrArg (fun n => Halfspaces.mk n bound)
  funext i
  ext x
  change (∑ j : D, normal i (coords j) • coords.coord j) x = normal i x
  conv_rhs => rw [← coords.sum_repr x]
  simp

/-- Appendix B, rational realization. Starting with a compact simple real
description, approximate both normals and bounds by rational coefficients.
Any specified rational rows remain fixed. A finite collection of feasible
points strict on the other rows (for example the two end witnesses) stays
feasible, and every low-dimensional-face move specializes with its knot
comparisons preserved. -/
theorem rational_realization (coords : Module.Basis D ℝ X) (a : R × Option D → ℝ)
    (fixed : Finset R) (fixedData : R × Option D → ℚ)
    (exactFixed : ∀ i ∈ fixed, ∀ k, (fixedData (i, k) : ℝ) = a (i, k))
    (compact : IsCompact (coefficientSystem coords a).body) (simple : SimpleRows (coefficientSystem coords a))
    {center : X} (strict : ∀ i, (coefficientSystem coords a).bound i < (coefficientSystem coords a).normal i center)
    (anchors : Finset X) (feasible : ∀ x ∈ anchors, x ∈ (coefficientSystem coords a).body)
    (slack : ∀ x ∈ anchors, ∀ i ∉ fixed, (coefficientSystem coords a).bound i < (coefficientSystem coords a).normal i x)
    (time : X →ₗ[ℝ] ℝ) (knots : Finset ℝ) :
    ∃ u : R × Option D → ℚ, (∀ i ∈ fixed, ∀ k, u (i, k) = fixedData (i, k)) ∧
      let Q := coefficientSystem coords (fun j => (u j : ℝ))
      IsCompact Q.body ∧ (∀ i, Q.bound i < Q.normal i center) ∧
      (∀ x ∈ anchors, x ∈ Q.body) ∧ SimpleRows Q ∧
        PreservesFaces (coefficientSystem coords a) Q time knots := by
  classical
  let fill (v : R × Option D → ℝ) (j : R × Option D) := if j.1 ∈ fixed then (fixedData j : ℝ) else v j
  have original : fill a = a := by
    funext ⟨i, k⟩
    by_cases hi : i ∈ fixed <;> simp [fill, hi, exactFixed]
  let Q (v : R × Option D → ℝ) := coefficientSystem coords (fill v)
  have old : Q a = coefficientSystem coords a := congrArg (coefficientSystem coords) original
  have entry (j : R × Option D) : Continuous (fun v => fill v j) := by
    by_cases fixedRow : j.1 ∈ fixed
    · simpa only [fill, ite_eq_left fixedRow] using
        (continuous_const : Continuous (fun _ : R × Option D → ℝ => (fixedData j : ℝ)))
    · simpa only [fill, ite_eq_right fixedRow] using
        (continuous_apply j : Continuous (fun v : R × Option D → ℝ => v j))
  have cont (i : R) : Continuous (fun z : (R × Option D → ℝ) × X => (Q z.1).normal i z.2 - (Q z.1).bound i) := by
    simp only [Q, coefficientSystem, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact (continuous_finsetSum _ fun j _ =>
      ((entry (i, some j)).comp continuous_fst).mul ((coords.coord j).continuous_of_finiteDimensional.comp continuous_snd)).sub
      ((entry (i, none)).comp continuous_fst)
  have retained : ∀ᶠ v in 𝓝 a, ∀ x ∈ anchors, x ∈ (Q v).body := by
    apply anchors.finite_toSet.eventually_all.mpr
    intro x member
    apply eventually_all.mpr
    intro i
    by_cases fixedRow : i ∈ fixed
    · apply Eventually.of_forall
      intro v
      simpa [Q, coefficientSystem, fill, fixedRow, exactFixed i fixedRow] using feasible x member i
    · have near := (cont i).comp (continuous_id.prodMk (continuous_const (y := x)))
      have pos : 0 < (Q a).normal i x - (Q a).bound i := old ▸ sub_pos.mpr (slack x member i fixedRow)
      filter_upwards [continuousAt_const.eventually_lt near.continuousAt pos] with v good
      exact (sub_pos.mp good).le
  have transfer := bounded_transfer Q a cont (old ▸ compact) (old ▸ strict) time knots
  obtain ⟨_, vertex⟩ := compact.extremePoints_nonempty ⟨center, fun i => (strict i).le⟩
  have good : ∀ᶠ v in 𝓝 a, IsCompact (Q v).body ∧ (∀ i, (Q v).bound i < (Q v).normal i center) ∧
      (∀ x ∈ anchors, x ∈ (Q v).body) ∧ SimpleRows (Q v) ∧
        PreservesFaces (coefficientSystem coords a) (Q v) time knots := by
    filter_upwards [transfer, retained] with v h pts
    exact ⟨h.1, h.2.1, pts, faces_of_specialization _ _ ⟨_, vertex⟩ simple time knots (old ▸ h.2.2)⟩
  have dense : DenseRange (fun v : R × Option D → ℚ => fun i => (v i : ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨U, inGood, opened, atOld⟩ := mem_nhds_iff.mp good
  have rangeDense : Dense (Set.range (fun v : R × Option D → ℚ => fun i => (v i : ℝ))) := dense
  obtain ⟨_, inU, v, rfl⟩ := rangeDense.inter_open_nonempty _ opened ⟨a, atOld⟩
  let u (j : R × Option D) := if j.1 ∈ fixed then fixedData j else v j
  have same : (fun j => (u j : ℝ)) = fill (fun i => (v i : ℝ)) := by
    funext j
    by_cases hi : j.1 ∈ fixed <;> simp [u, fill, hi]
  refine ⟨u, fun i hi k => by simp [u, hi], ?_⟩
  rw [same]
  exact inGood inU

/-- Appendix B. Every geometric vertex of a rational halfspace description
has rational coordinates in the specified basis. Solve its tight basis
equations over the rationals and use uniqueness over the reals. -/
theorem rational_vertex_coordinates (coords : Module.Basis D ℝ X) (a : R × Option D → ℚ)
    (v : (coefficientSystem coords (fun j => (a j : ℝ))).body.extremePoints ℝ) :
    ∃ u : D → ℚ, ∀ j, coords.coord j v.val = (u j : ℝ) := by
  classical
  let A := coefficientSystem coords (fun j => (a j : ℝ))
  obtain ⟨B, solves⟩ := vertex_has_basis A.normal A.bound v
  let lift (u : D → ℚ) := coords.equivFun.symm (fun j => (u j : ℝ))
  let equations : (D → ℚ) →ₗ[ℚ] (B.val → ℚ) := LinearMap.pi fun i =>
    ∑ j : D, a (i.val, some j) • LinearMap.proj j
  have coordinate (u : D → ℚ) (j : D) : coords.coord j (lift u) = (u j : ℝ) :=
    congrFun (coords.equivFun.apply_symm_apply _) j
  have commutes (u : D → ℚ) (i : B.val) : A.normal i.val (lift u) = (equations u i : ℝ) := by
    simp only [A, coefficientSystem, LinearMap.sum_apply, LinearMap.smul_apply, coordinate,
      smul_eq_mul, equations, LinearMap.pi_apply, LinearMap.proj_apply, Rat.cast_sum, Rat.cast_mul]
  have inj : Function.Injective equations := by
    intro u w equal
    have same : lift u = lift w := by
      apply B.property.injective
      funext i
      exact (commutes u i).trans ((congrArg (fun n : ℚ => (n : ℝ)) (congrFun equal i)).trans (commutes w i).symm)
    funext j
    exact_mod_cast (coordinate u j).symm.trans ((congrArg (coords.coord j) same).trans (coordinate w j))
  have dim : Module.finrank ℚ (D → ℚ) = Module.finrank ℚ (B.val → ℚ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_basis A B]
    simpa using coords.equivFun.finrank_eq.symm
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
    (fun i : B.val => a (i.val, none))
  have point : lift u = v.val := by
    apply B.property.injective
    funext i
    exact (commutes u i).trans ((congrArg (fun n : ℚ => (n : ℝ)) (congrFun hu i)).trans
      (solves ▸ B.point_eq A.bound i).symm)
  exact ⟨u, fun j => point ▸ coordinate u j⟩

/-- The bounds at the intermediate simple polytope and both vertex maps.
Each moving row has a strictly negative rational increment. -/
def OutwardRelaxation (A Q : Halfspaces X R) (fixed : Finset R) (center : X)
    (anchors : Finset X) (time : X →ₗ[ℝ] ℝ) (knots : Finset ℝ) : Prop :=
  ∃ b' : R → ℝ, (∀ i ∈ fixed, b' i = A.bound i) ∧
    (∀ i ∉ fixed, ∃ δ : ℚ, δ < 0 ∧ b' i = (δ : ℝ) + A.bound i) ∧
    let M := system A.normal b'
    IsCompact M.body ∧ (∀ i, M.bound i < M.normal i center) ∧
    (∀ x ∈ anchors, x ∈ M.body) ∧ SimpleRows M ∧
      PreservesFaces A M time knots ∧ PreservesFaces M Q time knots

/-- Appendix B, the two perturbations together. Rationality is needed
initially only on the fixed rows. First relax the other bounds to obtain
simplicity, then move their coefficients to rational values. All originally
feasible anchors remain, and moves specialize to the initial real body. -/
theorem rational_simple_approximation (coords : Module.Basis D ℝ X) (a : R × Option D → ℝ)
    (fixed : Finset R) (fixedData : R × Option D → ℚ)
    (exactFixed : ∀ i ∈ fixed, ∀ k, (fixedData (i, k) : ℝ) = a (i, k))
    (oneFixed : ∀ (x : X) i, i ∈ fixed → (coefficientSystem coords a).normal i x = a (i, none) →
      (coefficientSystem coords a).normal i ≠ 0 ∧
        ∀ j ∈ fixed, (coefficientSystem coords a).normal j x = a (j, none) → j = i)
    (compact : IsCompact (coefficientSystem coords a).body) {center : X}
    (strict : ∀ i, a (i, none) < (coefficientSystem coords a).normal i center)
    (anchors : Finset X) (feasible : ∀ x ∈ anchors, x ∈ (coefficientSystem coords a).body)
    (time : X →ₗ[ℝ] ℝ) (knots : Finset ℝ) :
    ∃ u : R × Option D → ℚ, (∀ i ∈ fixed, ∀ k, u (i, k) = fixedData (i, k)) ∧
      let Q := coefficientSystem coords (fun j => (u j : ℝ))
      IsCompact Q.body ∧ (∀ i, Q.bound i < Q.normal i center) ∧
      (∀ x ∈ anchors, x ∈ Q.body) ∧ SimpleRows Q ∧
        PreservesFaces (coefficientSystem coords a) Q time knots ∧
        OutwardRelaxation (coefficientSystem coords a) Q fixed center anchors time knots := by
  classical
  let A := coefficientSystem coords a
  let withBound (b : R → ℝ) := system A.normal b
  have cont (i : R) : Continuous (fun z : (R → ℝ) × X =>
      (withBound z.1).normal i z.2 - (withBound z.1).bound i) :=
    ((A.normal i).continuous_of_finiteDimensional.comp continuous_snd).sub
      ((continuous_apply i).comp continuous_fst)
  let condition (b : R → ℝ) := IsCompact (withBound b).body ∧
    (∀ i, b i < A.normal i center) ∧ PreservesFaces A (withBound b) time knots
  have near : ∀ᶠ b in 𝓝 A.bound, condition b := by
    have bounded := bounded_transfer withBound A.bound cont compact strict time knots
    filter_upwards [bounded, common_old_face A.normal A.bound time knots] with b body returns
    obtain ⟨φ, tight, sides, faces⟩ := returns
    exact ⟨body.1, body.2.1, φ, fun v => ⟨tight v, sides v⟩, faces⟩
  obtain ⟨δ, negative, first, varying, held, simple⟩ :=
    exists_rational_relaxation A.normal A.bound fixedᶜ (by simpa [A, coefficientSystem] using oneFixed) condition near
  let b' := groupedBounds A.bound (rowGroup fixedᶜ) (fun i => (δ i : ℝ))
  let coefficients (j : R × Option D) := j.2.elim (b' j.1) (fun i => a (j.1, some i))
  have newSystem : coefficientSystem coords coefficients = withBound b' := rfl
  have fixedCoefficients (i : R) (hi : i ∈ fixed) (k : Option D) :
      (fixedData (i, k) : ℝ) = coefficients (i, k) := by
    cases k with
    | none => exact (exactFixed i hi none).trans (held i (by simpa using hi)).symm
    | some j => exact exactFixed i hi (some j)
  have lower (i : R) (hi : i ∉ fixed) : b' i < A.bound i := by
    rw [show b' i = _ from varying i (Finset.mem_compl.mpr hi)]
    have val : (δ i : ℝ) < 0 := by exact_mod_cast negative i
    linarith
  have strictAnchor (x : X) (member : x ∈ anchors) (i : R) (hi : i ∉ fixed) : b' i < A.normal i x :=
    (lower i hi).trans_le (feasible x member i)
  have anchorsStill (x : X) (member : x ∈ anchors) : x ∈ (withBound b').body := by
    intro i
    by_cases hi : i ∈ fixed
    · change b' i ≤ A.normal i x
      rw [show b' i = A.bound i from held i (by simpa using hi)]
      exact feasible x member i
    · exact (strictAnchor x member i hi).le
  obtain ⟨u, unchanged, closed, centerStill, anchorStill, finalSimple, finalFaces⟩ :=
    rational_realization coords coefficients fixed fixedData fixedCoefficients first.1 simple
      first.2.1 anchors anchorsStill strictAnchor time knots
  exact ⟨u, unchanged, closed, centerStill, anchorStill, finalSimple,
    first.2.2.trans (newSystem ▸ finalFaces), b', fun i hi => held i (by simpa using hi),
    fun i hi => ⟨δ i, negative i, varying i (Finset.mem_compl.mpr hi)⟩,
    first.1, first.2.1, anchorsStill, simple, first.2.2, finalFaces⟩

end HirschJournal.RationalApproximation
