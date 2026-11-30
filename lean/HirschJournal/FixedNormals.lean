import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Fixed normals and grouped velocities

Independent formalization of the fixed-normals lemma in §3, “What the
scheduler supplies,” of
`a-self-contained-polynomial-hirsch-counterexample-journal.tex`.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace HirschJournal.FixedNormals

variable {R X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Evaluate a direction on the selected rows of the normal matrix. -/
def evaluation (normal : R → X →ₗ[ℝ] ℝ) (rows : Finset R) : X →ₗ[ℝ] (rows → ℝ) :=
  LinearMap.pi fun row => normal row.val

/-- A basis is a set of rows whose values specify a unique point. -/
abbrev RowBasis (normal : R → X →ₗ[ℝ] ℝ) :=
  {rows : Finset R // Function.Bijective (evaluation normal rows)}

namespace RowBasis

variable {normal : R → X →ₗ[ℝ] ℝ} (basis : RowBasis normal)

/-- Solve the selected equations for the given right-hand sides. -/
def point : (R → ℝ) →ₗ[ℝ] X :=
  (LinearEquiv.ofBijective _ basis.property).symm.toLinearMap.comp
    (LinearMap.pi fun row : basis.val => LinearMap.proj row.val)

/-- The basis point satisfies its defining equations. -/
theorem point_eq (bounds : R → ℝ) (row : basis.val) :
    normal row.val (basis.point bounds) = bounds row.val :=
  congrFun ((LinearEquiv.ofBijective _ basis.property).apply_symm_apply
    (fun row : basis.val => bounds row.val)) row

/-- The row slack at the basis point as a linear function of the full
right-hand side vector. -/
def slack (row : R) : (R → ℝ) →ₗ[ℝ] ℝ :=
  (normal row).comp basis.point - LinearMap.proj row

theorem slack_apply (row : R) (bounds : R → ℝ) :
    basis.slack row bounds = normal row (basis.point bounds) - bounds row := rfl

/-- §3, fixed normals. Near a fixed right-hand side, feasibility and
equalities at the points of this basis transfer back to the fixed bound. -/
theorem stable_near [Fintype R] (bounds : R → ℝ) :
    ∀ᶠ bounds' in 𝓝 bounds,
      (∀ row, 0 ≤ basis.slack row bounds') →
        (∀ row, 0 ≤ basis.slack row bounds) ∧
          ∀ row, basis.slack row bounds' = 0 → basis.slack row bounds = 0 := by
  have hstable : ∀ᶠ bounds' in 𝓝 bounds, ∀ row,
      (0 ≤ basis.slack row bounds' → 0 ≤ basis.slack row bounds) ∧
      (basis.slack row bounds' = 0 → basis.slack row bounds = 0) := by
    apply Filter.eventually_all.mpr
    intro row
    have hc : Continuous (basis.slack row) := (basis.slack row).continuous_of_finiteDimensional
    by_cases h : 0 ≤ basis.slack row bounds
    · by_cases hz : basis.slack row bounds = 0
      · exact Filter.Eventually.of_forall fun _ => ⟨fun _ => h, fun _ => hz⟩
      · filter_upwards [hc.continuousAt.eventually_ne hz] with b' hb'
        exact ⟨fun _ => h, fun ht => (hb' ht).elim⟩
    · have hlt := hc.continuousAt.eventually_lt continuousAt_const (lt_of_not_ge h)
      filter_upwards [hlt] with b' hb'
      exact ⟨fun ht => (hb'.not_ge ht).elim, fun ht => (hb'.ne ht).elim⟩
  filter_upwards [hstable] with bounds' hfeas h
  exact ⟨fun row => (hfeas row).1 (h row), fun row => (hfeas row).2⟩

end RowBasis

/-- §3, fixed normals. The neighborhood is uniform over all bases, so a
basis chosen after perturbing the bound has the same feasibility and
retains its specified equalities when returned to the fixed bound. -/
theorem stable_near_all_bases [Fintype R] (normal : R → X →ₗ[ℝ] ℝ) (bounds : R → ℝ) :
    ∀ᶠ bounds' in 𝓝 bounds, ∀ basis : RowBasis normal,
      (∀ row, 0 ≤ basis.slack row bounds') →
        (∀ row, 0 ≤ basis.slack row bounds) ∧
          ∀ row, basis.slack row bounds' = 0 → basis.slack row bounds = 0 := by
  exact Filter.eventually_all.mpr fun basis => basis.stable_near bounds

/-- A positive radius determined solely by the fixed matrix and bounds.
It is chosen before any inner reading, polygon scale or path is supplied. -/
def stabilityRadius [Fintype R] (normal : R → X →ₗ[ℝ] ℝ) (bounds : R → ℝ) : ℝ :=
  (Metric.mem_nhds_iff.mp (stable_near_all_bases normal bounds)).choose

theorem stabilityRadius_pos [Fintype R] (normal : R → X →ₗ[ℝ] ℝ) (bounds : R → ℝ) :
    0 < stabilityRadius normal bounds :=
  (Metric.mem_nhds_iff.mp (stable_near_all_bases normal bounds)).choose_spec.1

theorem stable_on_ball [Fintype R] (normal : R → X →ₗ[ℝ] ℝ) (bounds : R → ℝ)
    {b} (inside : b ∈ Metric.ball bounds (stabilityRadius normal bounds)) (basis : RowBasis normal)
    (feasible : ∀ r, 0 ≤ basis.slack r b) :
    (∀ r, 0 ≤ basis.slack r bounds) ∧ ∀ r, basis.slack r b = 0 → basis.slack r bounds = 0 :=
  (Metric.mem_nhds_iff.mp (stable_near_all_bases normal bounds)).choose_spec.2 inside basis feasible

/-- A parameter is suitable when each affine test vanishing there is
identically zero on the entire parameter space. -/
def genericParameters {P I : Type*} [AddCommGroup P] [Module ℝ P]
    (test : I → P →ᵃ[ℝ] ℝ) : Set P :=
  {p | ∀ i, test i p = 0 → ∀ q, test i q = 0}

section Generic

variable {P I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem one_test_open_dense [FiniteDimensional ℝ P] (test : P →ᵃ[ℝ] ℝ) :
    IsOpen {p | test p = 0 → ∀ q, test q = 0} ∧
    Dense {p | test p = 0 → ∀ q, test q = 0} := by
  classical
  by_cases hid : ∀ q, test q = 0
  · simp [hid]
  have hset : {p | test p = 0 → ∀ q, test q = 0} = test ⁻¹' ({0}ᶜ : Set ℝ) := by
    ext p
    simp [hid]
  rw [hset]
  have hc : Continuous test := AffineMap.continuous_linear_iff.mp
    test.linear.continuous_of_finiteDimensional
  refine ⟨isOpen_compl_singleton.preimage hc, ?_⟩
  by_cases hl : test.linear = 0
  · have hconst (p : P) : test p = test 0 := by
      have h := test.linear_apply_vsub p 0
      simpa [hl, vsub_eq_sub, sub_eq_zero] using h.symm
    have hzero : test 0 ≠ 0 := fun h => hid fun p => (hconst p).trans h
    have hfull : test ⁻¹' ({0}ᶜ : Set ℝ) = univ := by
      ext p
      simp [hconst p, hzero]
    rw [hfull]
    exact dense_univ
  · have hsurj : Function.Surjective test.linear := by
      obtain ⟨d, hd⟩ : ∃ d, test.linear d ≠ 0 := by
        by_contra! hz
        exact hl (LinearMap.ext fun x => hz x)
      intro t
      refine ⟨(t / test.linear d) • d, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hd]
    exact (dense_compl_singleton (0 : ℝ)).preimage
      (AffineMap.isOpenMap_linear_iff.mp (test.linear.isOpenMap_of_finiteDimensional hsurj))

/-- §3, fixed normals. The simultaneous generic choices for finitely many
affine slacks form a dense open set. -/
theorem genericParameters_open_dense [FiniteDimensional ℝ P] [Finite I]
    (test : I → P →ᵃ[ℝ] ℝ) : IsOpen (genericParameters test) ∧ Dense (genericParameters test) := by
  have hset : genericParameters test = ⋂ i, {p | test i p = 0 → ∀ q, test i q = 0} := by
    ext p
    simp [genericParameters]
  rw [hset]
  exact ⟨isOpen_iInter_of_finite fun i => (one_test_open_dense (test i)).1,
    dense_iInter_of_isOpen (fun i => (one_test_open_dense (test i)).1)
      (fun i => (one_test_open_dense (test i)).2)⟩

end Generic

variable {G : Type*}

/-- Give every red row of a group the same variable raise. Ordinary rows
have no group and keep their fixed right-hand sides. -/
def groupedBounds (fixed : R → ℝ) (group : R → Option G) : (G → ℝ) →ᵃ[ℝ] (R → ℝ) :=
  (LinearMap.pi fun row => (group row).elim 0 LinearMap.proj).toAffineMap +
    AffineMap.const ℝ (G → ℝ) fixed

theorem groupedBounds_linear (fixed : R → ℝ) (group : R → Option G) (velocity : G → ℝ) (row : R) :
    (groupedBounds fixed group).linear velocity row = (group row).elim 0 velocity := by
  simp only [groupedBounds, AffineMap.add_linear, LinearMap.toAffineMap_linear,
    AffineMap.const_linear, add_zero, LinearMap.pi_apply]
  cases group row <;> rfl

/-- An affine test on a group-raise parameter is the slack of one row
at one of the basis points for the resulting bounds. -/
def groupedSlack (normal : R → X →ₗ[ℝ] ℝ) (fixed : R → ℝ) (group : R → Option G)
    (entry : RowBasis normal × R) : (G → ℝ) →ᵃ[ℝ] ℝ :=
  (entry.1.slack entry.2).toAffineMap.comp (groupedBounds fixed group)

/-- §3, fixed normals. The conditions on all basis slacks can be met
simultaneously by generic grouped raises. -/
theorem groupedParameters_open_dense [Fintype R] [Fintype G]
    (normal : R → X →ₗ[ℝ] ℝ) (fixed : R → ℝ) (group : R → Option G) :
    IsOpen (genericParameters (groupedSlack normal fixed group)) ∧
      Dense (genericParameters (groupedSlack normal fixed group)) :=
  genericParameters_open_dense _

/-- §3, fixed normals. In any nonempty open set of raising parameters,
one can take the simultaneous generic parameters to be rational. -/
theorem exists_rational_generic {I : Type*} [Finite I] [Fintype G]
    (test : I → (G → ℝ) →ᵃ[ℝ] ℝ)
    (allowed : Set (G → ℝ)) (hopen : IsOpen allowed) (hnonempty : allowed.Nonempty) :
    ∃ parameter : G → ℚ, (fun i => (parameter i : ℝ)) ∈ allowed ∧
      (fun i => (parameter i : ℝ)) ∈ genericParameters test := by
  have hgeneric := genericParameters_open_dense test
  have hcast : DenseRange (fun q : G → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  have hreached := hgeneric.2.inter_open_nonempty allowed hopen hnonempty
  have hcastDense : Dense (Set.range (fun q : G → ℚ => fun i => (q i : ℝ))) := hcast
  obtain ⟨_, ⟨hallowed, htest⟩, hcastPoint⟩ :=
    hcastDense.inter_open_nonempty _ (hopen.inter hgeneric.1) hreached
  obtain ⟨q, rfl⟩ := hcastPoint
  exact ⟨q, hallowed, htest⟩

/-- §3, fixed normals. At a generic grouped raise, one linear lift
realizes every prescribed group velocity on all tight rows. The rows
with no group stay fixed. -/
theorem grouped_velocity_lift
    {normal : R → X →ₗ[ℝ] ℝ} {fixed : R → ℝ} {group : R → Option G}
    {parameter : G → ℝ} (hgeneric : parameter ∈ genericParameters (groupedSlack normal fixed group))
    (basis : RowBasis normal) :
    ∃ lift : (G → ℝ) →ₗ[ℝ] X, ∀ row,
      basis.slack row (groupedBounds fixed group parameter) = 0 →
        ∀ velocity, normal row (lift velocity) = (group row).elim 0 velocity := by
  let bounds := groupedBounds fixed group
  refine ⟨basis.point.comp bounds.linear, fun row htight velocity => ?_⟩
  have hzero := hgeneric (basis, row) htight (velocity + parameter)
  change basis.slack row (bounds (velocity + parameter)) = 0 at hzero
  have hshift : bounds (velocity + parameter) = bounds.linear velocity + bounds parameter :=
    bounds.map_vadd parameter velocity
  rw [hshift, map_add, htight, add_zero, basis.slack_apply] at hzero
  have hval := sub_eq_zero.mp hzero
  exact hval.trans (groupedBounds_linear fixed group velocity row)

/-- §3, resource-window transfer. An arbitrary sufficiently close temporary
bound can be used to select a feasible basis. Back at the generic grouped
probe, every equality of that temporary basis is retained and the lifted
motion realizes all its prescribed group velocities. -/
theorem probe_lift_of_nearby_basis [Fintype R]
    {normal : R → X →ₗ[ℝ] ℝ} {fixed : R → ℝ} {group : R → Option G}
    {parameter : G → ℝ} (hgeneric : parameter ∈ genericParameters (groupedSlack normal fixed group)) :
    ∀ᶠ temporary in 𝓝 (groupedBounds fixed group parameter), ∀ basis : RowBasis normal,
      (∀ row, 0 ≤ basis.slack row temporary) →
      ∃ lift : (G → ℝ) →ₗ[ℝ] X,
        (∀ row, 0 ≤ basis.slack row (groupedBounds fixed group parameter)) ∧
        ∀ row, basis.slack row temporary = 0 →
          basis.slack row (groupedBounds fixed group parameter) = 0 ∧
            ∀ velocity, normal row (lift velocity) = (group row).elim 0 velocity := by
  filter_upwards [stable_near_all_bases normal (groupedBounds fixed group parameter)] with temporary hnear
  intro basis hfeasible
  obtain ⟨hprobe, hretain⟩ := hnear basis hfeasible
  obtain ⟨lift, hlift⟩ := grouped_velocity_lift hgeneric basis
  exact ⟨lift, hprobe, fun row htight => ⟨hretain row htight, hlift row (hretain row htight)⟩⟩

end HirschJournal.FixedNormals
