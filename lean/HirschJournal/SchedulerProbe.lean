import HirschJournal.ProbeFaces
import HirschJournal.ResourceVelocities

/-!
# The temporary scheduler slice

This is the §3 resource-window perturbation. On the retained scheduler
coordinates the ordinary bounds stay at the current physical time.
Violated red rows and red representatives used by tight supported
expansions are made tight at the given point. The resulting feasible
face has a basis by the individual floors.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace HirschJournal.FixedNormals

variable {R C I : Type*}

private def temporaryBounds (group : R → Option (C × I)) (used : Set R)
    (probe ordinary observed : R → ℝ) : R → ℝ := by
  classical
  exact fun r =>
    if group r = none then ordinary r
    else if r ∈ used ∨ observed r < probe r then observed r else probe r

/-- The ordinary rows tight at the current point, together with the red
representatives in tight supported expansions. -/
def keptRows (group : R → Option (C × I)) (used : Set R)
    (ordinary observed : R → ℝ) : Set R :=
  {r | (group r = none ∧ observed r = ordinary r) ∨ r ∈ used}

/-- Select the clients with a tight red representative of the chosen color
at the probe basis. -/
def representedClients {X : Type*} [AddCommGroup X] [Module ℝ X]
    {normal : R → X →ₗ[ℝ] ℝ} (basis : RowBasis normal) (group : R → Option (C × I))
    (probe : R → ℝ) (color : C) : Set I :=
  {i | ∃ r, basis.slack r probe = 0 ∧ group r = some (color, i)}

private theorem temporaryBounds_spec
    (group : R → Option (C × I)) (used : Set R) (probe ordinary observed : R → ℝ)
    (δ : ℝ) (hδ : 0 < δ)
    (hordinary : ∀ r, group r = none → ordinary r ≤ observed r)
    (hused : ∀ r ∈ used, group r ≠ none)
    (hordinaryNear : ∀ r, group r = none → |ordinary r - probe r| < δ)
    (hredLower : ∀ r, group r ≠ none → probe r - δ < observed r)
    (husedNear : ∀ r ∈ used, |observed r - probe r| < δ) :
    (∀ r, temporaryBounds group used probe ordinary observed r ≤ observed r) ∧
      (∀ r ∈ keptRows group used ordinary observed,
        temporaryBounds group used probe ordinary observed r = observed r) ∧
      (∀ r, |temporaryBounds group used probe ordinary observed r - probe r| < δ) := by
  classical
  constructor
  · intro r
    by_cases hg : group r = none
    · simpa [temporaryBounds, hg] using hordinary r hg
    · by_cases hr : r ∈ used ∨ observed r < probe r
      · simp [temporaryBounds, hg, hr]
      · simpa [temporaryBounds, hg, hr] using le_of_not_gt (fun h => hr (Or.inr h))
  constructor
  · rintro r (hord | hr)
    · simp [temporaryBounds, hord.1, hord.2]
    · simp [temporaryBounds, hused r hr, hr]
  · intro r
    by_cases hg : group r = none
    · simpa [temporaryBounds, hg] using hordinaryNear r hg
    · by_cases hu : r ∈ used
      · simpa [temporaryBounds, hg, hu] using husedNear r hu
      · by_cases hlt : observed r < probe r
        · have hl := hredLower r hg
          simpa [temporaryBounds, hg, hu, hlt, abs_of_neg (sub_neg.mpr hlt)] using
            (show -(observed r - probe r) < δ by linarith)
        · simpa [temporaryBounds, hg, hu, hlt] using hδ

/-- §3, “Transferring the kernel bound.” On a viable scheduler restriction,
the two classes of slack estimates place its temporary bounds in the
uniform probe neighborhood. Face completion gives a feasible probe basis,
the service property gives a viable set of clients, and genericity gives
the linear lift on every probe-tight row. -/
theorem resource_probe_completion {Coord : Type*} [Fintype Coord] [Fintype R]
    (normal : R → (Coord → ℝ) →ₗ[ℝ] ℝ) (group : R → Option (C × I))
    (fixed : R → ℝ) (parameter : C × I → ℝ)
    (hgeneric : parameter ∈ genericParameters (groupedSlack normal fixed group))
    (floors : ∀ i, ∃ (r : R) (w : ℝ), 0 < w ∧ normal r = w • LinearMap.proj i)
    (color : C) (viable : Set I → Prop)
    (service : ∀ basis : RowBasis normal,
      (∀ r, 0 ≤ basis.slack r (groupedBounds fixed group parameter)) →
        viable (representedClients basis group (groupedBounds fixed group parameter) color)) :
    ∃ δ > 0, δ = stabilityRadius normal (groupedBounds fixed group parameter) ∧
      ∀ (point : Coord → ℝ) (ordinary : R → ℝ) (used : Set R),
      (∀ r, group r = none → ordinary r ≤ normal r point) →
      (∀ r ∈ used, group r ≠ none) →
      (∀ r, group r = none → |ordinary r - groupedBounds fixed group parameter r| < δ) →
      (∀ r, group r ≠ none → groupedBounds fixed group parameter r - δ < normal r point) →
      (∀ r ∈ used, |normal r point - groupedBounds fixed group parameter r| < δ) →
      ∃ basis : RowBasis normal, ∃ lift : (C × I → ℝ) →ₗ[ℝ] (Coord → ℝ),
        let probe := groupedBounds fixed group parameter
        (∀ r, 0 ≤ basis.slack r probe) ∧
        viable (representedClients basis group probe color) ∧
        (∀ r ∈ keptRows group used ordinary (fun r => normal r point), basis.slack r probe = 0) ∧
        (∀ r, basis.slack r probe = 0 →
          ∀ velocity, normal r (lift velocity) = (group r).elim 0 velocity) := by
  let probe := groupedBounds fixed group parameter
  let δ := stabilityRadius normal probe
  have hδ := stabilityRadius_pos normal probe
  refine ⟨δ, hδ, rfl, fun point ordinary used hord hused hordNear hredLower husedNear => ?_⟩
  let observed := fun r => normal r point
  let temporary := temporaryBounds group used probe ordinary observed
  obtain ⟨hfeasible, hkeep, hnear⟩ :=
    temporaryBounds_spec group used probe ordinary observed δ hδ hord hused hordNear hredLower husedNear
  have htemp : temporary ∈ Metric.ball probe δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro r
    simpa [Real.dist_eq] using hnear r
  obtain ⟨basis, hb, hbtight⟩ := feasible_basis_of_individual_floors
    normal temporary (keptRows group used ordinary observed) hfeasible
    (fun r hr => (hkeep r hr).symm) floors
  obtain ⟨hprobe, hretain⟩ := stable_on_ball normal probe htemp basis hb
  obtain ⟨lift, hlift⟩ := grouped_velocity_lift hgeneric basis
  exact ⟨basis, lift, hprobe, service basis hprobe, fun r hr => hretain r (hbtight r hr), hlift⟩

end HirschJournal.FixedNormals
