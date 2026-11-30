import HirschJournal.SchedulerProbe

/-!
# The resource certificate at a passage point

This assembles the temporary probe slice and the resource-velocity
injection. The scheduler's service property and the estimates for the
chosen polygon packet are the geometric inputs.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.FixedNormals

/-- Keep precisely the scheduler rows supported on the retained coordinates. -/
abbrev SupportedRows {S R : Type*} (rows : R → BlockingRow S) (V : Set S) :=
  {row : R // (rows row).SupportedOn V}

/-- The normal for a retained scheduler row uses only retained coordinates. -/
def restrictedNormal {S R : Type*} (rows : R → BlockingRow S) (V : Set S) [Fintype V] :
    SupportedRows rows V → (V → ℝ) →ₗ[ℝ] ℝ :=
  fun row => (rows row.val).normalOn V

private theorem sum_of_zero_outside {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (U : Set ι) [Fintype U] (f : ι → M) (hzero : ∀ i ∉ U, f i = 0) :
    (∑ i : U, f i.val) = ∑ i, f i := by
  classical
  rw [Finset.sum_set_coe U]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hzero i (by simpa using hi))

/-- On a supported row, evaluating the projected point gives the same
normal value as evaluating the full point. -/
theorem restrictedNormal_apply {S R : Type*} [Fintype S] (rows : R → BlockingRow S)
    (V : Set S) [Fintype V] (row : SupportedRows rows V) (y : S → ℝ) :
    restrictedNormal rows V row (fun i => y i.val) = (rows row.val).normal y := by
  classical
  simp only [restrictedNormal, BlockingRow.normalOn, BlockingRow.normal,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  refine sum_of_zero_outside V (fun i => (rows row.val).coefficients i * y i) ?_
  intro i hi
  have hz : (rows row.val).coefficients i = 0 :=
    le_antisymm (le_of_not_gt (fun h => hi (row.property i h))) ((rows row.val).nonneg_coefficients i)
  simp [hz]

/-- The individual floor of a retained coordinate is still an individual
floor in the restriction. -/
theorem restricted_individual_floors {S R : Type*} [DecidableEq S]
    (rows : R → BlockingRow S) (V : Set S) [Fintype V]
    (floor : ∀ i, ∃ (r : R) (w : ℝ), 0 < w ∧
      ∀ j, (rows r).coefficients j = if j = i then w else 0) :
    ∀ i, ∃ (r : SupportedRows rows V) (w : ℝ), 0 < w ∧
      restrictedNormal rows V r = w • LinearMap.proj i := by
  intro i
  obtain ⟨r, w, hw, hf⟩ := floor i.val
  have hsupport : (rows r).SupportedOn V := by
    intro j hj
    by_cases hji : j = i.val
    · exact hji.symm ▸ i.property
    · simp [hf, hji] at hj
  refine ⟨⟨r, hsupport⟩, w, hw, ?_⟩
  ext y
  simp [restrictedNormal, BlockingRow.normalOn, hf,
    smul_eq_mul, ← Subtype.ext_iff]

/-- §3, “Transferring the kernel bound.” In a resource passage, complete
the explicit temporary slice and use its tight red representatives to
certify the input reading. The ambient direction space is the space of
the retained outer coordinates.

For each tight supported outer row, the supplied normal equation uses
either ordinary tight rows and used representatives of a different
color, or the chosen red representative of each positively weighted
client of a tight input row in the selected resource packet. The latter
form comes from dividing the red slack by `ε`. -/
theorem resource_reading_certificate
    {R C I Coord InputRow Y : Type*} [Fintype I] [Fintype R] [Fintype Coord]
    [AddCommGroup Y] [Module ℝ Y] [Module.Finite ℝ Y]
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
      ∀ {ε : ℝ}, 0 < ε → ∀ (input : InputRow → BlockingRow I) (reading : Point I),
      ∀ {A : Type*} (outerNormal : A → Y →ₗ[ℝ] ℝ) (embed : (Coord → ℝ) →ₗ[ℝ] Y), Function.Injective embed →
      (∀ a,
        (∃ weight : R → ℝ, (outerNormal a).comp embed = ∑ r, weight r • normal r ∧
          ∀ r, weight r ≠ 0 →
            (group r = none ∧ normal r point = ordinary r) ∨
              (r ∈ used ∧ ∃ q, group r = some q ∧ q.1 ≠ color)) ∨
        (∃ row, (input row).slack reading = 0 ∧ ∃ chosen : I → R,
          (outerNormal a).comp embed = ε⁻¹ • ∑ i, (input row).coefficients i • normal (chosen i) ∧
          ∀ i, 0 < (input row).coefficients i →
            chosen i ∈ used ∧ group (chosen i) = some (color, i))) →
      ∃ (U : Set I) (finiteU : Fintype U), viable U ∧
        Module.finrank ℝ (@restrictedKernel I InputRow _ input U finiteU reading) ≤
          Module.finrank ℝ ↥(⨅ a, LinearMap.ker (outerNormal a)) := by
  classical
  obtain ⟨δ, hδ, radius_eq, hcompletion⟩ :=
    resource_probe_completion normal group fixed parameter hgeneric floors color viable service
  refine ⟨δ, hδ, radius_eq, fun point ordinary used ho hu hnear hlower hused ε hε input reading A outerNormal embed hinj equations => ?_⟩
  obtain ⟨basis, lift, hprobe, hv, hkeep, hlift⟩ :=
    hcompletion point ordinary used ho hu hnear hlower hused
  let probe := groupedBounds fixed group parameter
  let tight := {r | basis.slack r probe = 0}
  let U := representedClients basis group probe color
  let finiteU := Fintype.ofFinite U
  let : Fintype U := finiteU
  have husedTight : ∀ r ∈ used, r ∈ tight := fun r hr => hkeep r (Or.inr hr)
  have hrepresented : ∀ i : U, ∃ r ∈ tight, group r = some (color, i.val) := fun i => i.property
  refine ⟨U, finiteU, hv, resource_kernel_le normal group tight lift
    (fun r hr => hlift r hr) color U hε hrepresented input reading outerNormal embed hinj ?_⟩
  intro a
  rcases equations a with ⟨weight, hnormal, hweight⟩ | ⟨row, htight, chosen, hnormal, hchosen⟩
  · refine Or.inl ⟨weight, hnormal, fun r hw => ?_⟩
    rcases hweight r hw with ho' | ⟨hu', hgroup⟩
    · exact ⟨hkeep r (Or.inl ho'), Or.inl ho'.1⟩
    · exact ⟨husedTight r hu', Or.inr hgroup⟩
  · have hsupport : (input row).SupportedOn U := by
      intro i hi
      obtain ⟨hu', hg⟩ := hchosen i hi
      exact ⟨chosen i, husedTight _ hu', hg⟩
    refine Or.inr ⟨row, ⟨hsupport, htight⟩, fun i => chosen i.val, ?_, ?_⟩
    · rw [hnormal]
      congr 1
      symm
      refine sum_of_zero_outside U (fun i => (input row).coefficients i • normal (chosen i)) ?_
      intro i hi
      have hz : (input row).coefficients i = 0 :=
        le_antisymm (le_of_not_gt (fun h => hi (hsupport i h))) ((input row).nonneg_coefficients i)
      simp [hz]
    · intro i hi
      obtain ⟨hu', hg⟩ := hchosen i.val (lt_of_le_of_ne ((input row).nonneg_coefficients i.val) hi.symm)
      exact ⟨husedTight _ hu', hg⟩

end HirschJournal.FixedNormals
