import HirschJournal.ModuleChild

/-!
# The color gap and height-zero service

At height zero the two affine arms give the ordinary lower bound. At
positive height the constant pair inequalities at the root are ordinary
rows, so the two-color gap continues to hold after the red rows are
removed, as required in §3 and §4.4.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler

theorem leaf_pair_gap {time probe₁ probe₂ slope value₁ value₂ : ℝ}
    (hslope : 0 ≤ slope) (hsep : 3 < slope * |probe₁ - probe₂|)
    (h₁ : slope * |time - probe₁| - 1 ≤ value₁)
    (h₂ : slope * |time - probe₂| - 1 ≤ value₂) :
    1 < value₁ + value₂ := by
  have htriangle : |probe₁ - probe₂| ≤ |time - probe₁| + |time - probe₂| := by
    calc
      |probe₁ - probe₂| = |(probe₁ - time) + (time - probe₂)| := by congr 1; ring
      _ ≤ |probe₁ - time| + |time - probe₂| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm probe₁ time]
  have h := mul_le_mul_of_nonneg_left htriangle hslope
  linarith only [h, hsep, h₁, h₂]

/-- §4.3, height zero. At the probe, the ordinary floor of the retained
probed coordinate is strictly below its raised red floor. If the red
floor were also strict, this coordinate could move in both directions. -/
theorem leaf_output_tight {Color : Type} {U : Set Color}
    {probe : Color} {ordinary raise point : Color → ℝ}
    (present : probe ∈ U) (hnonneg : 0 ≤ raise probe)
    (hordinary : ordinary probe = -1)
    (feasible : ∀ c ∈ U, max (ordinary c) (raise c) ≤ point c)
    (vertex : point ∈ ({p : Color → ℝ | (∀ c ∈ U, max (ordinary c) (raise c) ≤ p c) ∧
      (∀ c ∉ U, p c = point c)}).extremePoints ℝ) :
    point probe = raise probe := by
  classical
  have hlo : raise probe ≤ point probe := (le_max_right _ _).trans (feasible probe present)
  refine le_antisymm ?_ hlo
  by_contra! h
  let r := (point probe - raise probe) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let d : Color → ℝ := fun c => if c = probe then r else 0
  have his : point ∈ openSegment ℝ (point - d) (point + d) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext c
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hbound : max (ordinary probe) (raise probe) = raise probe := by
    rw [max_eq_right]
    linarith
  have hminus : point - d ∈ {p : Color → ℝ | (∀ c ∈ U, max (ordinary c) (raise c) ≤ p c) ∧
      (∀ c ∉ U, p c = point c)} := by
    constructor
    · intro c hc
      change max (ordinary c) (raise c) ≤ point c - d c
      by_cases he : c = probe
      · subst c
        simp [hbound, d, r]
        linarith
      · simpa [d, he] using feasible c hc
    · intro c hc
      have he : c ≠ probe := fun h => hc (h.symm ▸ present)
      simp [d, he]
  have hplus : point + d ∈ {p : Color → ℝ | (∀ c ∈ U, max (ordinary c) (raise c) ≤ p c) ∧
      (∀ c ∉ U, p c = point c)} := by
    constructor
    · intro c hc
      exact (feasible c hc).trans (le_add_of_nonneg_right (by dsimp [d]; split <;> positivity))
    · intro c hc
      have he : c ≠ probe := fun h => hc (h.symm ▸ present)
      simp [d, he]
  have he := congrFun (vertex.2 hminus hplus his) probe
  simp [d] at he
  linarith

namespace ModuleData

variable {L C D K T S B : Type} [Fintype L] (data : ModuleData L C D K T S B)

/-- The ordinary pair rows alone supply all positive-height root color gaps. -/
theorem root_pair_gaps {point : Space L C D}
    (fPair : ∀ i p, data.bound (.fPair i p) ≤ data.normal (.fPair i p) point)
    (gPair : ∀ i p, data.bound (.gPair i p) ≤ data.normal (.gPair i p) point)
    (yPair : ∀ k p, data.bound (.yPair k p) ≤ data.normal (.yPair k p) point) :
    (∀ i (p : ColorPair C), data.eta ≤ F i p.val.1 point + F i p.val.2 point) ∧
    (∀ i (p : ColorPair C), data.eta ≤ G i p.val.1 point + G i p.val.2 point) ∧
    (∀ k (p : ColorPair C), data.eta ≤ data.Y point k p.val.1 + data.Y point k p.val.2) := by
  refine ⟨fPair, gPair, fun k p => ?_⟩
  have h := yPair k p
  change data.eta - data.yOffset k p.val.1 - data.yOffset k p.val.2 ≤
    data.propagated k p.val.1 point + data.propagated k p.val.2 point at h
  unfold Y
  linarith

end ModuleData

/-- Two outputs in one class cannot both have small raised slack. -/
theorem one_small_slack_per_class {gap raise₁ raise₂ slackLimit output₁ output₂ : ℝ}
    (pair : gap ≤ output₁ + output₂)
    (small : raise₁ + raise₂ + 2 * slackLimit < gap) :
    ¬(output₁ - raise₁ ≤ slackLimit ∧ output₂ - raise₂ ≤ slackLimit) := by
  rintro ⟨h₁, h₂⟩
  linarith

end HirschJournal.Scheduler
