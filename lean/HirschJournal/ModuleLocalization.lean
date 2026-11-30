import HirschJournal.NativeStates
import HirschJournal.ExpansionRows
import Mathlib.Order.Filter.Finite

/-!
# Installing one scheduler height across several blocks

This is the affine-row localization of §4.4. The sum of positive-part
hinges supplies an affine continuation for each block and a strictly
positive separation outside it. A small quadratic supplies local tangents.
One finite choice of the large multiplier makes all foreign rows strict.
-/

noncomputable section

open Set Filter AffineMap
open scoped BigOperators Topology

namespace HirschJournal.Scheduler.Localization

/-- The piecewise affine part of the shift. -/
def hingeSum (knots : Finset ℝ) (x : ℝ) : ℝ := ∑ b ∈ knots, max (x - b) 0

/-- The affine continuation of the hinge sum from a block containing the anchor. -/
def continuation (knots : Finset ℝ) (anchor : ℝ) : ℝ →ᵃ[ℝ] ℝ :=
  ∑ b ∈ knots.filter (· < anchor), (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ b)

theorem continuation_apply (knots : Finset ℝ) (anchor x : ℝ) :
    continuation knots anchor x = ∑ b ∈ knots, if b < anchor then x - b else 0 := by
  classical
  rw [← Finset.sum_filter]
  unfold continuation
  induction (knots.filter (· < anchor)) using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    change (x - b) + (∑ b ∈ s, (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ b)) x =
      (x - b) + ∑ a ∈ s, (x - a)
    rw [ih]

theorem continuation_le (knots : Finset ℝ) (anchor x : ℝ) :
    continuation knots anchor x ≤ hingeSum knots x := by
  rw [continuation_apply]
  apply Finset.sum_le_sum
  intro b _
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- If all knots put the probe on the same side as the anchor, the affine
continuation attains the shift. -/
theorem continuation_eq {knots : Finset ℝ} {anchor x : ℝ}
    (hside : ∀ b ∈ knots, b < anchor ↔ b < x) :
    continuation knots anchor x = hingeSum knots x := by
  rw [continuation_apply]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases h : b < anchor
  · simp [h, max_eq_left (sub_nonneg.mpr ((hside b hb).mp h).le)]
  · simp [h, max_eq_right (sub_nonpos.mpr (le_of_not_gt (fun hx => h ((hside b hb).mpr hx))))]

/-- A separating knot gives a strict positive shift gap. -/
theorem continuation_lt {knots : Finset ℝ} {anchor x : ℝ}
    (hsep : ∃ b ∈ knots, (b < anchor ∧ x < b) ∨ (anchor ≤ b ∧ b < x)) :
    continuation knots anchor x < hingeSum knots x := by
  rw [continuation_apply]
  apply Finset.sum_lt_sum
  · intro b _
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  obtain ⟨b, hmem, hab | hba⟩ := hsep
  · refine ⟨b, hmem, ?_⟩
    simp [hab.1, max_eq_right (sub_nonpos.mpr hab.2.le), sub_neg.mpr hab.2]
  · refine ⟨b, hmem, ?_⟩
    simp [not_lt_of_ge hba.1, max_eq_left (sub_nonneg.mpr hba.2.le), sub_pos.mpr hba.2]

/-- The tangent to R(x)=κx² at a probe. -/
def tangent (κ probe : ℝ) : ℝ →ᵃ[ℝ] ℝ :=
  (2 * κ * probe) • AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (κ * probe ^ 2)

theorem quadratic_sub_tangent (κ probe x : ℝ) :
    κ * x ^ 2 - tangent κ probe x = κ * (x - probe) ^ 2 := by
  simp [tangent]
  ring

theorem tangent_le {κ probe x : ℝ} (hκ : 0 ≤ κ) :
    tangent κ probe x ≤ κ * x ^ 2 := by
  rw [← sub_nonneg, quadratic_sub_tangent]
  exact mul_nonneg hκ (sq_nonneg _)

@[simp] theorem tangent_probe (κ probe : ℝ) :
    tangent κ probe probe = κ * probe ^ 2 := by
  have h : κ * probe ^ 2 - tangent κ probe probe = 0 := by
    simpa using quadratic_sub_tangent κ probe probe
  exact (sub_eq_zero.mp h).symm

/-- The total installed shift at the given height. -/
def shift (knots : Finset ℝ) (M κ x : ℝ) : ℝ := M * hingeSum knots x + κ * x ^ 2

/-- The affine right-hand side installed from one probe. -/
def row (knots : Finset ℝ) (M κ c anchor probe : ℝ) (localBound : ℝ →ᵃ[ℝ] ℝ) : ℝ →ᵃ[ℝ] ℝ :=
  localBound + c • (M • continuation knots anchor + tangent κ probe)

/-- The translated bound has exactly the intended value at its own probe. -/
theorem row_at_probe (knots : Finset ℝ) (M κ c anchor probe : ℝ)
    (localBound : ℝ →ᵃ[ℝ] ℝ)
    (hside : ∀ b ∈ knots, b < anchor ↔ b < probe) :
    row knots M κ c anchor probe localBound probe =
      localBound probe + c * shift knots M κ probe := by
  simp [row, shift, continuation_eq hside, mul_add]

/-- At another probe in its block an installed bound is redundant by
the assumed lower support of the required local bound. -/
theorem row_le_of_inside {knots : Finset ℝ} {M κ c anchor probe x rhs : ℝ}
    (localBound : ℝ →ᵃ[ℝ] ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hside : ∀ b ∈ knots, b < anchor ↔ b < x) (hlocal : localBound x ≤ rhs) :
    row knots M κ c anchor probe localBound x ≤ rhs + c * shift knots M κ x := by
  have he := mul_le_mul_of_nonneg_left (tangent_le (probe := probe) (x := x) hκ) hc
  simp [row, shift, continuation_eq hside]
  linarith

/-- At a foreign probe, after removing the actual shift, the translated
bound is smaller by at least c M times the hinge gap. -/
theorem row_sub_shift_le {knots : Finset ℝ} {M κ c anchor probe x : ℝ}
    (localBound : ℝ →ᵃ[ℝ] ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) :
    row knots M κ c anchor probe localBound x - c * shift knots M κ x ≤
      localBound x - c * M * (hingeSum knots x - continuation knots anchor x) := by
  have he := mul_le_mul_of_nonneg_left (tangent_le (probe := probe) (x := x) hκ) hc
  simp [row, shift]
  linarith

/-- A single M makes every foreign installed row strictly weaker than its
known local lower bound. The bound supplied for each foreign probe is
independent of M, as in §4.4. -/
theorem choose_multiplier {Rows Probes : Type} [Finite Rows] [Finite Probes]
    (knots : Finset ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (gain anchor madeAt : Rows → ℝ) (x : Probes → ℝ)
    (localBound : Rows → ℝ →ᵃ[ℝ] ℝ) (lower : Rows → Probes → ℝ)
    (foreign : Rows → Probes → Prop)
    (gainPos : ∀ r, 0 < gain r)
    (separate : ∀ r p, foreign r p →
      ∃ b ∈ knots, (b < anchor r ∧ x p < b) ∨ (anchor r ≤ b ∧ b < x p)) :
    ∃ M₀ > 0, ∀ M ≥ M₀, ∀ r p, foreign r p →
      row knots M κ (gain r) (anchor r) (madeAt r) (localBound r) (x p) <
        lower r p + gain r * shift knots M κ (x p) := by
  classical
  have he : ∀ᶠ M : ℝ in atTop, ∀ r p, foreign r p →
      row knots M κ (gain r) (anchor r) (madeAt r) (localBound r) (x p) <
        lower r p + gain r * shift knots M κ (x p) := by
    apply Filter.eventually_all.mpr
    intro r
    apply Filter.eventually_all.mpr
    intro p
    by_cases hp : foreign r p
    · let gap := hingeSum knots (x p) - continuation knots (anchor r) (x p)
      have hgap : 0 < gap := sub_pos.mpr (continuation_lt (separate r p hp))
      have hc : 0 < gain r * gap := mul_pos (gainPos r) hgap
      filter_upwards [eventually_gt_atTop ((localBound r (x p) - lower r p) / (gain r * gap))]
        with M hM _
      have hprod := (div_lt_iff₀ hc).mp hM
      have hle := row_sub_shift_le (knots := knots) (M := M) (anchor := anchor r) (probe := madeAt r)
        (x := x p) (localBound r) hκ (gainPos r).le
      change row knots M κ (gain r) (anchor r) (madeAt r) (localBound r) (x p) -
        gain r * shift knots M κ (x p) ≤ localBound r (x p) - gain r * M * gap at hle
      rw [show gain r * M * gap = M * (gain r * gap) by ring] at hle
      linarith
    · exact Filter.Eventually.of_forall fun _ h => False.elim (hp h)
  obtain ⟨M, hM⟩ := eventually_atTop.mp he
  exact ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _),
    fun M' hM' => hM M' ((le_max_left _ _).trans hM')⟩

/-- An ordered finite family of closed block intervals. -/
structure Blocks (n : ℕ) where
  lower : Fin n → ℝ
  upper : Fin n → ℝ
  valid : ∀ i, lower i ≤ upper i
  separated : ∀ {i j}, i < j → upper i < lower j

namespace Blocks

variable {n : ℕ} (blocks : Blocks n)

abbrev Gap (n : ℕ) := {i : Fin n // i.val + 1 < n}

def cut (j : Gap n) : ℝ :=
  (blocks.upper j.val + blocks.lower ⟨j.val.val + 1, j.property⟩) / 2

/-- There is one knot in every consecutive block gap. -/
def knots : Finset ℝ := by
  classical
  exact Finset.univ.image blocks.cut

private theorem cut_bounds (j : Gap n) :
    blocks.upper j.val < blocks.cut j ∧
      blocks.cut j < blocks.lower ⟨j.val.val + 1, j.property⟩ := by
  have h := blocks.separated (i := j.val)
    (j := ⟨j.val.val + 1, j.property⟩) (by change j.val.val < j.val.val + 1; omega)
  unfold cut
  constructor <;> linarith

private theorem lower_mono {i j : Fin n} (h : i ≤ j) :
    blocks.lower i ≤ blocks.lower j := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact (blocks.valid i).trans (blocks.separated h).le
  · rfl

private theorem upper_mono {i j : Fin n} (h : i ≤ j) :
    blocks.upper i ≤ blocks.upper j := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact (blocks.separated h).le.trans (blocks.valid j)
  · rfl

theorem same_side {i : Fin n} {anchor x : ℝ}
    (ha : anchor ∈ Icc (blocks.lower i) (blocks.upper i))
    (hx : x ∈ Icc (blocks.lower i) (blocks.upper i)) :
    ∀ b ∈ blocks.knots, b < anchor ↔ b < x := by
  classical
  intro b hb
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hl, hr⟩ := blocks.cut_bounds j
  by_cases h : i ≤ j.val
  · have hh := (blocks.upper_mono h).trans_lt hl
    exact iff_of_false (not_lt_of_ge (ha.2.trans hh.le)) (not_lt_of_ge (hx.2.trans hh.le))
  · have hnext : (⟨j.val.val + 1, j.property⟩ : Fin n) ≤ i := by
      have he := lt_of_not_ge h
      change j.val.val < i.val at he
      change j.val.val + 1 ≤ i.val
      omega
    have hh := hr.trans_le (blocks.lower_mono hnext)
    exact iff_of_true (hh.trans_le ha.1) (hh.trans_le hx.1)

theorem foreign_gap {i j : Fin n} (different : i ≠ j) {anchor x : ℝ}
    (ha : anchor ∈ Icc (blocks.lower i) (blocks.upper i))
    (hx : x ∈ Icc (blocks.lower j) (blocks.upper j)) :
    ∃ b ∈ blocks.knots, (b < anchor ∧ x < b) ∨ (anchor ≤ b ∧ b < x) := by
  classical
  have between {i j : Fin n} (h : i < j) :
      ∃ b ∈ blocks.knots, blocks.upper i < b ∧ b < blocks.lower j := by
    change i.val < j.val at h
    let iGap : Gap n := ⟨i, by omega⟩
    obtain ⟨hl, hr⟩ := blocks.cut_bounds iGap
    have hnext : (⟨i.val + 1, iGap.property⟩ : Fin n) ≤ j := by
      change i.val + 1 ≤ j.val
      omega
    exact ⟨blocks.cut iGap, Finset.mem_image.mpr ⟨iGap, Finset.mem_univ _, rfl⟩,
      hl, hr.trans_le (blocks.lower_mono hnext)⟩
  rcases lt_or_gt_of_ne different with h | h
  · obtain ⟨b, hb, hi, hj⟩ := between h
    exact ⟨b, hb, Or.inr ⟨ha.2.trans hi.le, hj.trans_le hx.1⟩⟩
  · obtain ⟨b, hb, hj, hi⟩ := between h
    exact ⟨b, hb, Or.inl ⟨hi.trans_le ha.1, hx.2.trans_lt hj⟩⟩

end Blocks

/-- Move a strict lower support of a positive signal minimum down to
value one at its own probe. -/
def unitSupport (support : ℝ →ᵃ[ℝ] ℝ) (atProbe : ℝ) : ℝ →ᵃ[ℝ] ℝ :=
  support - AffineMap.const ℝ ℝ (support atProbe - 1)

@[simp] theorem unitSupport_at_probe (support : ℝ →ᵃ[ℝ] ℝ) (atProbe : ℝ) :
    unitSupport support atProbe atProbe = 1 := by
  simp [unitSupport]

theorem unitSupport_lt_other (support : ℝ →ᵃ[ℝ] ℝ) {atProbe x minimum : ℝ}
    (hprobe : 1 ≤ support atProbe) (hother : support x < minimum) :
    unitSupport support atProbe x < minimum := by
  simp [unitSupport]
  linarith

/-- The affine signal row at its own probe has the intended bound
A + g times the sum of its coefficients. -/
def signalBound (A offset : ℝ) (support : ℝ →ᵃ[ℝ] ℝ) : ℝ →ᵃ[ℝ] ℝ :=
  A • support + AffineMap.const ℝ ℝ offset

@[simp] theorem signalBound_at_probe (A offset : ℝ) (support : ℝ →ᵃ[ℝ] ℝ) (probe : ℝ) :
    signalBound A offset (unitSupport support probe) probe = A + offset := by
  simp [signalBound]

/-- A common A makes every local signal row strict at every other probe
in its block, from the exact signal lower bound A m at that probe. -/
theorem choose_signal_level {Rows Probes : Type} [Finite Rows] [Finite Probes]
    (x : Probes → ℝ) (offset : Rows → ℝ)
    (support : Rows → ℝ →ᵃ[ℝ] ℝ) (minimum : Rows → Probes → ℝ)
    (other : Rows → Probes → Prop)
    (hgap : ∀ r p, other r p → support r (x p) < minimum r p) :
    ∃ A₀ ≥ 1, ∀ A ≥ A₀, ∀ r p, other r p →
      signalBound A (offset r) (support r) (x p) < A * minimum r p := by
  classical
  have he : ∀ᶠ A : ℝ in atTop, ∀ r p, other r p →
      signalBound A (offset r) (support r) (x p) < A * minimum r p := by
    apply Filter.eventually_all.mpr
    intro r
    apply Filter.eventually_all.mpr
    intro p
    by_cases hp : other r p
    · let gap := minimum r p - support r (x p)
      have hg : 0 < gap := sub_pos.mpr (hgap r p hp)
      filter_upwards [eventually_gt_atTop (offset r / gap)] with A hA _
      have hh := (div_lt_iff₀ hg).mp hA
      dsimp [gap] at hh
      simp [signalBound]
      linarith
    · exact Filter.Eventually.of_forall fun _ h => False.elim (hp h)
  obtain ⟨A, hA⟩ := eventually_atTop.mp he
  exact ⟨max A 1, le_max_right _ _, fun A' hA' => hA A' ((le_max_left _ _).trans hA')⟩

/-- An ordinary bound formed from a convex shifted hinge and a bounded
sample perturbation has an explicit affine lower support. The same
formula applies with an empty hinge family for the price and F links. -/
def sampledSupport (knots : Finset ℝ) (M κ gain anchor probe perturb : ℝ) :
    ℝ →ᵃ[ℝ] ℝ :=
  gain • (M • continuation knots anchor + tangent κ probe) + AffineMap.const ℝ ℝ perturb

theorem sampledSupport_at_probe {knots : Finset ℝ} {M κ gain anchor probe perturb : ℝ}
    (same : ∀ b ∈ knots, b < anchor ↔ b < probe) :
    sampledSupport knots M κ gain anchor probe perturb probe =
      gain * shift knots M κ probe + perturb := by
  simp [sampledSupport, shift, continuation_eq same, mul_add]

theorem sampledSupport_le {knots : Finset ℝ}
    {M κ gain anchor probe x firstPerturb nextPerturb : ℝ}
    (hM : 0 ≤ M) (hg : 0 ≤ gain)
    (smallPerturbation : firstPerturb - nextPerturb ≤ gain * (κ * (x - probe) ^ 2)) :
    sampledSupport knots M κ gain anchor probe firstPerturb x ≤
      gain * shift knots M κ x + nextPerturb := by
  have hhinge := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (continuation_le knots anchor x) hM) hg
  have ht := quadratic_sub_tangent κ probe x
  have h := congrArg (fun y => gain * y) ht
  simp [sampledSupport, shift]
  linarith

/-- A finite injective family of probe positions allows a uniformly large
quadratic, so bounded color indicators preserve the affine lower supports. -/
theorem choose_curvature {Probes : Type} [Finite Probes] (x : Probes → ℝ)
    (injective : Function.Injective x) (error : ℝ) :
    ∃ κ > 0, ∀ p q, p ≠ q → error ≤ κ * (x q - x p) ^ 2 := by
  classical
  have he : ∀ᶠ κ : ℝ in atTop, ∀ p q, p ≠ q → error ≤ κ * (x q - x p) ^ 2 := by
    apply Filter.eventually_all.mpr
    intro p
    apply Filter.eventually_all.mpr
    intro q
    by_cases hp : p ≠ q
    · have ht : 0 < (x q - x p) ^ 2 := sq_pos_of_ne_zero
        (sub_ne_zero.mpr (fun h => hp (injective h).symm))
      filter_upwards [eventually_ge_atTop (error / (x q - x p) ^ 2)] with κ hκ _
      exact (div_le_iff₀ ht).mp hκ
    · exact Filter.Eventually.of_forall fun _ h => False.elim (hp h)
  obtain ⟨κ, hκ⟩ := eventually_atTop.mp he
  exact ⟨max κ 1, zero_lt_one.trans_le (le_max_right _ _), hκ _ (le_max_left _ _)⟩

/-- For a fixed positive quadratic, a small positive coefficient of
the bounded color perturbation leaves a strict support at every probe. -/
theorem choose_small_perturbation {Probes : Type} [Finite Probes] (x : Probes → ℝ)
    (injective : Function.Injective x) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ lam₀ > 0, lam₀ < δ / 4 ∧ ∀ p q, p ≠ q → 4 * lam₀ ≤ κ * (x q - x p) ^ 2 / 2 := by
  classical
  let bound (pair : Probes × Probes) :=
    if pair.1 = pair.2 then δ / 8 else κ * (x pair.2 - x pair.1) ^ 2 / 8
  have hpos (pair : Probes × Probes) : 0 < bound pair := by
    by_cases he : pair.1 = pair.2
    · simp [bound, he, hδ]
    · have hs : 0 < (x pair.2 - x pair.1) ^ 2 := sq_pos_of_ne_zero
        (sub_ne_zero.mpr (fun h => he (injective h).symm))
      simp [bound, he]
      positivity
  by_cases hempty : (Set.univ : Set (Probes × Probes)).Nonempty
  · obtain ⟨pair, _, hmin⟩ := Set.exists_min_image Set.univ bound (Set.toFinite _) hempty
    refine ⟨min (δ / 8) (bound pair), lt_min (by positivity) (hpos pair), ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (by linarith)
    · intro p q hpq
      have hm := (min_le_right (δ / 8) (bound pair)).trans (hmin (p,q) (mem_univ _))
      have hb : bound (p,q) = κ * (x q - x p) ^ 2 / 8 := by simp [bound, hpq]
      rw [hb] at hm
      linarith
  · refine ⟨δ / 8, by positivity, by linarith, ?_⟩
    intro p q _
    exact False.elim (hempty ⟨(p,q), mem_univ _⟩)

end HirschJournal.Scheduler.Localization
