import HirschJournal.ModuleLocalization
import HirschJournal.ModuleRows

/-!
# Explicit affine supports of the scheduler's ordinary demands

These are the rows at one positive height, in coordinates where the
descendants have already been installed and the current module has
not yet received its own shift. The output offset in a Y floor or pair
has been accounted for by the child shift.
-/

noncomputable section

open Set AffineMap
open scoped BigOperators

namespace HirschJournal.Scheduler.Localization

/-- Data kept fixed on one block. Its probe colors may vary. -/
structure OrdinaryData (L C K T : Type) where
  ε : ℝ
  lambda : ℝ
  δ : ℝ
  K₀ : ℝ
  g₀ : ℝ
  gCurvature : ℝ
  childKnots : Finset ℝ
  childMultiplier : ℝ
  childCurvature : ℝ
  testWeight : T → L → ℝ
  testShift : T → ℝ →ᵃ[ℝ] ℝ
  fRaise : L → C → ℝ
  gRaise : L → C → ℝ
  yRaise : K → C → ℝ

namespace OrdinaryData

variable {L C K T : Type} [Fintype L] (d : OrdinaryData L C K T)

def eta : ℝ := d.ε * d.lambda / 4

def mu : ℝ := (d.K₀ + 1) * d.ε

def baseline (x : ℝ) : ℝ := d.g₀ - d.gCurvature * x ^ 2

def childShift (x : ℝ) : ℝ := shift d.childKnots d.childMultiplier d.childCurvature x

def indicator (probe c : C) : ℝ := by
  classical
  exact if c = probe then 1 else 0

/-- The physical local bound after correcting for lower-height shifts. -/
def sample (x : ℝ) (probe : C) : Row L C K T Empty Empty → ℝ
  | .wFloor _ => 0
  | .pFloor _ => -d.K₀ * d.ε
  | .pLink _ => -d.baseline x - 3 * d.mu
  | .fLink _ c => -d.baseline x - indicator probe c
  | .gLink _ c => d.ε * d.childShift x / 2 + d.ε * d.lambda * (1 - 2 * indicator probe c)
  | .fFloor i c => d.fRaise i c
  | .gFloor i c => d.gRaise i c
  | .yFloor k c => d.yRaise k c
  | .fPair _ _ | .gPair _ _ | .yPair _ _ => d.eta
  | .price t => -d.ε * ∑ i, d.testWeight t i * (d.testShift t x + d.δ)
  | .signal t | .child t => t.elim

/-- The support authored at this probe. For a G link, use a continuation
of the child shift from the block containing the authoring probe. -/
def ordinarySupport (author anchor : ℝ) (probe : C) :
    Row L C K T Empty Empty → ℝ →ᵃ[ℝ] ℝ
  | .pLink _ => tangent d.gCurvature author + AffineMap.const ℝ ℝ (-d.g₀ - 3 * d.mu)
  | .fLink _ c => tangent d.gCurvature author + AffineMap.const ℝ ℝ (-d.g₀ - indicator probe c)
  | .gLink _ c => sampledSupport d.childKnots d.childMultiplier d.childCurvature
      (d.ε / 2) anchor author (d.ε * d.lambda * (1 - 2 * indicator probe c))
  | .price t => (-d.ε * ∑ i, d.testWeight t i) •
      (d.testShift t + AffineMap.const ℝ ℝ d.δ)
  | row => AffineMap.const ℝ ℝ (d.sample author probe row)

private theorem price_support_apply (t : T) (x : ℝ) :
    ((-d.ε * ∑ i, d.testWeight t i) •
      (d.testShift t + AffineMap.const ℝ ℝ d.δ)) x =
      -d.ε * ∑ i, d.testWeight t i * (d.testShift t x + d.δ) := by
  simp [Finset.sum_mul, mul_assoc, mul_add, Finset.sum_add_distrib]

/-- The affine row hits the exact local demand at its originating probe. -/
theorem exact_at_author (author anchor : ℝ) (probe : C) (row : Row L C K T Empty Empty)
    (same : ∀ b ∈ d.childKnots, b < anchor ↔ b < author) :
    d.ordinarySupport author anchor probe row author = d.sample author probe row := by
  cases row <;> try rfl
  case pLink i => simp [ordinarySupport, sample, baseline]; ring
  case fLink i c => simp [ordinarySupport, sample, baseline]; ring
  case gLink i c =>
    change sampledSupport d.childKnots d.childMultiplier d.childCurvature (d.ε / 2)
      anchor author (d.ε * d.lambda * (1 - 2 * indicator probe c)) author = _
    rw [sampledSupport_at_probe same]
    simp [sample, childShift]
    ring
  case price t => exact d.price_support_apply t author

private theorem indicator_bounds (probe c : C) :
    0 ≤ indicator probe c ∧ indicator probe c ≤ 1 := by
  unfold indicator
  split <;> norm_num

/-- At every probe in the block the native ordinary demand dominates
this affine support. The scale assumptions are exactly the sample gaps
obtained by choosing the baseline curvature and child perturbation. -/
theorem support_below_samples (author x anchor : ℝ) (first probe : C)
    (eps : 0 ≤ d.ε) (lambda : 0 ≤ d.lambda)
    (baselineGap : 1 ≤ d.gCurvature * (x - author) ^ 2)
    (childGap : 4 * d.lambda ≤ d.childCurvature * (x - author) ^ 2 / 2)
    (childMultiplierNonneg : 0 ≤ d.childMultiplier)
    (row : Row L C K T Empty Empty) :
    d.ordinarySupport author anchor first row x ≤ d.sample x probe row := by
  cases row <;> try exact le_rfl
  case pLink i =>
    have h := quadratic_sub_tangent d.gCurvature author x
    simp [ordinarySupport, sample, baseline]
    linarith
  case fLink i c =>
    have ha := (indicator_bounds first c).1
    have hb := (indicator_bounds probe c).2
    have h := quadratic_sub_tangent d.gCurvature author x
    simp [ordinarySupport, sample, baseline]
    linarith
  case gLink i c =>
    let perturb (q : C) := d.ε * d.lambda * (1 - 2 * indicator q c)
    have hDiff : perturb first - perturb probe ≤ d.ε / 2 * (d.childCurvature * (x - author)^2) := by
      have hc : 2 * d.lambda * (indicator probe c - indicator first c) ≤ 2 * d.lambda := by
        have ht : indicator probe c - indicator first c ≤ 1 := by
          linarith [(indicator_bounds probe c).2, (indicator_bounds first c).1]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num) lambda)
      have he := mul_le_mul_of_nonneg_left hc eps
      have hf := mul_le_mul_of_nonneg_left childGap eps
      unfold perturb
      nlinarith only [he, hf, mul_nonneg eps lambda]
    have he := sampledSupport_le (knots := d.childKnots) (M := d.childMultiplier)
      (anchor := anchor) childMultiplierNonneg (by positivity : 0 ≤ d.ε / 2) hDiff
    change sampledSupport d.childKnots d.childMultiplier d.childCurvature (d.ε / 2)
        anchor author (perturb first) x ≤ _
    unfold sample childShift
    convert he using 1
    unfold perturb
    ring
  case price t =>
    exact (d.price_support_apply t x).le

/-- The ordinary labels in the full native row type. -/
def liftRow {S B : Type} : Row L C K T Empty Empty → Row L C K T S B
  | .wFloor i => .wFloor i
  | .pFloor i => .pFloor i
  | .pLink i => .pLink i
  | .fLink i c => .fLink i c
  | .gLink i c => .gLink i c
  | .fFloor i c => .fFloor i c
  | .gFloor i c => .gFloor i c
  | .yFloor k c => .yFloor k c
  | .fPair i p => .fPair i p
  | .gPair i p => .gPair i p
  | .yPair k p => .yPair k p
  | .price t => .price t
  | .signal t | .child t => t.elim

/-- Precisely which scalar and test data must agree within a block. -/
structure Matches {D S B : Type} (data : ModuleData L C D K T S B) (time : ℝ) (probe : C) : Prop where
  eps : data.ε = d.ε
  lambda : data.lambda = d.lambda
  δ : data.δ = d.δ
  K₀ : data.K₀ = d.K₀
  baseline : data.baseline = d.baseline time
  childShift : data.childShift = d.childShift time
  color : data.probeColor = probe
  testWeight : data.testWeight = d.testWeight
  testShift : ∀ t, data.testShift t = d.testShift t time
  fRaise : data.fRaise = d.fRaise
  gRaise : data.gRaise = d.gRaise
  yRaise : data.yRaise = d.yRaise

/-- The lower-height contribution to a local ordinary row's normal.
The two exceptional row kinds see the affine offset of a child class. -/
def childContribution {D S B : Type} (data : ModuleData L C D K T S B) :
    Row L C K T Empty Empty → ℝ
  | .yFloor k c => data.yOffset k c
  | .yPair k p => data.yOffset k p.val.1 + data.yOffset k p.val.2
  | _ => 0

/-- The sample is the actual native ordinary bound plus precisely
the contribution of the already translated lower levels. -/
theorem sample_eq_native {D S B : Type} (data : ModuleData L C D K T S B)
    (time : ℝ) (probe : C) (agree : d.Matches data time probe)
    (row : Row L C K T Empty Empty) :
    d.sample time probe row =
      data.bound (liftRow row) + childContribution data row := by
  classical
  cases row <;> try exact (nomatch ‹Empty›)
  all_goals simp [sample, liftRow, childContribution, ModuleData.bound, ModuleData.eta,
    ModuleData.mu, ModuleData.o, indicator, eta, mu, agree.eps, agree.lambda, agree.δ, agree.K₀,
    agree.baseline, agree.childShift, agree.color, agree.testWeight, agree.testShift,
    agree.fRaise, agree.gRaise, agree.yRaise]

/-- A lower-height translation sees no direct coordinate of the current
module. Its contributions to the Y rows are exactly the output offsets. -/
theorem lower_height_normal {D S B : Type} (data : ModuleData L C D K T S B)
    (v : Space L C D) (hw : ∀ i, v (wCoord i) = 0) (hp : ∀ i, v (pCoord i) = 0)
    (hf : ∀ i c, v (fCoord i c) = 0) (hg : ∀ i c, v (gCoord i c) = 0)
    (hy : ∀ k c, data.propagated k c v = data.yOffset k c)
    (row : Row L C K T Empty Empty) :
    data.normal (liftRow row) v = childContribution data row := by
  cases row <;> try exact (nomatch ‹Empty›)
  all_goals simp [liftRow, ModuleData.normal, childContribution, W, P, F, G, hw, hp, hf, hg, hy,
    LinearMap.sum_apply]

/-- At the authoring probe the installed local affine support gives the
original native row after exactly the previously accumulated shift. -/
theorem author_matches_native {D S B : Type} (data : ModuleData L C D K T S B)
    (time anchor : ℝ) (probe : C) (agree : d.Matches data time probe)
    (same : ∀ b ∈ d.childKnots, b < anchor ↔ b < time)
    (shift : Space L C D) (hw : ∀ i, shift (wCoord i) = 0) (hp : ∀ i, shift (pCoord i) = 0)
    (hf : ∀ i c, shift (fCoord i c) = 0) (hg : ∀ i c, shift (gCoord i c) = 0)
    (hy : ∀ k c, data.propagated k c shift = data.yOffset k c)
    (row : Row L C K T Empty Empty) :
    d.ordinarySupport time anchor probe row time =
      data.bound (liftRow row) + data.normal (liftRow row) shift := by
  rw [d.exact_at_author time anchor probe row same, d.sample_eq_native data time probe agree,
    lower_height_normal data shift hw hp hf hg hy row]

end OrdinaryData

end HirschJournal.Scheduler.Localization
