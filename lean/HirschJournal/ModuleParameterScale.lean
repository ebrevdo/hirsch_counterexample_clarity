import HirschJournal.ModuleNumerics
import HirschJournal.ModuleAssembly
import HirschJournal.NativeOrderedStates

/-!
# Choosing the small positive scheduler scale at a numerical probe (§§4–5)

The signal coefficient body and the normalized star tests are those
built from the ordered-grid states. For fixed baseline, child shift and
tolerance, the small-scale conditions are satisfied on one positive
interval and can be imposed simultaneously at finitely many probes.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler.Numerics

open NativeStates

variable {Site Index C : Type} [Fintype Site] [Fintype Index]
variable {r alphabet : ℕ} (code : SiteCode Site r alphabet)

/-- The test weights are chosen before the small multiplier and are
shared by the probes using the same tolerance and price upper bound. -/
structure StarWeights (δ upper : ℝ) where
  weight : ℝ
  positive : 0 < weight
  choose : ∀ price : Position r → ℝ, (∀ p, price p ≤ upper) →
    (∀ test : Star r, test.normalizedPrice weight price ≤ 0) →
    ∃ p, price p ≤ 0 ∧ (price p < -(δ/2) →
      ∀ test : Star r, p ∈ test.support → test.normalizedPrice weight price < 0)

def starWeights (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ) (upper : ℝ) :
    StarWeights (r := r) δ upper := by
  have h := exists_star_weights hr upper (δ/2) (by positivity)
  exact ⟨Classical.choose h,(Classical.choose_spec h).1,(Classical.choose_spec h).2⟩

abbrev SignalTests (states : Finset (Label Index r alphabet → ℝ)) :=
  ↥((Signal.testBody (states : Set (Label Index r alphabet → ℝ))).extremePoints ℝ)

instance (states : Finset (Label Index r alphabet → ℝ)) : Fintype (SignalTests states) :=
  (Signal.finite_signal_rows states.finite_toSet).fintype

/-- The scalar choices fixed before choosing the positive multiplier. -/
structure ProbeScalars (Site Color : Type) (r : ℕ) where
  color : Color
  site : Site
  δ : ℝ
  δpos : 0 < δ
  lambda : ℝ
  lambdaPos : 0 < lambda
  lambdaSmall : lambda < δ/4
  K₀ : ℝ
  Kpos : 0 < K₀
  lambdaK : lambda/4 ≤ K₀+1
  baseline : ℝ
  baselineNonneg : 0 ≤ baseline
  level : ℝ
  levelPos : 0 < level
  shift : Site → ℝ
  remainder : ℝ
  remainderBound : 0 ≤ remainder ∧ remainder ≤ δ/8
  shiftNonneg : 0 ≤ shift site + remainder
  siteBound : shift site + δ < K₀
  upper : ℝ
  upperNonneg : 0 ≤ upper
  upperBound : ∀ t, K₀-shift t-δ ≤ upper
  weights : StarWeights (r := r) δ upper

/-- The pre-scale quantities at one probe, with the numerical-state
evidence attached to the exact sample set used by the signal rows. -/
structure ProbeData (code : SiteCode Site r alphabet) (Color : Type) extends ProbeScalars Site Color r where
  samples : Finset (Label Index r alphabet → ℝ)
  nonempty : samples.Nonempty
  separated : ∀ s ∈ samples, ∀ i, s i = 0 ∨ 1 ≤ s i
  bundle : ∀ s ∈ samples, ∃ own : Index,
    (∀ p, s (code.label site own p) = 0) ∧
    ∀ t ≠ site, ∀ other : Index, ∀ star : Star r,
      MeetsBundle code t site other own star → ∃ p ∈ star.support, 1 ≤ s (code.label t other p)

namespace ProbeData

variable {code} (p : ProbeData (Index := Index) code C)

def parentWith {S : Type} (signal : S → SignalTests p.samples) (ε : ℝ) :
    ParentSlice (Label Index r alphabet) C (Test Site Index r) S where
  color := p.color
  ε := ε
  lambda := p.lambda
  δ := p.δ
  K₀ := p.K₀
  baseline := p.baseline
  childShift := p.shift p.site + p.remainder
  signalLevel := p.level
  testShift t := p.shift t.1
  testWeight := testWeight code p.weights.weight
  signalWeight s := (signal s).val

abbrev parent (ε : ℝ) := p.parentWith id ε

omit [Fintype Site] in
theorem signal_rows (ε : ℝ) :
    Set.range (p.parent ε).signalWeight =
      (Signal.testBody (p.samples : Set (Label Index r alphabet → ℝ))).extremePoints ℝ :=
  Subtype.range_val

omit [Fintype Site] in
theorem signal_nonnegative (ε : ℝ) (test : SignalTests p.samples) (i : Label Index r alphabet) :
    0 ≤ (p.parent ε).signalWeight test i :=
  (test.property.1.1 i).1

omit [Fintype Site] in
theorem signal_weight_positive (ε : ℝ) (test : SignalTests p.samples) :
    0 < ∑ i, (p.parent ε).signalWeight test i := by
  obtain ⟨s,hs⟩ := p.nonempty
  have tested := test.property.1.2 s hs
  by_contra hz
  have allZero : ∀ i, (p.parent ε).signalWeight test i = 0 := by
    intro i
    have h := Finset.single_le_sum (f := (p.parent ε).signalWeight test)
      (fun i _ => p.signal_nonnegative ε test i) (Finset.mem_univ i)
    exact le_antisymm (h.trans (le_of_not_gt hz)) (p.signal_nonnegative ε test i)
  have zero : test.val = 0 := funext allZero
  norm_num [zero,Signal.price] at tested

private theorem common_radius {I : Type} [Fintype I] (ρ : I → ℝ) (positive : ∀ i, 0 < ρ i) :
    ∃ ε > 0, ∀ i, ε ≤ ρ i := by
  classical
  have forSet : ∀ s : Finset I, ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ ρ i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | insert a s _ ih =>
      obtain ⟨ε,hε,hsmall⟩ := ih
      refine ⟨min ε (ρ a),lt_min hε (positive a),?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_right .. 
      · exact (min_le_left ..).trans (hsmall i hi)
  obtain ⟨ε,hε,hsmall⟩ := forSet Finset.univ
  exact ⟨ε,hε,fun i => hsmall i (Finset.mem_univ _)⟩

theorem uniform_positive_radius {I : Type} [Fintype I] (ρ : I → ℝ) (positive : ∀ i, 0 < ρ i) :
    ∃ ε > 0, ∀ i, ε < ρ i := by
  obtain ⟨ε,hε,hsmall⟩ := common_radius ρ positive
  exact ⟨ε/2,half_pos hε,fun i => (half_lt_self hε).trans_le (hsmall i)⟩

/-- The finite weight constraints each permit a positive interval of ε's. -/
theorem exists_test_scale :
    ∃ bound > 0, ∀ ε, 0 < ε → ε < bound →
      ∀ (t : Test Site Index r) i, 0 < testWeight code p.weights.weight t i →
        -(1/2 : ℝ) / ε - p.shift t.1 - p.δ ≤ -p.upper / testWeight code p.weights.weight t i := by
  let scale (ti : Test Site Index r × Label Index r alphabet) :=
    1 / (2*(|p.shift ti.1.1+p.δ|+|p.upper / testWeight code p.weights.weight ti.1 ti.2|+1))
  have good (ti) : 0 < scale ti := by dsimp [scale]; positivity
  obtain ⟨bound,hbound,below⟩ := common_radius scale good
  refine ⟨bound,hbound,fun ε hε hlt t i _ => ?_⟩
  have small := hlt.trans_le (below (t,i))
  let R := |p.shift t.1+p.δ|+|p.upper / testWeight code p.weights.weight t i|+1
  have Rpos : 0 < R := by dsimp [R]; positivity
  change ε < 1/(2*R) at small
  have half : R < (1/2 : ℝ)/ε := by
    rw [lt_div_iff₀ hε]
    have mul := (lt_div_iff₀ (show 0 < 2*R by positivity)).mp small
    nlinarith
  have left := neg_abs_le (p.shift t.1+p.δ)
  have right := le_abs_self (p.upper / testWeight code p.weights.weight t i)
  simp only [neg_div]
  dsimp only [R] at half
  linarith

/-- The exact star-price scheme for the installed module. -/
def installedPricesWith {S A : Type} (signal : S → SignalTests p.samples) (child : A → ChildSlice C) (attached : A → Label Index r alphabet)
    (raise : ParentSlice.Classes (L := Label Index r alphabet) child → C → ℝ) {ε : ℝ}
    (scale : ∀ (t : Test Site Index r) i, 0 < testWeight code p.weights.weight t i →
      -(1/2 : ℝ) / ε - p.shift t.1 - p.δ ≤ -p.upper / testWeight code p.weights.weight t i) :
    ModuleData.PriceScheme ((p.parentWith signal ε).install child attached raise)
      (p.samples : Set (Label Index r alphabet → ℝ)) Site (Site × Index) :=
  priceScheme code p.site p.weights.weight p.upper p.weights.positive p.upperNonneg
    ((p.parentWith signal ε).install child attached raise) _ p.shift p.remainder rfl (fun _ => rfl)
    rfl p.remainderBound p.siteBound p.upperBound scale p.weights.choose (by simpa using p.bundle)

abbrev installedPrices {A : Type} (child : A → ChildSlice C) (attached : A → Label Index r alphabet)
    (raise : ParentSlice.Classes (L := Label Index r alphabet) child → C → ℝ) {ε : ℝ}
    (scale : ∀ (t : Test Site Index r) i, 0 < testWeight code p.weights.weight t i →
      -(1/2 : ℝ) / ε - p.shift t.1 - p.δ ≤ -p.upper / testWeight code p.weights.weight t i) :=
  p.installedPricesWith id child attached raise scale

/-- All scale conditions used by the positive-height vertex alternative. -/
structure ScaleConditionsWith {S A : Type} (signal : S → SignalTests p.samples)
    (child : A → ChildSlice C)
    (attached : A → Label Index r alphabet)
    (raise : ParentSlice.Classes (L := Label Index r alphabet) child → C → ℝ) (ε : ℝ) : Prop where
  positive : 0 < ε
  mu : 3 * ((p.parentWith signal ε).install child attached raise).mu ≤ 1/2
  eta : ((p.parentWith signal ε).install child attached raise).eta ≤ 1/2
  link : ε*p.lambda + ((p.parentWith signal ε).install child attached raise).eta ≤ 1/4
  etaMu : ((p.parentWith signal ε).install child attached raise).eta ≤
    ((p.parentWith signal ε).install child attached raise).mu
  basis : ((p.parentWith signal ε).install child attached raise).BasisScale p.samples.finite_toSet
    (by simpa using p.nonempty) (by simpa using p.separated) p.levelPos p.baselineNonneg
  tests : ∀ (t : Test Site Index r) i, 0 < testWeight code p.weights.weight t i →
    -(1/2 : ℝ) / ε - p.shift t.1 - p.δ ≤ -p.upper / testWeight code p.weights.weight t i

/-- The smallness conditions hold below a positive threshold independent
of the red raises. -/
theorem uniform_installed_scale_with {S A : Type} (signal : S → SignalTests p.samples)
    (child : A → ChildSlice C)
    (attached : A → Label Index r alphabet) :
    ∃ radius > 0, ∀ ε, 0 < ε → ε < radius →
      ∀ raise, p.ScaleConditionsWith signal child attached raise ε := by
  have near := ModuleData.state_matches_label_gap (C := C) (D := ParentSlice.ChildCoords child)
    (K := ParentSlice.ChildClasses child) (T := Test Site Index r) (S := S)
    (B := ParentSlice.ChildRows child) p.samples.finite_toSet (by simpa using p.nonempty)
    (by simpa using p.separated) p.level p.baseline p.levelPos p.baselineNonneg
  obtain ⟨scale,hscale,tests⟩ := p.exists_test_scale
  let positiveDen := p.K₀+1
  have hden : 0 < positiveDen := by dsimp [positiveDen]; linarith [p.Kpos]
  let basis := Classical.choose near * p.level / positiveDen
  have hbasis : 0 < basis := by
    exact div_pos (mul_pos (Classical.choose_spec near).1 p.levelPos) hden
  let radius := min scale (min basis (min (1/(6*positiveDen)) (1/(5*p.lambda))))
  have lambdaPos := p.lambdaPos
  have radiusPos : 0 < radius := by dsimp only [radius]; positivity
  refine ⟨radius,radiusPos,fun ε hε hsmall raise => ?_⟩
  have denSmall : ε < 1/(6*positiveDen) := hsmall.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have lambdaSmall : ε < 1/(5*p.lambda) := hsmall.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have basisSmall : ε < basis := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hμ : 3 * (positiveDen*ε) ≤ 1/2 := by
    have h := (lt_div_iff₀ (show 0 < 6*positiveDen by positivity)).mp denSmall
    nlinarith
  have hlink : ε*p.lambda + ε*p.lambda/4 ≤ 1/4 := by
    have h := (lt_div_iff₀ (show 0 < 5*p.lambda by positivity)).mp lambdaSmall
    nlinarith
  refine ⟨hε,hμ,?_,hlink,?_,?_,tests ε hε (hsmall.trans_le (min_le_left _ _))⟩
  · change ε*p.lambda/4 ≤ 1/2
    have hm := mul_nonneg hε.le p.lambdaPos.le
    linarith
  · change ε*p.lambda/4 ≤ positiveDen*ε
    have := mul_le_mul_of_nonneg_left p.lambdaK hε.le
    nlinarith
  · unfold ModuleData.BasisScale
    change positiveDen * ε / p.level < Classical.choose near
    rw [div_lt_iff₀ p.levelPos]
    exact (mul_comm positiveDen ε).trans_lt ((lt_div_iff₀ hden).mp basisSmall)

abbrev ScaleConditions {A : Type} (child : A → ChildSlice C)
    (attached : A → Label Index r alphabet)
    (raise : ParentSlice.Classes (L := Label Index r alphabet) child → C → ℝ) (ε : ℝ) :=
  p.ScaleConditionsWith id child attached raise ε

/-- The common positive scale for exact coefficient-vertex indexing. -/
theorem uniform_installed_scale {A : Type} (child : A → ChildSlice C)
    (attached : A → Label Index r alphabet) :
    ∃ radius > 0, ∀ ε, 0 < ε → ε < radius →
      ∀ raise, p.ScaleConditions child attached raise ε :=
  p.uniform_installed_scale_with id child attached

end ProbeData

/-- Extract the exact sample and zero-bundle evidence at a probe
lying at an ordered grid's micro layer. -/
def orderedProbeData {n L r b T : ℕ} {Index Color : Type} [Fintype Index]
    {site : ℕ → Option (Fin L)} {code : SiteCode (Fin L) r (evaluationAlphabet r b)}
    (orders : OrderedStates (n := n) (T := T) Index site code)
    (scalars : ProbeScalars (Fin L) Color r) (layer : Fin (n+1))
    (atSite : site layer = some scalars.site) :
    ProbeData (Index := Index) code Color where
  toProbeScalars := scalars
  samples := orders.samples layer
  nonempty := (orders.size layer (Nat.le_of_lt_succ layer.isLt)).1
  separated := orders.separatedValues layer (Nat.le_of_lt_succ layer.isLt)
  bundle := orders.localBundle layer (Nat.le_of_lt_succ layer.isLt) scalars.site atSite

end HirschJournal.Scheduler.Numerics
