import HirschJournal.NumericalSignalPlan
import HirschJournal.SignalPadding
import HirschJournal.ScalarChoices
import HirschJournal.NumericPositiveProbe

/-!
# Scalar parameters of one positive scheduler height (§4.1)

The previous height's installed shift supplies every affine site
continuation. Choose the baseline, perturbation and test cutoff
before choosing the common small height multiplier.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler.Layout.Panel

open NativeStates Numerics
open _root_.HirschJournal.Scheduler.Localization

variable {P C : Type} [Fintype P] {n sites r b T : ℕ}
variable {Index : Type} [Fintype Index]
variable {block : P → Fin n} {probes : P → ℚ} {pos : 0 < sites}
variable {code : SiteCode (Fin sites) r (evaluationAlphabet r b)}
variable (signals : HeightSignals (T := T) (Index := Index) block probes (pos := pos) code)

local notation "time" => (fun p => (probes p : ℝ))
local notation "Label" => NativeStates.Label Index r (evaluationAlphabet r b)

/-- The scalar choices shared by one height, including the precise
curvature and site shift identities required by the ordinary compiler. -/
structure HeightNumbers (color : P → C) (eta : ℝ) (childKnots : Finset ℝ) (M : ℝ)
    (continuations : Fin n → Fin sites → ℝ →ᵃ[ℝ] ℝ) where
  g₀ : ℝ
  gCurvature : ℝ
  lambda : ℝ
  lambda_positive : 0 < lambda
  K₀ : ℝ
  upper : ℝ
  tests : StarWeights (r := r) (eta/16) upper
  scalar : P → ProbeScalars (Fin sites) C r
  exactColor : ∀ p, (scalar p).color = color p
  exactSite : ∀ p, (scalar p).site = signals.site (block p) ⟨p,rfl⟩
  exactDelta : ∀ p, (scalar p).δ = eta/16
  exactLambda : ∀ p, (scalar p).lambda = lambda
  exactK : ∀ p, (scalar p).K₀ = K₀
  exactWeight : ∀ p, (scalar p).weights.weight = tests.weight
  exactShift : ∀ p s, (scalar p).shift s = continuations (block p) s (time p)
  exactBaseline : ∀ p, (scalar p).baseline = g₀-gCurvature*(time p)^2
  signalBaseline : ∀ p, (scalar p).baseline = signals.baseline p
  exactLevel : ∀ p, (scalar p).level = (signals.recipe (block p)).level
  exactChild : ∀ p, (scalar p).shift (scalar p).site + (scalar p).remainder =
    shift childKnots M (eta/128) (time p)
  baselineGap : ∀ p q, p ≠ q → 1 ≤ gCurvature*(time q-time p)^2
  childGap : ∀ p q, p ≠ q → 4*lambda ≤ (eta/128)*(time q-time p)^2/2

omit [Fintype P] in
/-- Attach the numerical states at the physical probe to the chosen scalars. -/
def HeightNumbers.probeData {color : P → C} {eta M : ℝ} {childKnots : Finset ℝ}
    {continuations : Fin n → Fin sites → ℝ →ᵃ[ℝ] ℝ}
    (numbers : HeightNumbers signals color eta childKnots M continuations) (p : P) :
    Numerics.ProbeData (Index := Index) code C :=
  let a := block p
  let q : BlockProbe block a := ⟨p,rfl⟩
  orderedProbeData (signals.states a) (numbers.scalar p) ((signals.grid a).layer q)
    (((signals.grid a).assign q).trans (congrArg some (numbers.exactSite p).symm))

/-- Construct the scalars for the actual previous piecewise affine shift.
The only geometric premises state the previous shift and its affine
continuation on each current site. -/
theorem choose_height_numbers (hr : 2 ≤ r) (color : P → C) {eta : ℝ} (etaPos : 0 < eta)
    (childKnots : Finset ℝ) (M : ℝ)
    (continuations : Fin n → Fin sites → ℝ →ᵃ[ℝ] ℝ)
    (distinct : Function.Injective probes) (slab : ∀ p, time p ∈ Icc (0 : ℝ) 1)
    {g₀ curvature : ℝ} (gpos : ∀ p, 0 < g₀-curvature*(time p)^2)
    (gap : ∀ p q, p ≠ q → 1 ≤ curvature*(time q-time p)^2)
    (signalBaseline : ∀ p, signals.baseline p = g₀-curvature*(time p)^2)
    (childMatches : ∀ p, shift childKnots M (eta/128) (time p) =
      continuations (block p) (signals.site (block p) ⟨p,rfl⟩) (time p) + (eta/128)*(time p)^2)
    (nonnegativeShift : ∀ p, 0 ≤ shift childKnots M (eta/128) (time p)) :
    Nonempty (HeightNumbers signals color eta childKnots M continuations) := by
  let δ := eta/16
  have δpos : 0 < δ := by dsimp only [δ]; positivity
  have elem : Function.Injective time := by
    intro p q he
    apply distinct
    change (probes p : ℝ) = (probes q : ℝ) at he
    exact_mod_cast he
  obtain ⟨lambda,lambdaPos,small,childGap⟩ :=
    choose_small_perturbation time elem (κ := eta/128) (δ := δ) (by positivity) δpos
  obtain ⟨K₀,Kpos,lamK,above,upper,upperPos,below⟩ :=
    exists_price_cutoffs time (fun a : Fin n × Fin sites => continuations a.1 a.2) δ lambda
  let tests := starWeights hr δpos upper
  let localData (p : P) : ProbeScalars (Fin sites) C r := {
    color := color p
    site := signals.site (block p) ⟨p,rfl⟩
    δ := δ
    δpos := δpos
    lambda := lambda
    lambdaPos := lambdaPos
    lambdaSmall := small
    K₀ := K₀
    Kpos := Kpos
    lambdaK := lamK
    baseline := g₀-curvature*(time p)^2
    baselineNonneg := (gpos p).le
    level := (signals.recipe (block p)).level
    levelPos := zero_lt_one.trans_le (signals.recipe (block p)).large
    shift := fun s => continuations (block p) s (time p)
    remainder := (eta/128)*(time p)^2
    remainderBound := (child_quadratic_tol eta etaPos (slab p)).2
    shiftNonneg := childMatches p ▸ nonnegativeShift p
    siteBound := above p (block p, signals.site (block p) ⟨p,rfl⟩)
    upper := upper
    upperNonneg := upperPos
    upperBound := fun s => below p (block p,s)
    weights := tests }
  exact ⟨⟨g₀,curvature,lambda,lambdaPos,K₀,upper,tests,localData,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl,fun p => (signalBaseline p).symm,fun _ => rfl,
    fun p => (childMatches p).symm,gap,childGap⟩⟩

namespace HeightNumbers

variable {color : P → C} {eta M : ℝ} {childKnots : Finset ℝ}
variable {continuations : Fin n → Fin sites → ℝ →ᵃ[ℝ] ℝ}
variable (numbers : HeightNumbers signals color eta childKnots M continuations)

abbrev SignalIndex := Fin (signalCap T (Fintype.card Label))

def padded (p : P) : SignalIndex (T := T) (Index := Index) (r := r) (b := b) →
    SignalTests ((numbers.probeData signals p).samples) :=
  Classical.choose (padded_micro_signals (signals.states (block p))
    ((signals.grid (block p)).layer ⟨p,rfl⟩) ((signals.grid (block p)).assign ⟨p,rfl⟩))

omit [Fintype P] in
theorem padded_surjective (p : P) : Function.Surjective (numbers.padded signals p) :=
  Classical.choose_spec (padded_micro_signals (signals.states (block p))
    ((signals.grid (block p)).layer ⟨p,rfl⟩) ((signals.grid (block p)).assign ⟨p,rfl⟩))

/-- The actual positive-level slice with the fixed-capacity signal list. -/
def levelSlice (p : P) (ε : ℝ) (hε : 0 < ε) :
    LevelSlice Label C (Test (Fin sites) Index r) (SignalIndex (T := T) (Index := Index) (r := r) (b := b)) where
  data := (numbers.probeData signals p).parentWith (numbers.padded signals p) ε
  epsNonnegative := hε.le
  priceNonnegative := weight_nonnegative (numbers.scalar p).weights.positive code
  signalNonnegative t i := ((numbers.padded signals p t).property.1.1 i).1

/-- At each block the ordinary compiler uses exactly these fixed scalar
parameters and the prior height's already chosen shift. -/
def ordinaryData (ε : ℝ) (a : Fin n) : OrdinaryData Label C Unit (Test (Fin sites) Index r) where
  ε := ε
  lambda := numbers.lambda
  δ := eta/16
  K₀ := numbers.K₀
  g₀ := numbers.g₀
  gCurvature := numbers.gCurvature
  childKnots := childKnots
  childMultiplier := M
  childCurvature := eta/128
  testWeight := testWeight code numbers.tests.weight
  testShift t := continuations a t.1
  fRaise := fun _ _ => 0
  gRaise := fun _ _ => 0
  yRaise := fun _ _ => 0

omit [Fintype P] in
/-- One height multiplier works for all actual probes and child families. -/
theorem choose_common_scale {J : Type} [Fintype J] (probeOf : J → P)
    {Child : J → Type} (child : ∀ j, Child j → ChildSlice C) (attached : ∀ j, Child j → Label) :
    ∃ ε > 0, ∀ j, ∀ raise,
      (numbers.probeData signals (probeOf j)).ScaleConditionsWith
        (numbers.padded signals (probeOf j)) (child j) (attached j) raise ε := by
  have scales (j : J) := (numbers.probeData signals (probeOf j)).uniform_installed_scale_with
    (numbers.padded signals (probeOf j)) (child j) (attached j)
  choose radius positive given using scales
  obtain ⟨ε,hε,small⟩ := Numerics.ProbeData.uniform_positive_radius radius positive
  exact ⟨ε,hε,fun j => given j ε hε (small j)⟩

end HeightNumbers

end HirschJournal.Scheduler.Layout.Panel
