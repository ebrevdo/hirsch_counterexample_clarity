import HirschJournal.PositiveInstallation
import HirschJournal.NumericalSignalSupport

/-!
# Affine signal rows of the compiled scheduler (§4.4)

For each block, the chosen numerical states and exact coefficient
vertices prescribe the signal inequalities of the native positive-height
modules. The block recipe is shared by all modules at that height.
-/

noncomputable section

open scoped BigOperators

namespace HirschJournal.Scheduler.Layout.Panel

open NativeStates Numerics

variable {P : Type} [Fintype P] {n L r b T : ℕ}
variable {Index : Type} [Fintype Index]
variable (block : P → Fin n) (probes : P → ℚ)
variable {pos : 0 < L} (code : SiteCode (Fin L) r (evaluationAlphabet r b))

/-- The type of actual probes inside one authored time block. -/
abbrev BlockProbe (a : Fin n) := {p : P // block p = a}

/-- All the numerical data attached to one height. -/
structure HeightSignals where
  site : ∀ a : Fin n, BlockProbe block a → Fin L
  grid : ∀ a, ProbeGrid (fun p : BlockProbe block a => probes p.val) (site a) pos
  states : ∀ a, OrderedStates (n := (grid a).n) (T := T) Index ((grid a).grid.microSite pos) code
  baseline : P → ℝ
  recipe : ∀ a, SignalRecipe (grid a) (states a) (fun p : BlockProbe block a => baseline p.val)

abbrev HeightSignals.Tests (signals : HeightSignals (T := T) (Index := Index) block probes (pos := pos) code)
    (a : Fin n) (p : BlockProbe block a) :=
  SignalTests (samples (signals.grid a) (signals.states a) p)

/-- The checked numerical-state supplier can be invoked separately on
every actual time block. These states use the same labels and site code. -/
theorem exists_height_signals
    (site : ∀ a : Fin n, BlockProbe block a → Fin L)
    (allSites : ∀ a, Function.Surjective (site a))
    (ordered : ∀ a (p q : BlockProbe block a), site a p < site a q → probes p.val < probes q.val)
    (distinct : Function.Injective probes) (baseline : P → ℝ) (nonnegative : ∀ p, 0 ≤ baseline p)
    (supplies : ∀ {layers : ℕ} (grid : OrderedGrid L layers),
      Nonempty (OrderedStates (n := layers) (T := T) Index (grid.microSite pos) code)) :
    ∃ signals : HeightSignals (T := T) (Index := Index) block probes (pos := pos) code,
      signals.site = site ∧ signals.baseline = baseline := by
  have eachGrid (a : Fin n) : Nonempty (ProbeGrid (fun p : BlockProbe block a => probes p.val) (site a) pos) :=
    exists_grid_of_ordered_sites pos (fun p : BlockProbe block a => probes p.val)
      (site a) (allSites a) (ordered a)
  let grids a := Classical.choice (eachGrid a)
  let states a := Classical.choice (supplies (grids a).grid)
  let recipe a := Classical.choice (exists_signal_recipe (grids a) (states a)
    (fun _ _ h => Subtype.ext (distinct h)) (fun p => baseline p.val) (fun p => nonnegative p.val))
  exact ⟨⟨site,grids,states,baseline,recipe⟩,rfl,rfl⟩

variable {Client C Alpha Price : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype C] [Fintype Alpha] [Fintype Price]
variable {ms : List (ModulePlacement Client (Label Index r (evaluationAlphabet r b)) C Alpha)}
variable (panel : Panel (T := Price) (P := P) ms) (fallback : Label Index r (evaluationAlphabet r b))
variable (height : ℕ)
variable (signals : HeightSignals (T := T) (Index := Index) block probes (pos := pos) code)

set_option maxHeartbeats 300000 in
/-- Insert the affine numerical recipe into the actual positive-height
compiler, using exactly the signal labels in the local numerical slices. -/
def signalPlanOfNumerics
    (timeEq : ∀ p, panel.time p = probes p)
    (test : ∀ a (p : BlockProbe block a), panel.S p.val → signals.Tests block probes code a p)
    (surjective : ∀ a p, Function.Surjective (test a p))
    (weight : ∀ a (p : BlockProbe block a) m, m ∈ ms → m.2.height = height+1 → ∀ s,
      (panel.load p.val m).data.signalWeight s = (test a p s).val)
    (level : ∀ a (p : BlockProbe block a) m, m ∈ ms → m.2.height = height+1 →
      (panel.load p.val m).data.signalLevel = (signals.recipe a).level)
    (baseline : ∀ p m, m ∈ ms → m.2.height = height+1 →
      (panel.load p m).data.baseline = signals.baseline p) :
    SignalPlan panel fallback block height := by
  let identified (p : P) : BlockProbe block (block p) := ⟨p,rfl⟩
  let atBlock (a : Fin n) (p : BlockProbe block a) (s : panel.S p.val) :=
    (signals.recipe a).bound ⟨p,test a p s⟩
  have author (a : Fin n) (p : BlockProbe block a) m (hm : m ∈ ms) (hh : m.2.height = height+1) s :
      atBlock a p s (panel.time p.val) = panel.signalDemand fallback height p.val m s := by
    rw [timeEq]
    change (signals.recipe a).bound ⟨p,test a p s⟩ ((probes p.val : ℚ) : ℝ) =
      (panel.load p.val m).data.signalLevel +
        (panel.load p.val m).data.baseline * ∑ i, (panel.load p.val m).data.signalWeight s i
    rw [weight a p m hm hh s,level a p m hm hh,baseline p.val m hm hh]
    exact (signals.recipe a).author ⟨p,test a p s⟩
  let support (p : P) (_m : ModulePlacement Client (Label Index r (evaluationAlphabet r b)) C Alpha)
      (s : panel.S p) : ℝ →ᵃ[ℝ] ℝ :=
    atBlock (block p) (identified p) s
  refine ⟨support,fun p m hm hh s => author (block p) (identified p) m hm hh s,?_⟩
  intro p q different together m hm hh s w nonneg native
  let pp : BlockProbe block (block p) := identified p
  let qq : BlockProbe block (block p) := ⟨q,together.symm⟩
  have ne : qq ≠ pp := fun he => different (congrArg Subtype.val he).symm
  let row : authoredTests (signals.grid (block p)) (signals.states (block p)) := ⟨pp,test _ pp s⟩
  have nativeSignal : ∀ c ∈ (Signal.testBody (samples (signals.grid (block p))
      (signals.states (block p)) qq : Set (Label Index r (evaluationAlphabet r b) → ℝ))).extremePoints ℝ,
      (signals.recipe (block p)).level ≤ Signal.price c (fun i => w i - signals.baseline qq.val) := by
    intro c hc
    let t : signals.Tests block probes code (block p) qq := ⟨c,hc⟩
    obtain ⟨localTest, covers⟩ := surjective (block p) qq t
    have hx := native localTest
    change (panel.load q m).data.signalLevel + (panel.load q m).data.baseline *
        (∑ i, (panel.load q m).data.signalWeight localTest i) ≤
      ∑ i, (panel.load q m).data.signalWeight localTest i * w i at hx
    have eq : (panel.load q m).data.signalWeight localTest = c := by
      change (panel.load qq.val m).data.signalWeight localTest = c
      rw [weight (block p) qq m hm hh localTest]
      exact congrArg Subtype.val covers
    have hlevel : (panel.load q m).data.signalLevel = (signals.recipe (block p)).level :=
      level (block p) qq m hm hh
    rw [eq,hlevel,baseline q m hm hh] at hx
    rw [Signal.price_apply]
    have commute (i : Label Index r (evaluationAlphabet r b)) :
        c i * signals.baseline qq.val = signals.baseline qq.val * c i := mul_comm _ _
    simp only [mul_sub,Finset.sum_sub_distrib]
    simp_rw [commute,← Finset.mul_sum]
    exact (le_sub_iff_add_le).mpr hx
  have bound := ((signals.recipe (block p)).strict row qq ne w nonneg nativeSignal).le
  rw [Signal.price_apply] at bound
  have eq := weight (block p) pp m hm hh s
  change support p m s (panel.time q) ≤ _
  rw [timeEq,eq]
  exact bound

end HirschJournal.Scheduler.Layout.Panel
