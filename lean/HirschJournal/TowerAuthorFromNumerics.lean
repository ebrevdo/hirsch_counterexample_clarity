import HirschJournal.NumericalHeightFactory
import HirschJournal.ScheduledTower

/-!
# Authoring a positive tower height from the manuscript numbers

Retain the exact rows and loads already compiled at lower heights.
The new ordinary and signal plans are the actual finite sliced
inequalities at this height, with a common multiplier over its modules.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler.Layout.Panel

open NativeStates Numerics
open _root_.HirschJournal.Scheduler.Localization

variable {P C A Client : Type} [Fintype P] [Fintype C] [Fintype Client] [DecidableEq Client]
variable {n sites r b T : ℕ} {Index : Type} [Fintype Index]
variable {block : P → Fin n} {probe : P → ℚ} {pos : 0 < sites}
variable {code : SiteCode (Fin sites) r (evaluationAlphabet r b)}
variable (signals : HeightSignals (T := T) (Index := Index) block probe (pos := pos) code)



variable {ms : List (ModulePlacement Client (NativeStates.Label Index r (evaluationAlphabet r b)) C A)}
variable {shape : Panel (T := (Numerics.Test (Fin sites) Index r)) (P := P) ms} {fallback : (NativeStates.Label Index r (evaluationAlphabet r b))}
variable {ownerHeight : Client → ℕ} {height : ℕ}
variable (old : NumericalPrefix (Fin sites) (Fin sites × Index) shape fallback ownerHeight (height+1))
variable {color : P → C} {childKnots : Finset ℝ} {multiplier : ℝ}
variable {continuations : Fin n → Fin sites → ℝ →ᵃ[ℝ] ℝ}
variable (numbers : HeightNumbers signals color (old.built.eta height) childKnots multiplier continuations)
variable (index : ∀ p, shape.S p ≃ Fin (signalCap T (Fintype.card (NativeStates.Label Index r (evaluationAlphabet r b)))))

private def paddedAt (p : P) (s : shape.S p) : SignalTests ((numbers.probeData signals p).samples) :=
  numbers.padded signals p (index p s)

private def fresh (ε : ℝ) (hε : 0 < ε) (p : P) (m : ModulePlacement Client (NativeStates.Label Index r (evaluationAlphabet r b)) C A) :
    LevelSlice (NativeStates.Label Index r (evaluationAlphabet r b)) C (Numerics.Test (Fin sites) Index r) (shape.S p) where
  data := { (numbers.probeData signals p).parentWith (paddedAt signals old numbers index p) ε with
    childShift := old.built.trans (m.2.height-1) (shape.time p) }
  epsNonnegative := hε.le
  priceNonnegative := weight_nonnegative (numbers.scalar p).weights.positive code
  signalNonnegative s i := ((paddedAt signals old numbers index p s).property.1.1 i).1

private def newLoad (ε : ℝ) (hε : 0 < ε) (p : P) (m : ModulePlacement Client (NativeStates.Label Index r (evaluationAlphabet r b)) C A) :=
  if m.2.height < height+1 then old.built.load p m else fresh signals old numbers index ε hε p m

omit [Fintype P] in
private theorem agree_load (ε : ℝ) (hε : 0 < ε) (p : P) (m : ModulePlacement Client (NativeStates.Label Index r (evaluationAlphabet r b)) C A)
    (before : m.2.height < height+1) :
    old.built.load p m = newLoad signals old numbers index ε hε p m := by
  simp [newLoad,before]

variable (timeEq : ∀ p, shape.time p = probe p)
variable (priorShift : old.built.trans height = shift childKnots multiplier (old.built.eta height/128))

omit [Fintype P] in
include timeEq priorShift in
private theorem new_load_data (ε : ℝ) (hε : 0 < ε) (p : P) (m : ModulePlacement Client (NativeStates.Label Index r (evaluationAlphabet r b)) C A)
    (here : m.2.height = height+1) :
    (newLoad signals old numbers index ε hε p m).data =
      (numbers.probeData signals p).parentWith (paddedAt signals old numbers index p) ε := by
  have notBefore : ¬ m.2.height < height+1 := by omega
  rw [newLoad,ite_eq_right notBefore]
  have exactShift := numbers.exactChild p
  have agree : old.built.trans (m.2.height-1) (shape.time p) =
      (numbers.probeData signals p).shift (numbers.probeData signals p).site +
        (numbers.probeData signals p).remainder := by
    rw [here,Nat.add_sub_cancel,priorShift,timeEq]
    exact exactShift.symm
  unfold fresh ProbeData.parentWith
  rw [agree]

omit [Fintype P] in
private theorem price_positive (ε : ℝ) (hε : 0 < ε)
    (oldPositive : ∀ p m, m ∈ ms → ∀ t, 0 < ∑ i, (old.built.load p m).data.testWeight t i) :
    ∀ p m, m ∈ ms → ∀ t, 0 < ∑ i, (newLoad signals old numbers index ε hε p m).data.testWeight t i := by
  intro p m hm t
  by_cases before : m.2.height < height+1
  · exact (agree_load signals old numbers index ε hε p m before) ▸ oldPositive p m hm t
  · rw [newLoad,ite_eq_right before]
    exact (weight_sum_one (numbers.scalar p).weights.positive code t) ▸ zero_lt_one

omit [Fintype P] in
private theorem signal_positive (ε : ℝ) (hε : 0 < ε)
    (oldPositive : ∀ p m, m ∈ ms → ∀ s, 0 < ∑ i, (old.built.load p m).data.signalWeight s i) :
    ∀ p m, m ∈ ms → ∀ s, 0 < ∑ i, (newLoad signals old numbers index ε hε p m).data.signalWeight s i := by
  intro p m hm s
  by_cases before : m.2.height < height+1
  · exact (agree_load signals old numbers index ε hε p m before) ▸ oldPositive p m hm s
  · rw [newLoad,ite_eq_right before]
    exact (numbers.probeData signals p).signal_weight_positive ε (paddedAt signals old numbers index p s)

variable (owner : ∀ m ∈ ms, ownerHeight m.1 = m.2.height)
variable (blocks : Blocks n) (inside : ∀ p, shape.time p ∈ Icc (blocks.lower (block p)) (blocks.upper (block p)))
variable (multNonneg : 0 ≤ multiplier)
variable (oldPrice : ∀ p m, m ∈ ms → ∀ t, 0 < ∑ i, (old.built.load p m).data.testWeight t i)
variable (oldSignal : ∀ p m, m ∈ ms → ∀ s, 0 < ∑ i, (old.built.load p m).data.signalWeight s i)
variable (κ : ℝ) (κ_nonneg : 0 ≤ κ)

include timeEq priorShift in
set_option maxHeartbeats 500000 in
/-- Assemble the actual compiler plans for a fixed common multiplier. -/
def positiveAuthor (ε : ℝ) (hε : 0 < ε) : PositiveAuthor old.built := by
  classical
  let load := newLoad signals old numbers index ε hε
  let atPresent := new_load_data signals old numbers index timeEq priorShift ε hε
  let agreed : ∀ p m, m ∈ ms → m.2.height < height+1 → old.built.load p m = load p m :=
    fun p m _ before => agree_load signals old numbers index ε hε p m before
  let scale depth := if depth < height+1 then old.built.ε depth else ε
  let ordinary : OrdinaryPlan (shape.withLoad load) fallback block height
      (old.built.stage.rebase (shape.withLoad old.built.load) fallback load agreed) := {
    data := numbers.ordinaryData signals ε
    color := color
    ownerHeight := ownerHeight
    owner := owner
    trans := old.built.trans
    ledger := old.built.ledger
    ε := scale
    scale := by
      intro p m hm pos
      change (load p m).data.ε = scale m.2.height
      by_cases before : m.2.height < height+1
      · rw [← agreed p m hm before]
        exact ((old.built.measured p m hm pos before).1).trans (ite_eq_left before).symm
      · simp only [load,newLoad,fresh,ProbeData.parentWith,scale,ite_eq_right before]
    childShift := by
      intro p m hm pos
      change (load p m).data.childShift = old.built.trans (m.2.height-1) (shape.time p)
      by_cases before : m.2.height < height+1
      · rw [← agreed p m hm before]
        exact (old.built.measured p m hm pos before).2.1
      · simp [load,newLoad,fresh,before]
    agree := by
      intro p m hm here
      have eq := atPresent p m here
      change ((numbers.ordinaryData signals ε (block p)).fromTags _).Matches
        ((load p m).data.install _ _ (fun _ _ => 0)) (shape.time p) (color p)
      rw [eq]
      refine ⟨rfl,numbers.exactLambda p,numbers.exactDelta p,numbers.exactK p,?_,?_,numbers.exactColor p,?_,?_,
        rfl,rfl,rfl⟩
      · rw [timeEq]
        exact numbers.exactBaseline p
      · rw [timeEq]
        exact numbers.exactChild p
      · change testWeight code (numbers.scalar p).weights.weight = testWeight code numbers.tests.weight
        rw [numbers.exactWeight]
      · intro t
        rw [timeEq]
        exact numbers.exactShift p t.1
    epsNonneg := fun _ => hε.le
    lambdaNonneg := fun _ => numbers.lambda_positive.le
    childMultiplierNonneg := fun _ => multNonneg
    baselineGap := by
      intro p q different together
      change 1 ≤ numbers.gCurvature*(shape.time q-shape.time p)^2
      rw [timeEq p,timeEq q]
      exact numbers.baselineGap p q different
    childGap := by
      intro p q different together
      change 4*numbers.lambda ≤ (old.built.eta height/128)*(shape.time q-shape.time p)^2/2
      rw [timeEq p,timeEq q]
      exact numbers.childGap p q different }
  let test (a : Fin n) (p : BlockProbe block a) (s : shape.S p.val) : signals.Tests block probe code a p := by
    obtain ⟨p,rfl⟩ := p
    exact paddedAt signals old numbers index p s
  have testSurj (a : Fin n) (p : BlockProbe block a) : Function.Surjective (test a p) := by
    obtain ⟨p,rfl⟩ := p
    exact (numbers.padded_surjective signals p).comp (index p).surjective
  let signal := signalPlanOfNumerics block probe code (shape.withLoad load) fallback height signals timeEq test testSurj
    (fun a p m hm here s => by
      obtain ⟨p,rfl⟩ := p
      change (load p m).data.signalWeight s = (paddedAt signals old numbers index p s).val
      rw [atPresent p m here]
      rfl)
    (fun a p m hm here => by
      obtain ⟨p,rfl⟩ := p
      change (load p m).data.signalLevel = _
      rw [atPresent p m here]
      exact numbers.exactLevel p)
    (fun p m hm here => by
      change (load p m).data.baseline = _
      rw [atPresent p m here]
      exact numbers.signalBaseline p)
  refine {
    load := load
    agreed := agreed
    count := n
    blocks := blocks
    block := block
    inBlock := inside
    ordinary := ordinary
    sameOwner := rfl
    sameTrans := rfl
    eta := ε*numbers.lambda/4
    eta_pos := by have hp := numbers.lambda_positive; positivity
    ε := ε
    eps_pos := hε
    measured := ?_
    signal := signal
    pricePositive := price_positive signals old numbers index ε hε oldPrice
    signalPositive := signal_positive signals old numbers index ε hε oldSignal
    κ := κ
    κ_nonneg := κ_nonneg }
  intro p m hm here
  rw [atPresent p m here]
  refine ⟨rfl,?_,?_,?_⟩
  · rw [priorShift,timeEq]
    exact numbers.exactChild p
  · change ε*numbers.lambda/4 = ε*(numbers.scalar p).lambda/4
    rw [numbers.exactLambda]
  · change 16*(numbers.scalar p).δ = old.built.eta height
    rw [numbers.exactDelta]
    ring

set_option maxHeartbeats 450000 in
/-- A common numerical multiplier, chosen on the actual finite family of
child modules, makes the new author an instance of the live vertex proof. -/
def numericalAuthor (root : Bool) : NumericalAuthor old := by
  classical
  let J := P × AtHeight (ms := ms) (height+1)
  let family (j : J) := childSlice fallback ms (shape.time j.1) shape.slope (shape.probes j.1)
    (old.built.load j.1) ms[j.2.val] height
  let labels (j : J) := childLabel fallback ms ms[j.2.val] height
  have perModule (j : J) := (numbers.probeData signals j.1).uniform_installed_scale_with
    (paddedAt signals old numbers index j.1) (family j) (labels j)
  have one : ∃ ε > 0, ∀ j : J, ∀ raises, (numbers.probeData signals j.1).ScaleConditionsWith
      (paddedAt signals old numbers index j.1) (family j) (labels j) raises ε := by
    choose radius pos valid using perModule
    obtain ⟨ε,hε,small⟩ := Numerics.ProbeData.uniform_positive_radius radius pos
    exact ⟨ε,hε,fun j => valid j ε hε (small j)⟩
  let ε := Classical.choose one
  have hε := (Classical.choose_spec one).1
  let curvature := if root then 0 else (ε * numbers.lambda/4)/128
  have nonneg : 0 ≤ curvature := by
    have lam := numbers.lambda_positive
    unfold curvature
    split <;> positivity
  let step := positiveAuthor signals old numbers index timeEq priorShift owner blocks inside multNonneg
    oldPrice oldSignal curvature nonneg ε hε
  refine ⟨step,?_⟩
  intro p m hm here
  obtain ⟨j,hj⟩ := List.get_of_mem hm
  have hHeight : ms[j].2.height = height+1 := (congrArg (fun m => m.2.height) hj).trans here
  let entry : J := ⟨p,⟨j,hHeight⟩⟩
  have same : ms[j] = m := hj
  have correct (raises) := (Classical.choose_spec one).2 entry raises
  change nodeHasNumbers (Site := Fin sites) (Bundle := Fin sites × Index)
    (step.load p m).data
    (childSlice fallback ms (shape.time p) shape.slope (shape.probes p) (step.load p) m height)
    (childLabel fallback ms m height)
  have sameChildren : childSlice fallback ms (shape.time p) shape.slope (shape.probes p)
      (step.load p) m height =
      childSlice fallback ms (shape.time p) shape.slope (shape.probes p)
        (old.built.load p) m height := by
    funext k
    exact (freeze_nativeSlice fallback ms (shape.time p) shape.slope (shape.probes p)
      (old.built.load p) (step.load p) height (childAt ms m height k)
      (child_at_mem ms m height k) (child_at_height ms m height k)
      (fun n hn below => step.agreed p n hn (Nat.lt_succ_of_le below))).symm
  have setParent : (step.load p m).data =
      (numbers.probeData signals p).parentWith (paddedAt signals old numbers index p) ε :=
    new_load_data signals old numbers index timeEq priorShift ε hε p m here
  rw [sameChildren,setParent]
  change nodeHasNumbers (Site := Fin sites) (Bundle := Fin sites × Index)
    ((numbers.probeData signals p).parentWith (paddedAt signals old numbers index p) ε)
    (childSlice fallback ms (shape.time p) shape.slope (shape.probes p)
      (old.built.load p) m height)
    (childLabel fallback ms m height)
  rw [← same]
  intro raise
  exact ⟨(numbers.probeData signals p).positive_parameters_with (family entry) (labels entry) raise
    (paddedAt signals old numbers index p)
    ((numbers.padded_surjective signals p).comp (index p).surjective) (correct raise)⟩

/-- The chosen recipe records exactly the requested time partition. -/
theorem numericalAuthor_partition (root : Bool) :
    (numericalAuthor signals old numbers index timeEq priorShift owner blocks inside multNonneg
      oldPrice oldSignal root).install.partition = ⟨n,blocks,block,inside⟩ := rfl

/-- The final height has no translation. Every earlier height reserves
the positive quadratic tolerance for the next height. -/
theorem numericalAuthor_curvature (root : Bool) :
    let author := numericalAuthor signals old numbers index timeEq priorShift owner blocks inside
      multNonneg oldPrice oldSignal root
    author.install.κ = if root then 0 else author.install.eta/128 := rfl

/-- Newly authored modules use the color of their actual probe. -/
theorem numericalAuthor_color (root : Bool) (p : P)
    (m : ModulePlacement Client (NativeStates.Label Index r (evaluationAlphabet r b)) C A)
    (here : m.2.height = height+1) :
    ((numericalAuthor signals old numbers index timeEq priorShift owner blocks inside multNonneg
      oldPrice oldSignal root).install.load p m).data.color = color p := by
  unfold numericalAuthor
  dsimp only
  change (newLoad signals old numbers index _ _ p m).data.color = color p
  rw [new_load_data signals old numbers index timeEq priorShift _ _ _ _ here]
  exact numbers.exactColor p

end HirschJournal.Scheduler.Layout.Panel
