import HirschJournal.BlockOrdinary

/-!
# Actual positive-height authored support recipe

The probe-specific signal support consumes only the ordinary W floors
and the actual local signal rows at the other probe. All non-signal
rows in the recipe use the proved ordinary lower supports.
-/

noncomputable section

open Set AffineMap

namespace HirschJournal.Scheduler.Layout.Panel

open _root_.HirschJournal.Scheduler.Localization

variable {Client L C Alpha T P : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype P]
variable {ms : List (ModulePlacement Client L C Alpha)}
variable (panel : Panel (T := T) (P := P) ms) (fallback : L)

variable {blocksCount : ℕ} (block : P → Fin blocksCount) (height : ℕ)
variable (prior : ExactStage panel fallback (height+1))

local notation "Native" => fun p m => nativeSlice fallback ms (panel.time p) panel.slope (panel.probes p)
  (panel.load p) (height+1) m

private abbrev NativeRow (p : P) (m : ModulePlacement Client L C Alpha) :=
  Row L C (ParentSlice.ChildClasses
    (childSlice fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) m height)) T
    (panel.S p) (ParentSlice.ChildRows
      (childSlice fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) m height))

private def nativeSignal (p : P) (m : ModulePlacement Client L C Alpha) (s : panel.S p) :
    ((Native) p m).Row :=
  (Row.signal s : panel.NativeRow fallback height p m)

def signalDemand (p : P) (m : ModulePlacement Client L C Alpha) (s : panel.S p) : ℝ :=
  ((Native) p m).bound (panel.nativeSignal fallback height p m s)

/-- Signal supports produced from the finite exact signal polyhedra.
Their cross-probe estimate is precisely on a nonnegative W vector
satisfying the other probe's actual signal inequalities. -/
structure SignalPlan where
  support : ∀ p, ModulePlacement Client L C Alpha → panel.S p → ℝ →ᵃ[ℝ] ℝ
  exact : ∀ p m, m ∈ ms → m.2.height = height+1 → ∀ s,
    support p m s (panel.time p) = panel.signalDemand fallback height p m s
  below : ∀ p q, p ≠ q → block p = block q → ∀ m, m ∈ ms → m.2.height = height+1 →
    ∀ s (w : L → ℝ), (∀ i, 0 ≤ w i) →
      (∀ t, panel.signalDemand fallback height q m t ≤ ∑ i,
        (panel.load q m).data.signalWeight t i * w i) →
      support p m s (panel.time q) ≤ ∑ i, (panel.load p m).data.signalWeight s i * w i

variable {panel fallback block height prior}
variable (ordinary : OrdinaryPlan panel fallback block height prior)
variable (signal : SignalPlan panel fallback block height)

private def authoredDemand (p : P) (j : AtHeight (ms := ms) (height+1))
    (tag : panel.OrdinaryLabel fallback p height ms[j.val])
    (own : panel.demandOwned fallback p height ms[j.val] tag) : panel.Authored fallback (height+1) :=
  ⟨p,j,⟨panel.nativeTag fallback p height ms[j.val] tag,own⟩⟩

private def authoredSignal (p : P) (j : AtHeight (ms := ms) (height+1)) (s : panel.S p) :
    panel.Authored fallback (height+1) :=
  ⟨p,j,⟨panel.nativeSignal fallback height p ms[j.val] s,trivial⟩⟩

private def ordinaryOrSignal (p : P) (j : AtHeight (ms := ms) (height+1)) :
    panel.NativeRow fallback height p ms[j.val] → ℝ →ᵃ[ℝ] ℝ
  | .wFloor i => ordinary.support p (.wFloor i)
  | .pFloor i => ordinary.support p (.pFloor i)
  | .pLink i => ordinary.support p (.pLink i)
  | .fLink i c => ordinary.support p (.fLink i c)
  | .gLink i c => ordinary.support p (.gLink i c)
  | .fFloor i c => ordinary.support p (.fFloor i c)
  | .gFloor i c => ordinary.support p (.gFloor i c)
  | .yFloor _ c => ordinary.support p (.yFloor () c)
  | .fPair i pair => ordinary.support p (.fPair i pair)
  | .gPair i pair => ordinary.support p (.gPair i pair)
  | .yPair _ pair => ordinary.support p (.yPair () pair)
  | .price t => ordinary.support p (.price t)
  | .signal s => signal.support p ms[j.val] s
  | .child _ => 0

/-- The designated affine support of each actually authored row. -/
def blockSupport (r : panel.Authored fallback (height+1)) : ℝ →ᵃ[ℝ] ℝ :=
  ordinaryOrSignal ordinary signal r.1 r.2.1 r.2.2.val

omit [Fintype P] in
private theorem blockSupport_demand (p : P) (j : AtHeight (ms := ms) (height+1))
    (r : panel.OrdinaryLabel fallback p height ms[j.val])
    (own : panel.demandOwned fallback p height ms[j.val] r) :
    blockSupport ordinary signal (authoredDemand p j r own) = ordinary.support p (demandTag r) := by
  cases r <;> first | rfl | exact (nomatch ‹Empty›)

omit [Fintype P] in
private theorem blockSupport_signal (p : P) (j : AtHeight (ms := ms) (height+1)) (s : panel.S p) :
    blockSupport ordinary signal (authoredSignal p j s) = signal.support p ms[j.val] s := rfl

omit [Fintype Client] [Fintype P] in
private theorem authored_cases (r : panel.Authored fallback (height+1)) :
    (∃ p j s, r = authoredSignal p j s) ∨ (∃ p j tag own, r = authoredDemand p j tag own) := by
  obtain ⟨p,j,⟨row,own⟩⟩ := r
  change panel.NativeRow fallback height p ms[j.val] at row
  cases row
  case signal s => exact Or.inl ⟨p,j,s,rfl⟩
  case child => exact False.elim own
  case wFloor i => exact Or.inr ⟨p,j,.wFloor i,own,rfl⟩
  case pFloor i => exact Or.inr ⟨p,j,.pFloor i,own,rfl⟩
  case pLink i => exact Or.inr ⟨p,j,.pLink i,own,rfl⟩
  case fLink i c => exact Or.inr ⟨p,j,.fLink i c,own,rfl⟩
  case gLink i c => exact Or.inr ⟨p,j,.gLink i c,own,rfl⟩
  case fFloor i c => exact Or.inr ⟨p,j,.fFloor i c,own,rfl⟩
  case gFloor i c => exact Or.inr ⟨p,j,.gFloor i c,own,rfl⟩
  case yFloor k c => exact Or.inr ⟨p,j,.yFloor k c,own,rfl⟩
  case fPair i pair => exact Or.inr ⟨p,j,.fPair i pair,own,rfl⟩
  case gPair i pair => exact Or.inr ⟨p,j,.gPair i pair,own,rfl⟩
  case yPair k pair => exact Or.inr ⟨p,j,.yPair k pair,own,rfl⟩
  case price t => exact Or.inr ⟨p,j,.price t,own,rfl⟩

private def WPoint (p : P) (j : AtHeight (ms := ms) (height+1))
    (y : PointCoord (ms := ms) → ℝ) (i : L) : ℝ :=
  W i (y ∘ declaredNames fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p)
    (List.get_mem ms j.val) j.property)

omit [Fintype Client] [Fintype P] in
private theorem signal_normal_eval (p : P) (j : AtHeight (ms := ms) (height+1)) (s : panel.S p)
    (y : PointCoord (ms := ms) → ℝ) :
    panel.normal fallback (height+1) (authoredSignal p j s) y =
      ∑ i : L, (panel.load p ms[j.val]).data.signalWeight s i * WPoint (panel := panel) (fallback := fallback) p j y i := by
  change (∑ i, (panel.load p ms[j.val]).data.signalWeight s i • W i)
    (y ∘ declaredNames fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p)
      (List.get_mem ms j.val) j.property) = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, WPoint]

omit [Fintype P] in
include ordinary in
private theorem signal_offset_zero (p : P) (j : AtHeight (ms := ms) (height+1)) (s : panel.S p) :
    panel.normal fallback (height+1) (authoredSignal p j s) (prior.stage.installed.offset p) = 0 := by
  rw [signal_normal_eval]
  apply Finset.sum_eq_zero
  intro i _
  have e := ordinary.ledger p
    (declaredNames fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p)
      (List.get_mem ms j.val) j.property (wCoord i))
  have hz : WPoint (panel := panel) (fallback := fallback) p j (prior.stage.installed.offset p) i = 0 := by
    refine e.trans ?_
    change priorShift (fun k => ordinary.trans k (panel.time p)) (height+1)
      (ordinary.ownerHeight ms[j.val].1) / 2
        = 0
    have hOwner : ordinary.ownerHeight ms[j.val].1 = height+1 :=
      (ordinary.owner ms[j.val] (List.get_mem ms j.val)).trans j.property
    rw [hOwner]
    simp [priorShift]
  rw [hz,mul_zero]

omit [Fintype P] in
private theorem exact_support (r : panel.Authored fallback (height+1)) :
    blockSupport ordinary signal r (panel.time r.1) = panel.authoredBound fallback (height+1) r +
      panel.normal fallback (height+1) r (prior.stage.installed.offset r.1) := by
  rcases authored_cases r with ⟨p,j,s,rfl⟩ | ⟨p,j,tag,own,rfl⟩
  · change _ = panel.authoredBound fallback (height+1) (authoredSignal p j s) +
      panel.normal fallback (height+1) (authoredSignal p j s) (prior.stage.installed.offset p)
    rw [blockSupport_signal, signal_offset_zero ordinary, add_zero]
    exact signal.exact p ms[j.val] (List.get_mem ms j.val) j.property s
  · rw [blockSupport_demand]
    exact ordinary.exact_author p ms[j.val] (List.get_mem ms j.val) j.property tag

omit [Fintype P] in
private theorem same_block_below (r : panel.Authored fallback (height+1)) (q : P)
    (diff : r.1 ≠ q) (same : block r.1 = block q) (y : PointCoord (ms := ms) → ℝ)
    (feasible : ∀ s : panel.Authored fallback (height+1), s.1 = q →
      blockSupport ordinary signal s (panel.time q) ≤ panel.normal fallback (height+1) s y) :
    blockSupport ordinary signal r (panel.time q) ≤ panel.normal fallback (height+1) r y := by
  rcases authored_cases r with ⟨p,j,s,rfl⟩ | ⟨p,j,tag,own,rfl⟩
  · let w := WPoint (panel := panel) (fallback := fallback) q j y
    have nonnegative (i : L) : 0 ≤ w i := by
      have h := feasible (authoredDemand q j (.wFloor i) trivial) rfl
      exact h
    have rows (t : panel.S q) :
        panel.signalDemand fallback height q ms[j.val] t ≤
          ∑ i : L, (panel.load q ms[j.val]).data.signalWeight t i * w i := by
      have h := feasible (authoredSignal q j t) rfl
      rwa [blockSupport_signal, signal.exact q ms[j.val] (List.get_mem ms j.val) j.property t,
        signal_normal_eval] at h
    rw [blockSupport_signal, signal_normal_eval]
    have estimate := signal.below p q diff same ms[j.val] (List.get_mem ms j.val) j.property s
      w nonnegative rows
    exact estimate
  · obtain ⟨other,hOther,hNormal,hBound⟩ := ordinary.domination p q diff same ms[j.val]
      (List.get_mem ms j.val) j.property tag own
    rw [blockSupport_demand]
    change _ ≤ panel.demandNormal fallback p height ms[j.val] (List.get_mem ms j.val) j.property tag y
    rw [hNormal]
    refine hBound.trans ?_
    have h := feasible (authoredDemand q j other hOther) rfl
    rwa [blockSupport_demand] at h

/-- Install all the actual ordinary and signal rows at one positive
height. The affine arms come from the ordinary and signal prescriptions,
and the true individual floors give all foreign estimates. -/
def compilePositive (blocks : Blocks blocksCount)
    (inBlock : ∀ p, panel.time p ∈ Icc (blocks.lower (block p)) (blocks.upper (block p)))
    (pricePositive : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.testWeight t i)
    (signalPositive : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.signalWeight t i)
    (κ : ℝ) (κ_nonneg : 0 ≤ κ) : ExactStage panel fallback (height+2) := by
  refine add_with_supports panel fallback prior blocks block inBlock ordinary.ownerHeight ordinary.owner
    pricePositive signalPositive (blockSupport ordinary signal) κ κ_nonneg ?_ (exact_support ordinary signal)
  dsimp only
  intro r q diff same y localFeasible
  rw [evaluate_coefficient]
  apply same_block_below ordinary signal r q diff same y
  intro s hs
  have he := localFeasible.2 s hs
  change blockSupport ordinary signal s (panel.time q) ≤
    evaluate (coefficient (panel.normal fallback (height+1) s)) y at he
  rwa [evaluate_coefficient] at he

/-- The affine installation and the reported child shift use exactly
the same finite positive multiplier on all probes of the height. -/
theorem compilePositive_offset (blocks : Blocks blocksCount)
    (inBlock : ∀ p, panel.time p ∈ Icc (blocks.lower (block p)) (blocks.upper (block p)))
    (pricePositive : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.testWeight t i)
    (signalPositive : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.signalWeight t i)
    (κ : ℝ) (κ_nonneg : 0 ≤ κ) :
    ∃ M > 0, OffsetLedger panel fallback
      (compilePositive ordinary signal blocks inBlock pricePositive signalPositive κ κ_nonneg)
      ordinary.ownerHeight (Function.update ordinary.trans (height+1) (shift blocks.knots M κ)) := by
  unfold compilePositive
  exact prior.extend_offset panel fallback ordinary.ownerHeight ordinary.trans ordinary.ledger blocks
    block inBlock ordinary.owner pricePositive signalPositive (blockSupport ordinary signal) κ κ_nonneg
    _ (exact_support ordinary signal)

end HirschJournal.Scheduler.Layout.Panel
