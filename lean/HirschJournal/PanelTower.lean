import HirschJournal.FrozenStage
import HirschJournal.LeafInstallation
import HirschJournal.PositiveInstallation

/-!
# Constructing the finite scheduler panel from the leaves up

The input shape fixes only the clock probes and finite index
capacities. Each successive level can choose fresh scalar and signal
data after observing the actual installed child translations. The
completed affine rows from earlier heights are carried forward exactly.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout.Panel

open _root_.HirschJournal.Scheduler.Localization

variable {Client L C Alpha T P : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype P]
variable {ms : List (ModulePlacement Client L C Alpha)}
variable (shape : Panel (T := T) (P := P) ms) (fallback : L)
variable (ownerHeight : Client → ℕ)

/-- The chosen hinge continuation remains available as a formula for
the next level's affine price cutoffs. -/
structure TranslationPlan (time : P → ℝ) where
  count : ℕ
  blocks : Blocks count
  block : P → Fin count
  inBlock : ∀ p, time p ∈ Icc (blocks.lower (block p)) (blocks.upper (block p))
  M : ℝ
  M_pos : 0 < M
  κ : ℝ
  κ_nonneg : 0 ≤ κ

def TranslationPlan.value {time : P → ℝ} (d : TranslationPlan time) : ℝ → ℝ :=
  shift d.blocks.knots d.M d.κ

/-- The completed prefix retains the real finite affine rows, together
with the actual physical translations which the next height uses. -/
structure Prefix (depth : ℕ) where
  load : ∀ p, ModulePlacement Client L C Alpha → LevelSlice L C T (shape.S p)
  stage : ExactStage (shape.withLoad load) fallback depth
  trans : ℕ → ℝ → ℝ
  ledger : OffsetLedger (shape.withLoad load) fallback stage ownerHeight trans
  last : TranslationPlan shape.time
  last_eq : trans (depth-1) = last.value
  eta : ℕ → ℝ
  eta_pos : ∀ h, 0 < eta h
  eta_leaf : eta 0 = 1/2
  ε : ℕ → ℝ
  eps_pos : ∀ h, 0 < ε h
  pricePositive : ∀ p m, m ∈ ms → ∀ t, 0 < ∑ i, (load p m).data.testWeight t i
  signalPositive : ∀ p m, m ∈ ms → ∀ s, 0 < ∑ i, (load p m).data.signalWeight s i
  measured : ∀ p n, n ∈ ms → 0 < n.2.height → n.2.height < depth →
    (load p n).data.ε = ε n.2.height ∧
    (load p n).data.childShift = trans (n.2.height-1) (shape.time p) ∧
    eta n.2.height = (load p n).data.ε * (load p n).data.lambda / 4 ∧
    16 * (load p n).data.δ = eta (n.2.height-1)

structure LeafAuthor where
  load : ∀ p, ModulePlacement Client L C Alpha → LevelSlice L C T (shape.S p)
  count : ℕ
  blocks : Blocks count
  block : P → Fin count
  inBlock : ∀ p, shape.time p ∈ Icc (blocks.lower (block p)) (blocks.upper (block p))
  sameProbes : ∀ p q, block p = block q → shape.probes p = shape.probes q
  owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height
  pricePositive : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (load p n).data.testWeight t i
  signalPositive : ∀ p n, n ∈ ms → ∀ s, 0 < ∑ i, (load p n).data.signalWeight s i
  κ : ℝ
  κ_nonneg : 0 ≤ κ

variable {shape fallback ownerHeight}

def LeafAuthor.start (leaf : LeafAuthor shape ownerHeight) :
    Prefix shape fallback ownerHeight 1 := by
  let panel := shape.withLoad leaf.load
  let s := panel.compileLeaves fallback leaf.blocks leaf.block leaf.inBlock leaf.sameProbes ownerHeight
    leaf.owner leaf.pricePositive leaf.signalPositive leaf.κ leaf.κ_nonneg
  let shiftExists := panel.compileLeaves_offset fallback leaf.blocks leaf.block leaf.inBlock leaf.sameProbes
    ownerHeight leaf.owner leaf.pricePositive leaf.signalPositive leaf.κ leaf.κ_nonneg
  let M := Classical.choose shiftExists
  refine {
    load := leaf.load
    stage := s
    trans := Function.update (fun _ _ => 0) 0 (shift leaf.blocks.knots M leaf.κ)
    ledger := (Classical.choose_spec shiftExists).2
    last := ⟨leaf.count,leaf.blocks,leaf.block,leaf.inBlock,M,(Classical.choose_spec shiftExists).1,leaf.κ,leaf.κ_nonneg⟩
    last_eq := by simp [TranslationPlan.value]
    eta := fun _ => 1/2
    eta_pos := fun _ => by norm_num
    eta_leaf := rfl
    ε := fun _ => 1
    eps_pos := fun _ => zero_lt_one
    pricePositive := leaf.pricePositive
    signalPositive := leaf.signalPositive
    measured := fun _ _ _ hpos hlt => False.elim (by omega) }

variable {height : ℕ}
variable (built : Prefix shape fallback ownerHeight (height+1))

/-- New positive stage inputs depend on the previous actual shift.
Only unbuilt local data can change. The exact stage of the new panel
with the earlier local data is already supplied by rebase. -/
structure PositiveAuthor where
  load : ∀ p, ModulePlacement Client L C Alpha → LevelSlice L C T (shape.S p)
  agreed : ∀ p n, n ∈ ms → n.2.height < height+1 → built.load p n = load p n
  count : ℕ
  blocks : Blocks count
  block : P → Fin count
  inBlock : ∀ p, shape.time p ∈ Icc (blocks.lower (block p)) (blocks.upper (block p))
  ordinary : OrdinaryPlan (shape.withLoad load) fallback block height
    (built.stage.rebase (shape.withLoad built.load) fallback load agreed)
  sameOwner : ordinary.ownerHeight = ownerHeight
  sameTrans : ordinary.trans = built.trans
  eta : ℝ
  eta_pos : 0 < eta
  ε : ℝ
  eps_pos : 0 < ε
  measured : ∀ p n, n ∈ ms → n.2.height = height+1 →
    (load p n).data.ε = ε ∧ (load p n).data.childShift = built.trans height (shape.time p) ∧
    eta = (load p n).data.ε * (load p n).data.lambda / 4 ∧ 16 * (load p n).data.δ = built.eta height
  signal : SignalPlan (shape.withLoad load) fallback block height
  pricePositive : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (load p n).data.testWeight t i
  signalPositive : ∀ p n, n ∈ ms → ∀ s, 0 < ∑ i, (load p n).data.signalWeight s i
  κ : ℝ
  κ_nonneg : 0 ≤ κ

variable {built}

def PositiveAuthor.next (step : PositiveAuthor built) : Prefix shape fallback ownerHeight (height+2) := by
  let newStage := compilePositive step.ordinary step.signal step.blocks step.inBlock step.pricePositive
    step.signalPositive step.κ step.κ_nonneg
  let shiftExists := compilePositive_offset step.ordinary step.signal step.blocks step.inBlock
    step.pricePositive step.signalPositive step.κ step.κ_nonneg
  let M := Classical.choose shiftExists
  refine {
    load := step.load
    stage := newStage
    trans := Function.update built.trans (height+1) (shift step.blocks.knots M step.κ)
    ledger := ?_
    last := ⟨step.count,step.blocks,step.block,step.inBlock,M,(Classical.choose_spec shiftExists).1,step.κ,step.κ_nonneg⟩
    last_eq := by simp [TranslationPlan.value]
    eta := Function.update built.eta (height+1) step.eta
    eta_pos := ?_
    eta_leaf := by simpa using built.eta_leaf
    ε := Function.update built.ε (height+1) step.ε
    eps_pos := ?_
    pricePositive := step.pricePositive
    signalPositive := step.signalPositive
    measured := ?_ }
  · intro p i
    let latest := shift step.blocks.knots M step.κ
    calc
      newStage.stage.installed.offset p i =
          shiftVector step.ordinary.ownerHeight
            (priorShift (fun j => Function.update step.ordinary.trans (height+1) latest j (shape.time p))
              (height+2)) i.val := (Classical.choose_spec shiftExists).2 p i
      _ = shiftVector ownerHeight
            (priorShift (fun j => Function.update built.trans (height+1) latest j (shape.time p))
              (height+2)) i.val := by
        rw [step.sameOwner, step.sameTrans]
  · intro j
    by_cases h : j = height+1
    · subst j
      simpa using step.eta_pos
    · simpa only [Function.update_of_ne h] using built.eta_pos j
  · intro j
    by_cases h : j = height+1
    · subst j
      simpa using step.eps_pos
    · simpa only [Function.update_of_ne h] using built.eps_pos j
  · intro p n hn pos before
    by_cases h : n.2.height = height+1
    · have hne : height ≠ height+1 := by omega
      simpa only [h, Nat.add_sub_cancel, Function.update_self, Function.update_of_ne hne] using
        step.measured p n hn h
    · have lower : n.2.height < height+1 := by omega
      have prevne : n.2.height-1 ≠ height+1 := by omega
      rw [← step.agreed p n hn lower]
      simpa only [Function.update_of_ne h, Function.update_of_ne prevne] using built.measured p n hn pos lower

/-- The next height leaves its completed predecessors' shift functions
exactly as seen by the local inequalities when they were authored. -/
theorem PositiveAuthor.earlier_shift (step : PositiveAuthor built) (t : ℕ) (before : t < height+1) :
    step.next.trans t = built.trans t := by
  unfold PositiveAuthor.next
  exact Function.update_of_ne (Nat.ne_of_lt before) _ _

/-- With one block and zero curvature, the installed root shift is
identically zero on the full slab. -/
theorem PositiveAuthor.root_shift (step : PositiveAuthor built)
    (noKnots : step.blocks.knots = ∅) (flat : step.κ = 0) :
    step.next.trans (height+1) = 0 := by
  funext x
  simp [PositiveAuthor.next, shift, noKnots, flat, hingeSum]

/-- Run the actual finite construction. At each step the recipe sees
the exact previous panel and the physical shift before it authors new rows. -/
def compileTower (leaf : LeafAuthor shape ownerHeight) (top : ℕ)
    (make : ∀ height < top, (built : Prefix shape fallback ownerHeight (height+1)) → PositiveAuthor built) :
    ∀ h ≤ top, Prefix shape fallback ownerHeight (h+1)
  | 0, _ => leaf.start
  | h+1, ht => (make h (by omega) (compileTower leaf top make h (by omega))).next

end HirschJournal.Scheduler.Layout.Panel
