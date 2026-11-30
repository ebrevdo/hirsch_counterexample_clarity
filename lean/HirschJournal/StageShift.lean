import HirschJournal.ForeignFloorBounds
import HirschJournal.ShiftComposition

/-!
# The physical offset ledger for the authored scheduler

The multiplier from the actual row localization is the same
multiplier used to translate each newly introduced coordinate. Its
block hinge is retained as a function on the complete slab for use
in the next height's local inequalities.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout.Panel

open _root_.HirschJournal.Scheduler.Localization

variable {Client L C Alpha T P : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype P]
variable {ms : List (ModulePlacement Client L C Alpha)}
variable (panel : Panel (T := T) (P := P) ms) (fallback : L)

/-- Exact physical translations already made, in the coordinates of
their original declared owners. -/
def OffsetLedger {depth : ℕ} (stage : ExactStage panel fallback depth)
    (ownerHeight : Client → ℕ) (trans : ℕ → ℝ → ℝ) : Prop :=
  ∀ p i, stage.stage.installed.offset p i =
    shiftVector ownerHeight (priorShift (fun j => trans j (panel.time p)) depth) i.val

omit [Fintype P] in
theorem OffsetLedger.empty (ownerHeight : Client → ℕ) (trans : ℕ → ℝ → ℝ) :
    OffsetLedger panel fallback (ExactStage.empty panel fallback) ownerHeight trans := by
  intro p i
  rw [prior_shift_zero]
  rfl

/-- The next chosen shift has the prescribed hinge form with a positive
multiplier. The new offset is the cutoff of the updated shift ledger. -/
theorem ExactStage.extend_offset {height : ℕ} (prior : ExactStage panel fallback height)
    (ownerHeight : Client → ℕ) (trans : ℕ → ℝ → ℝ)
    (before : OffsetLedger panel fallback prior ownerHeight trans)
    {blocksCount : ℕ} (blocks : Blocks blocksCount) (block : P → Fin blocksCount)
    (inBlock : ∀ p, panel.time p ∈ Icc (blocks.lower (block p)) (blocks.upper (block p)))
    (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (test : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.testWeight t i)
    (signal : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.signalWeight t i)
    (support : panel.Authored fallback height → ℝ →ᵃ[ℝ] ℝ) (κ : ℝ) (κ_nonneg : 0 ≤ κ)
    (sameBlock :
      let data := panel.heightRows fallback prior.stage.installed blocks height block inBlock ownerHeight owner test signal
        (prior.stage.old_unchanged ownerHeight owner) support
      ∀ r p, r.1 ≠ p → block r.1 = block p → ∀ y, data.native p y →
        support r (panel.time p) ≤ evaluate (coefficient (panel.normal fallback height r)) y)
    (authoring : ∀ r : panel.Authored fallback height,
      support r (panel.time r.1) = panel.authoredBound fallback height r +
        panel.normal fallback height r (prior.stage.installed.offset r.1)) :
    ∃ M > 0, OffsetLedger panel fallback
      (add_with_supports panel fallback prior blocks block inBlock ownerHeight owner test signal
        support κ κ_nonneg sameBlock authoring)
      ownerHeight (Function.update trans height (shift blocks.knots M κ)) := by
  let existsLower := panel.foreign_lower_exists fallback prior.stage blocks block inBlock
    ownerHeight owner test signal support
  let lower := Classical.choose existsLower
  let data := panel.heightRows fallback prior.stage.installed blocks height block inBlock ownerHeight owner test signal
    (prior.stage.old_unchanged ownerHeight owner) support
  have estimates :
      (∀ r p, block r.1 = block p → ∀ y, data.native p y →
        support r (panel.time p) ≤ evaluate (coefficient (panel.normal fallback height r)) y) ∧
      (∀ r p, block r.1 ≠ block p → ∀ y, data.native p y →
        lower r p ≤ evaluate (coefficient (panel.normal fallback height r)) y) := by
    refine ⟨?_, fun r p _ y feasible => Classical.choose_spec existsLower r p y feasible⟩
    intro r p hsame y feasible
    by_cases h : r.1 = p
    · exact feasible.2 r h
    · exact sameBlock r p h hsame y feasible
  let recipe := panel.heightRecipe fallback prior.stage blocks block inBlock ownerHeight owner test signal
    support κ κ_nonneg lower estimates
  refine ⟨recipe.multiplier, recipe.multiplier_pos, ?_⟩
  intro p i
  let newShift := Function.update trans height (shift blocks.knots recipe.multiplier κ)
  change (prior.stage.installed.compile recipe).offset p i =
    shiftVector ownerHeight (priorShift (fun j => newShift j (panel.time p)) (height+1)) i.val
  rw [prior.stage.installed.compile_offset, prior_shift_successor]
  have old : priorShift (fun j => newShift j (panel.time p)) height =
      priorShift (fun j => trans j (panel.time p)) height := by
    funext j
    by_cases h : j < height
    · simp [priorShift, newShift, Function.update_of_ne (Nat.ne_of_lt h), h]
    · simp [priorShift, h]
  have new : newShift height (panel.time p) = prior.stage.installed.installedHeightShift recipe p := by
    simp only [newShift, Function.update_self]
    rfl
  rw [old, before, new]
  rfl

omit [Fintype P] in
/-- Once all declared owners have been installed, the full shift
used by the physical red readings is literally the installed offset. -/
theorem OffsetLedger.full {depth : ℕ} {stage : ExactStage panel fallback depth}
    {ownerHeight : Client → ℕ} {trans : ℕ → ℝ → ℝ}
    (ledger : OffsetLedger panel fallback stage ownerHeight trans)
    (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (bound : ∀ m ∈ ms, m.2.height < depth) (p : P) :
    stage.stage.installed.offset p =
      fun i => shiftVector ownerHeight (fun j => trans j (panel.time p)) i.val := by
  funext i
  obtain ⟨height,⟨m,hm,hclient,hheight⟩,_⟩ := panel.authored_floor fallback p i
  have h : ownerHeight i.val.1 < depth := by rw [← hclient, owner m hm]; exact bound m hm
  rw [ledger p i]
  generalize i.val = coord at h ⊢
  obtain ⟨client,slot⟩ := coord
  cases slot <;> simp [shiftVector, priorShift, h]

end HirschJournal.Scheduler.Layout.Panel
