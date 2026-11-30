import HirschJournal.StageShift

/-!
# Both actual affine arms of the §4.2 leaf floors

For a leaf the coordinate and its color are fixed across its episode.
The two native arms are affine functions of the physical time, and
the nonroot output floor is constant. The author can therefore install
all of these forms without any further same-block estimate.
-/

noncomputable section

open Set AffineMap

namespace HirschJournal.Scheduler.Layout.Panel

open _root_.HirschJournal.Scheduler.Localization

variable {Client L C Alpha T P : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype P]
variable {ms : List (ModulePlacement Client L C Alpha)}
variable (panel : Panel (T := T) (P := P) ms) (fallback : L)

def leafSupport (r : panel.Authored fallback 0) : ℝ →ᵃ[ℝ] ℝ :=
  let c : C := r.2.2.val.1
  let x := panel.probes r.1 c
  match r.2.2.val.2 with
  | none => AffineMap.const ℝ ℝ 0
  | some false => panel.slope • (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ x) - AffineMap.const ℝ ℝ 1
  | some true => panel.slope • (AffineMap.const ℝ ℝ x - AffineMap.id ℝ ℝ) - AffineMap.const ℝ ℝ 1

private def leafCopy (r : panel.Authored fallback 0) (p : P) : panel.Authored fallback 0 :=
  ⟨p,r.2.1,⟨r.2.2.val,r.2.2.property⟩⟩

omit [Fintype Client] [Fintype P] in
private theorem leafCopy_normal (r : panel.Authored fallback 0) (p : P) :
    panel.normal fallback 0 (panel.leafCopy fallback r p) = panel.normal fallback 0 r := by
  rfl

omit [Fintype Client] [Fintype P] in
private theorem leafSupport_eq (r : panel.Authored fallback 0) (p : P)
    (sameProbes : panel.probes r.1 = panel.probes p) :
    panel.leafSupport fallback r (panel.time p) = panel.authoredBound fallback 0 (panel.leafCopy fallback r p) := by
  obtain ⟨q,j,⟨⟨c,arm⟩,own⟩⟩ := r
  change panel.probes q = panel.probes p at sameProbes
  cases arm with
  | none => rfl
  | some part =>
    cases part <;> simp [leafSupport, authoredBound, leafCopy, nativeAt, nativeSlice,
      toPhysicalTree, PhysicalTree.build, leafSlice, sameProbes]

/-- The leaf stage has the exact native leaf constraints on every
restriction of every probe and automatically preserves all leaf floors. -/
def compileLeaves {blocksCount : ℕ} (blocks : Blocks blocksCount)
    (block : P → Fin blocksCount)
    (inBlock : ∀ p, panel.time p ∈ Icc (blocks.lower (block p)) (blocks.upper (block p)))
    (sameProbes : ∀ p q, block p = block q → panel.probes p = panel.probes q)
    (ownerHeight : Client → ℕ) (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (test : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.testWeight t i)
    (signal : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.signalWeight t i)
    (κ : ℝ) (κ_nonneg : 0 ≤ κ) : ExactStage panel fallback 1 := by
  refine add_with_supports panel fallback (ExactStage.empty panel fallback) blocks block inBlock ownerHeight owner
    test signal (panel.leafSupport fallback) κ κ_nonneg ?_ ?_
  · dsimp only
    intro r p _ h y feasible
    have hCopy := feasible.2 (panel.leafCopy fallback r p) rfl
    change panel.leafSupport fallback (panel.leafCopy fallback r p) (panel.time p) ≤
      evaluate (coefficient (panel.normal fallback 0 (panel.leafCopy fallback r p))) y at hCopy
    have hleft := panel.leafSupport_eq fallback r p (sameProbes _ _ h)
    have hright := panel.leafSupport_eq fallback (panel.leafCopy fallback r p) p rfl
    have hs : panel.leafSupport fallback r (panel.time p) =
      panel.leafSupport fallback (panel.leafCopy fallback r p) (panel.time p) :=
      hleft.trans hright.symm
    rwa [panel.leafCopy_normal fallback r p, ← hs] at hCopy
  · intro r
    rw [panel.leafSupport_eq fallback r r.1 rfl]
    change panel.authoredBound fallback 0 (panel.leafCopy fallback r r.1) =
      panel.authoredBound fallback 0 r + panel.normal fallback 0 r 0
    rw [map_zero, add_zero]
    rfl

theorem compileLeaves_offset {blocksCount : ℕ} (blocks : Blocks blocksCount)
    (block : P → Fin blocksCount)
    (inBlock : ∀ p, panel.time p ∈ Icc (blocks.lower (block p)) (blocks.upper (block p)))
    (sameProbes : ∀ p q, block p = block q → panel.probes p = panel.probes q)
    (ownerHeight : Client → ℕ) (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (test : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.testWeight t i)
    (signal : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.signalWeight t i)
    (κ : ℝ) (κ_nonneg : 0 ≤ κ) :
    ∃ M > 0, OffsetLedger panel fallback
      (panel.compileLeaves fallback blocks block inBlock sameProbes ownerHeight owner test signal κ κ_nonneg)
      ownerHeight (Function.update (fun _ _ => 0) 0 (shift blocks.knots M κ)) := by
  unfold compileLeaves
  exact (ExactStage.empty panel fallback).extend_offset panel fallback ownerHeight (fun _ _ => 0)
    (OffsetLedger.empty panel fallback ownerHeight _) blocks block inBlock owner test signal
    (panel.leafSupport fallback) κ κ_nonneg _ _

end HirschJournal.Scheduler.Layout.Panel
