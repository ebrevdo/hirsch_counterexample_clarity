import HirschJournal.FrozenChart
import HirschJournal.StageShift

/-!
# A completed scheduler stage is unchanged by future local data

The exact stage carries the very same affine rows and shift ledger when
a higher level's numerical data are filled in. Only the type belonging
to an authored label is transported.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout.Panel

open _root_.HirschJournal.Scheduler.Localization

variable {Client L C Alpha T P : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype P]
variable {ms : List (ModulePlacement Client L C Alpha)}
variable (panel : Panel (T := T) (P := P) ms) (fallback : L)
variable (load' : ∀ p, ModulePlacement Client L C Alpha → LevelSlice L C T (panel.S p))

/-- Change the local numbers, preserving the times and finite index capacities. -/
def withLoad : Panel (T := T) (P := P) ms := { panel with load := load' }

omit [Fintype Client] [Fintype P] in
private theorem freeze_at (height : ℕ) (p : P) (j : AtHeight (ms := ms) height)
    (agreement : ∀ p n, n ∈ ms → n.2.height ≤ height → panel.load p n = load' p n) :
    ∃ e : panel.LocalRow fallback height p j ≃ (panel.withLoad load').LocalRow fallback height p j,
      ∀ r,
        (panel.nativeAt fallback height p j).bound r.val =
          ((panel.withLoad load').nativeAt fallback height p j).bound (e r).val ∧
        panel.normal fallback height ⟨p,j,r⟩ =
          (panel.withLoad load').normal fallback height ⟨p,j,e r⟩ :=
  freeze_local fallback ms (panel.time p) panel.slope (panel.probes p)
    (panel.load p) (load' p) height ms[j.val] (List.get_mem ms j.val) j.property (agreement p)

omit [Fintype Client] [Fintype P] in
/-- Actual authored labels correspond by probe and module, preserving
both the native bound and the complete physical normal. -/
theorem freeze_authors (height : ℕ)
    (agreement : ∀ p n, n ∈ ms → n.2.height ≤ height → panel.load p n = load' p n) :
    ∃ e : panel.Authored fallback height ≃ (panel.withLoad load').Authored fallback height,
      ∀ r, (e r).1 = r.1 ∧
        panel.authoredBound fallback height r = (panel.withLoad load').authoredBound fallback height (e r) ∧
        panel.normal fallback height r = (panel.withLoad load').normal fallback height (e r) := by
  classical
  let e p j := Classical.choose (panel.freeze_at fallback load' height p j agreement)
  refine ⟨Equiv.sigmaCongrRight (fun p => Equiv.sigmaCongrRight (e p)), ?_⟩
  rintro ⟨p,j,r⟩
  exact ⟨rfl,Classical.choose_spec (panel.freeze_at fallback load' height p j agreement) r⟩

omit [Fintype P] in
private theorem freeze_flattened {depth : ℕ}
    (agreement : ∀ p n, n ∈ ms → n.2.height < depth → panel.load p n = load' p n)
    (p : P) (U : Set (PointCoord (ms := ms))) (y : PointCoord (ms := ms) → ℝ) :
    panel.flattenedOrdinary fallback depth p U y ↔
      (panel.withLoad load').flattenedOrdinary fallback depth p U y := by
  constructor
  · intro old h hh r hr kept
    obtain ⟨e,he⟩ := panel.freeze_authors fallback load' h
      (fun p n hn bound => agreement p n hn (bound.trans_lt hh))
    obtain ⟨r₀,rfl⟩ := e.surjective r
    obtain ⟨hp,hBound,hNormal⟩ := he r₀
    rw [hp] at hr
    rw [← hNormal] at kept
    rw [← hBound, ← hNormal]
    exact old h hh r₀ hr kept
  · intro new h hh r hr kept
    obtain ⟨e,he⟩ := panel.freeze_authors fallback load' h
      (fun p n hn bound => agreement p n hn (bound.trans_lt hh))
    obtain ⟨hp,hBound,hNormal⟩ := he r
    rw [hBound, hNormal]
    rw [hNormal] at kept
    exact new h hh (e r) (hp.trans hr) kept

/-- Keep the installed rows and exact slices while filling in local
data at any later height. The frozen indices match author by author. -/
def ExactStage.rebase {depth : ℕ} (prior : ExactStage panel fallback depth)
    (agreement : ∀ p n, n ∈ ms → n.2.height < depth → panel.load p n = load' p n) :
    ExactStage (panel.withLoad load') fallback depth where
  stage := {
    installed := prior.stage.installed
    owner := by
      intro r
      obtain ⟨t,h,s,hs⟩ := prior.stage.owner r
      obtain ⟨e,he⟩ := panel.freeze_authors fallback load' t
        (fun p n hn bound => agreement p n hn (bound.trans_lt h))
      exact ⟨t,h,e s,hs.trans (congrArg coefficient (he s).2.2)⟩
    present := by
      intro t h s
      obtain ⟨e,he⟩ := panel.freeze_authors fallback load' t
        (fun p n hn bound => agreement p n hn (bound.trans_lt h))
      obtain ⟨r,rfl⟩ := e.surjective s
      obtain ⟨row,hr⟩ := prior.stage.present t h r
      exact ⟨row,hr.trans (congrArg coefficient (he r).2.2)⟩ }
  correct p U y := (prior.correct p U y).trans (panel.freeze_flattened fallback load' agreement p U y)

omit [Fintype P] in
theorem OffsetLedger.rebase {depth : ℕ} (prior : ExactStage panel fallback depth)
    (agreement : ∀ p n, n ∈ ms → n.2.height < depth → panel.load p n = load' p n)
    (ownerHeight : Client → ℕ) (trans : ℕ → ℝ → ℝ)
    (ledger : OffsetLedger panel fallback prior ownerHeight trans) :
    OffsetLedger (panel.withLoad load') fallback (prior.rebase panel fallback load' agreement) ownerHeight trans :=
  ledger

end HirschJournal.Scheduler.Layout.Panel
