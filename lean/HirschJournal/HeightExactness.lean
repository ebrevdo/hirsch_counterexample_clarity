import HirschJournal.HeightPanel

/-!
# Exact authored slice constraints through the height compiler

An authored support attains the corresponding native bound after the
known lower-height translations. Once this equality has been checked
on the explicit supports, the compiler has exactly the flattened native
ordinary constraints at every probe and restriction.
-/

noncomputable section

open Set AffineMap

namespace HirschJournal.Scheduler.Layout.Panel

open _root_.HirschJournal.Scheduler.Localization

variable {Client L C Alpha T P : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype P]
variable {ms : List (ModulePlacement Client L C Alpha)}
variable (panel : Panel (T := T) (P := P) ms) (fallback : L)

def authoredBound (height : ℕ) (r : panel.Authored fallback height) : ℝ :=
  (panel.nativeAt fallback height r.1 r.2.1).bound r.2.2.val

def ownedAt (height : ℕ) (p : P) (U : Set (PointCoord (ms := ms)))
    (point : PointCoord (ms := ms) → ℝ) : Prop :=
  ∀ r : panel.Authored fallback height, r.1 = p →
    supports (coefficient (panel.normal fallback height r)) U →
      panel.authoredBound fallback height r ≤ panel.normal fallback height r point

def flattenedOrdinary (depth : ℕ) (p : P) (U : Set (PointCoord (ms := ms)))
    (point : PointCoord (ms := ms) → ℝ) : Prop :=
  ∀ height < depth, panel.ownedAt fallback height p U point

/-- The installed stage satisfies the actual owned-row bounds in native
coordinates. The offset is already accounted for by exactOn. -/
structure ExactStage (depth : ℕ) where
  stage : panel.OwnedStage fallback depth
  correct : ∀ p U y,
    stage.installed.nativeOn p U y ↔ panel.flattenedOrdinary fallback depth p U y

def ExactStage.empty : ExactStage panel fallback 0 where
  stage := OwnedStage.empty panel fallback
  correct _ _ _ :=
    ⟨fun _ k h => False.elim (Nat.not_lt_zero k h), fun _ => trivial⟩

/-- Advance the exact native correspondence by one actual authored height. -/
def ExactStage.add {height : ℕ} (prior : ExactStage panel fallback height)
    {blocksCount : ℕ} (blocks : Blocks blocksCount) (block : P → Fin blocksCount)
    (inBlock : ∀ p, panel.time p ∈ Icc (blocks.lower (block p)) (blocks.upper (block p)))
    (ownerHeight : Client → ℕ) (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (test : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.testWeight t i)
    (signal : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.signalWeight t i)
    (support : panel.Authored fallback height → ℝ →ᵃ[ℝ] ℝ)
    (κ : ℝ) (κ_nonneg : 0 ≤ κ) (lower : panel.Authored fallback height → P → ℝ)
    (estimates :
      let data := panel.heightRows fallback prior.stage.installed blocks height block inBlock ownerHeight owner test signal
        (prior.stage.old_unchanged ownerHeight owner) support
      (∀ r p, block r.1 = block p → ∀ y, data.native p y →
        support r (panel.time p) ≤ evaluate (coefficient (panel.normal fallback height r)) y) ∧
      (∀ r p, block r.1 ≠ block p → ∀ y, data.native p y →
        lower r p ≤ evaluate (coefficient (panel.normal fallback height r)) y))
    (authored : ∀ r : panel.Authored fallback height,
      support r (panel.time r.1) = panel.authoredBound fallback height r +
        panel.normal fallback height r (prior.stage.installed.offset r.1)) :
    ExactStage panel fallback (height + 1) where
  stage := panel.addHeight fallback prior.stage blocks block inBlock ownerHeight owner test signal
    support κ κ_nonneg lower estimates
  correct p U y := by
    change (prior.stage.installed.nativeOn p U y ∧
      ∀ r : panel.Authored fallback height, r.1 = p →
        supports (coefficient (panel.normal fallback height r)) U →
        support r (panel.time p) ≤
          evaluate (coefficient (panel.normal fallback height r)) (y + prior.stage.installed.offset p)) ↔ _
    rw [prior.correct]
    have current : (∀ r : panel.Authored fallback height, r.1 = p →
        supports (coefficient (panel.normal fallback height r)) U →
        support r (panel.time p) ≤
          evaluate (coefficient (panel.normal fallback height r)) (y + prior.stage.installed.offset p)) ↔
        panel.ownedAt fallback height p U y := by
      constructor <;> intro h r hp hr
      · have he := h r hp hr
        rw [evaluate_coefficient, map_add, ← hp, authored] at he
        exact le_of_add_le_add_right he
      · rw [evaluate_coefficient, map_add, ← hp, authored]
        exact add_le_add_left (h r hp hr) _
    rw [current]
    constructor
    · rintro ⟨before,now⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
      · exact before k h
      · exact now
    · intro h
      exact ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), h height (Nat.lt_succ_self _)⟩

omit [Fintype P] in
/-- The finite physical rows and the flattened native ordinary system
have the same supported feasibility at a probe. -/
theorem ExactStage.physical_eq {depth : ℕ} (s : ExactStage panel fallback depth)
    (p : P) (U : Set (PointCoord (ms := ms))) (y : PointCoord (ms := ms) → ℝ) :
    panel.flattenedOrdinary fallback depth p U y ↔
      ∀ r, (s.stage.installed.rows r).SupportedOn U →
        0 ≤ (s.stage.installed.rows r).slack (panel.time p, y + s.stage.installed.offset p) :=
  (s.correct p U y).symm.trans (s.stage.installed.exactOn p U y)

end HirschJournal.Scheduler.Layout.Panel
