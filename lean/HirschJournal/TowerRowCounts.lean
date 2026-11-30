import HirschJournal.PanelRowCounts
import HirschJournal.ScheduledTower

/-!
# Counting the actual installed tower rows

Rebasing the future data preserves the previous row labels exactly.
Each installation adds its own probe-module-row labels once. Summing
over heights therefore counts each actual module occurrence once.
-/

noncomputable section

open scoped BigOperators

namespace HirschJournal.Scheduler.Layout.Panel

variable {Client L C Alpha T P : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype P]
variable {ms : List (ModulePlacement Client L C Alpha)}
variable {shape : Panel (T := T) (P := P) ms} {fallback : L} {ownerHeight : Client → ℕ}

/-- The numerical row ledger counts all installed ordinary rows
including identical numerical rows with distinct author labels. -/
def Prefix.countsRows {depth : ℕ} (built : Prefix shape fallback ownerHeight depth) : Prop :=
  Fintype.card built.stage.stage.installed.Row =
    ∑ h ∈ Finset.range depth, Fintype.card ((shape.withLoad built.load).Authored fallback h)

theorem LeafAuthor.start_countsRows (leaf : LeafAuthor shape ownerHeight) :
    (leaf.start (fallback := fallback)).countsRows := by
  unfold Prefix.countsRows
  change Fintype.card (Empty ⊕ (shape.withLoad leaf.load).Authored fallback 0) =
    ∑ h ∈ Finset.range 1, Fintype.card ((shape.withLoad leaf.load).Authored fallback h)
  simp

variable {height : ℕ} {built : Prefix shape fallback ownerHeight (height+1)}

theorem PositiveAuthor.next_countsRows (step : PositiveAuthor built) (old : built.countsRows) :
    step.next.countsRows := by
  let oldPanel := shape.withLoad built.load
  let panel := shape.withLoad step.load
  unfold Prefix.countsRows at old ⊢
  change Fintype.card (built.stage.stage.installed.Row ⊕ panel.Authored fallback (height+1)) =
    ∑ j ∈ Finset.range (height+2), Fintype.card (panel.Authored fallback j)
  rw [Fintype.card_sum, Finset.sum_range_succ]
  congr 1
  rw [old]
  apply Finset.sum_congr rfl
  intro j hj
  have agrees : ∀ p n, n ∈ ms → n.2.height ≤ j → oldPanel.load p n = step.load p n :=
    fun p n hn below => step.agreed p n hn (below.trans_lt (Finset.mem_range.mp hj))
  obtain ⟨e,_⟩ := oldPanel.freeze_authors fallback step.load j agrees
  exact Fintype.card_congr e

variable {Site Bundle : Type}
variable {plan : ℕ → TimePartition shape.time} {color : P → C} {top : ℕ}

/-- The count ledger is preserved by the actual scheduled recursion. -/
theorem compileScheduled_countsRows (leaf : LeafAuthor shape ownerHeight)
    (leafPartition : leaf.partition = plan 0)
    (leafCurvature : leaf.κ = if 0 = top then 0 else (1/2 : ℝ) / 128)
    (leafColors : ∀ p m, m ∈ ms → m.2.height = 0 → (leaf.load p m).data.color = color p)
    (make : ∀ j < top,
      (built : ScheduledPrefix Site Bundle shape fallback ownerHeight plan color top j) → ScheduledAuthor built) :
    ∀ j (hj : j ≤ top),
      (compileScheduled leaf leafPartition leafCurvature leafColors make j hj).data.built.countsRows := by
  intro j
  induction j with
  | zero => exact fun _ => leaf.start_countsRows
  | succ j ih =>
    intro hj
    let prior := compileScheduled leaf leafPartition leafCurvature leafColors make j (by omega)
    let step := make j (by omega) prior
    exact step.numeric.install.next_countsRows (ih (by omega))

omit [Fintype Client] [DecidableEq Client] [Fintype L] [Fintype C] [Fintype T] [Fintype P] in
/-- Height labels of the same module occurrence cannot be counted twice. -/
theorem height_occurrences_le (depth : ℕ) :
    (∑ j ∈ Finset.range depth, Fintype.card (AtHeight (ms := ms) j)) ≤ ms.length := by
  have injective : Function.Injective
      (fun r : Σ j : Fin depth, AtHeight (ms := ms) j.val => r.2.val) := by
    rintro ⟨a,⟨i,hi⟩⟩ ⟨b,⟨j,hj⟩⟩ h
    change i = j at h
    subst j
    have eq : a = b := Fin.ext (hi.symm.trans hj)
    subst b
    rfl
  have bound := Fintype.card_le_of_injective _ injective
  rw [Fintype.card_sigma, Fintype.card_fin] at bound
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => Fintype.card (AtHeight (ms := ms) j))]
  exact bound

/-- Aggregate any true local bound across the actual installed
scheduler rows, using the finite probe set and the set of module
occurrences. -/
theorem Prefix.rows_le_of_local {depth : ℕ} (built : Prefix shape fallback ownerHeight depth)
    (ledger : built.countsRows) (perModule : ℕ)
    (localBound : ∀ height p j, Fintype.card ((shape.withLoad built.load).LocalRow fallback height p j) ≤ perModule) :
    Fintype.card built.stage.stage.installed.Row ≤ Fintype.card P * ms.length * perModule := by
  rw [ledger]
  let panel := shape.withLoad built.load
  have bound (h : ℕ) : Fintype.card (panel.Authored fallback h) ≤
      Fintype.card P * Fintype.card (AtHeight (ms := ms) h) * perModule := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : P, ∑ _ : AtHeight (ms := ms) h, perModule :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun j _ => localBound h p j
      _ = _ := by simp [Nat.mul_assoc]
  calc
    _ ≤ ∑ h ∈ Finset.range depth, Fintype.card P * Fintype.card (AtHeight (ms := ms) h) * perModule :=
      Finset.sum_le_sum fun h _ => bound h
    _ = Fintype.card P * (∑ h ∈ Finset.range depth, Fintype.card (AtHeight (ms := ms) h)) * perModule := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (height_occurrences_le (ms := ms) depth))

end HirschJournal.Scheduler.Layout.Panel
