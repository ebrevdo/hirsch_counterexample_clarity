import HirschJournal.ScheduledTower
import HirschJournal.ScalarChoices

/-!
# The empty numerical seed and actual leaf stage

The seed fixes physical times, capacities, and colors. Values in unbuilt
positive heights are placeholders and are replaced at their genuine
height. The leaf rows already depend on the actual ordered probe times.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout.Panel

open _root_.HirschJournal.Scheduler.Localization

variable {Client L C Alpha T P : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Nonempty L] [Fintype C] [Fintype T] [Fintype P]
variable {ms : List (ModulePlacement Client L C Alpha)}

private def seedLoad {S : Type} (color : C) : LevelSlice L C T S where
  data := {
    color := color
    ε := 1
    lambda := 1
    δ := 1
    K₀ := 1
    baseline := 1
    childShift := 0
    signalLevel := 1
    testShift := fun _ => 0
    testWeight := fun _ _ => 1
    signalWeight := fun _ _ => 1 }
  epsNonnegative := zero_le_one
  priceNonnegative := fun _ _ => zero_le_one
  signalNonnegative := fun _ _ => zero_le_one

def leafSeed (cap : ℕ) (time : P → ℝ) (probe : P → C → ℝ) (color : P → C) (slope : ℝ) :
    Panel (T := T) (P := P) ms where
  S _ := Fin cap
  time := time
  slope := slope
  probes := probe
  load p _ := seedLoad (color p)

def LeafAuthor.fromSeed (cap : ℕ) (time : P → ℝ) (probe : P → C → ℝ) (color : P → C) (slope : ℝ)
    (ownerHeight : Client → ℕ) (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (partition : TimePartition time)
    (same : ∀ p q, partition.block p = partition.block q → probe p = probe q)
    (top : ℕ) :
    LeafAuthor (leafSeed (ms := ms) (T := T) cap time probe color slope) ownerHeight where
  load := (leafSeed (ms := ms) (T := T) cap time probe color slope).load
  count := partition.count
  blocks := partition.blocks
  block := partition.block
  inBlock := partition.inBlock
  sameProbes := same
  owner := owner
  pricePositive _ _ _ _ := by
    change 0 < ∑ _ : L, (1 : ℝ)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos (α := L)
  signalPositive _ _ _ _ := by
    change 0 < ∑ _ : L, (1 : ℝ)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos (α := L)
  κ := if 0 = top then 0 else (1/2 : ℝ) / 128
  κ_nonneg := by split <;> norm_num

end HirschJournal.Scheduler.Layout.Panel
