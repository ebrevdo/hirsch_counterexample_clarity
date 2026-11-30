import HirschJournal.SchedulerSeed
import HirschJournal.SchedulerTimePartition

/-!
# Successive exact stages on the ordered episode probes

The physical input supplies the rational probes and their ordered
episodes. The tower uses the same probes at every level. The typed
site embeddings send each site to its actual preceding installed block.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout.Panel

open _root_.HirschJournal.Scheduler.Localization

variable {L h : ℕ} {Color : Type}
variable (base : 0 < L)
variable (ep : Fin (L^h) → Episode)
variable (sorted : ∀ i j, i < j → (ep i).right < (ep j).left)
variable {probe : Fin (L^h) × Color → ℚ}
variable (inside : ∀ i c, (ep i).left < probe (i,c) ∧ probe (i,c) < (ep i).right)

abbrev ProbeIndex (L h : ℕ) (Color : Type) := Fin (L^h) × Color

def canonicalPartition (t : ℕ) (ht : t ≤ h) : TimePartition (fun p : ProbeIndex L h Color => (probe p : ℝ)) where
  count := L^(h-t)
  blocks := consecutiveBlocks base ep sorted t ht
  block p := episodeBlock base t ht p.1
  inBlock := probe_mem_consecutiveBlocks base ep sorted ht inside

/-- All used heights use the genuine time partition. The value beyond
the root is immaterial to the finite recursion. -/
def actualPartitions (t : ℕ) : TimePartition (fun p : ProbeIndex L h Color => (probe p : ℝ)) :=
  if ht : t ≤ h then canonicalPartition base ep sorted inside t ht
  else canonicalPartition base ep sorted inside h le_rfl

theorem actual_partition_at {t : ℕ} (ht : t ≤ h) :
    actualPartitions base ep sorted inside t = canonicalPartition base ep sorted inside t ht := by
  simp [actualPartitions, ht]

theorem root_count_one : (actualPartitions base ep sorted inside h).count = 1 := by
  rw [actual_partition_at base ep sorted inside le_rfl]
  simp [canonicalPartition]

theorem TimePartition.noKnots_of_one {P : Type} {time : P → ℝ} (plan : TimePartition time)
    (one : plan.count = 1) : plan.blocks.knots = ∅ := by
  obtain ⟨count,blocks,block,inside⟩ := plan
  change count = 1 at one
  subst count
  exact single_block_no_knots blocks

theorem root_knots_empty : (actualPartitions base ep sorted inside h).blocks.knots = ∅ :=
  (actualPartitions base ep sorted inside h).noKnots_of_one (root_count_one base ep sorted inside)

theorem leaf_probes_agree (p q : ProbeIndex L h Color)
    (same : (canonicalPartition base ep sorted inside 0 (Nat.zero_le h)).block p =
      (canonicalPartition base ep sorted inside 0 (Nat.zero_le h)).block q) :
    (fun c => (probe (p.1,c) : ℝ)) = (fun c => (probe (q.1,c) : ℝ)) := by
  have e := congrArg Fin.val same
  change p.1.val / L ^ 0 = q.1.val / L ^ 0 at e
  simp only [pow_zero, Nat.div_one] at e
  rw [Fin.ext e]

theorem TimePartition.cast_block {P : Type} {time : P → ℝ} {left right : TimePartition time}
    (e : left = right) (p : P) :
    Fin.cast (congrArg TimePartition.count e) (left.block p) = right.block p := by
  subst right
  rfl

/-- An actual site's continuation comes from the physical block used
in the preceding compiled stage. -/
def precedingSite {t : ℕ} (ht : t+1 ≤ h)
    (prior : TimePartition (fun p : ProbeIndex L h Color => (probe p : ℝ)))
    (matchPrior : prior = canonicalPartition base ep sorted inside t (by omega))
    (a : Fin (L^(h-(t+1)))) (s : Fin L) : Fin prior.count :=
  Fin.cast (congrArg TimePartition.count matchPrior).symm (siteBlock t ht a s)

theorem precedingSite_at {t : ℕ} (ht : t+1 ≤ h)
    (prior : TimePartition (fun p : ProbeIndex L h Color => (probe p : ℝ)))
    (matchPrior : prior = canonicalPartition base ep sorted inside t (by omega))
    (p : ProbeIndex L h Color) :
    precedingSite base ep sorted inside ht prior matchPrior (episodeBlock base (t+1) ht p.1)
      (episodeSite base t p.1) = prior.block p := by
  have e := TimePartition.cast_block matchPrior p
  unfold precedingSite
  apply Fin.ext
  change (siteBlock t ht (episodeBlock base (t+1) ht p.1) (episodeSite base t p.1)).val =
    (prior.block p).val
  rw [← episode_block_site base ht p.1]
  exact (congrArg Fin.val e).symm

end HirschJournal.Scheduler.Layout.Panel
