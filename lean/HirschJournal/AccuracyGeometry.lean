import HirschJournal.AccuracyNumbers
import HirschJournal.MainFromGeometry
import HirschJournal.SignalPadding

/-!
# Fixed accuracy parameters for the actual stage induction (§6)

Each full input gets a canonical separated rational episode list.
The remaining numerical growth variable is the power of the already
fixed site count. Its height is positive after the first term.
-/

noncomputable section

namespace HirschJournal.StageBudget

open NativeStates Filter

/-- A separated rational episode for each index in a full input. -/
def fullEpisode {N : ℕ} (i : Fin N) : Episode :=
  ⟨(3*(i.val:ℚ)+1)/(3*(N:ℚ)+1), (3*(i.val:ℚ)+2)/(3*(N:ℚ)+1),
    by positivity, div_lt_div_of_pos_right (by linarith) (by positivity), by
      apply (div_lt_one (by positivity)).mpr
      have below : (i.val : ℚ)+1 ≤ N := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
      linarith⟩

theorem fullEpisodes_separated (N : ℕ) : Episode.Separated (fullEpisode (N := N)) := by
  intro i j ne
  have before (a b : Fin N) (strict : a < b) : (fullEpisode a).right < (fullEpisode b).left := by
    have between : (a.val : ℚ)+1 ≤ b.val := by exact_mod_cast (Nat.succ_le_of_lt strict)
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  exact (lt_or_gt_of_ne ne).imp (before i j) (before j i)

end HirschJournal.StageBudget

namespace HirschJournal.NativeStates.AccuracyNumbers

variable {r : ℕ} (numbers : AccuracyNumbers r)

abbrev labels := Label numbers.Index r (evaluationAlphabet r numbers.b)

instance : Nonempty numbers.labels :=
  ⟨(Classical.choice inferInstance,Classical.choice inferInstance,⟨0,by
    unfold evaluationAlphabet
    omega⟩)⟩

abbrev signalBudget : ℕ := Scheduler.Numerics.signalCap numbers.T (Fintype.card numbers.labels)

abbrev priceBudget : ℕ :=
  Fintype.card (Scheduler.Numerics.Test (Fin numbers.L) numbers.Index r)

abbrev ordinaryBudget : ℕ := 13 * Fintype.card numbers.labels + numbers.priceBudget

abbrev extraBudget : ℕ := 8 * Fintype.card numbers.labels + 4

end HirschJournal.NativeStates.AccuracyNumbers

namespace HirschJournal.StageBudget

open NativeStates Filter

/-- A genuinely uniform single-call geometry turns fixed accuracy
numbers into the eventual geometry used by the cap and main theorem. -/
theorem geometry_at_accuracy {k r : ℕ} (numbers : AccuracyNumbers r)
    (installed : ∀ h > 0, ∀ Q > 0, ∀ N (episodes : Fin N → Episode),
      Episode.Separated episodes →
      Geometry numbers.labels (numbers.L^h) Q h numbers.extraBudget numbers.signalBudget
        (numbers.ordinaryBudget+2*Fintype.card numbers.labels) episodes) :
    Nonempty (GeometryAtAccuracy k r) := by
  refine ⟨{
    Label := numbers.labels
    nonemptyLabels := Fintype.card_pos_iff.mpr inferInstance
    L := numbers.L
    largeL := numbers.large
    labelBudget := numbers.budget
    extra := numbers.extraBudget
    signal := numbers.signalBudget
    ordinary := numbers.ordinaryBudget+2*Fintype.card numbers.labels
    full := fun _ => fullEpisode
    separated := fun _ => fullEpisodes_separated _
    invokes := ?_ }⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  dsimp only
  let Q := numbers.L^j
  let h := (k+3)*j
  have P : numbers.L^h = Q^(k+2)*Q := by
    change numbers.L^((k+3)*j) = (numbers.L^j)^(k+2)*(numbers.L^j)
    rw [Nat.mul_comm (k+3) j,pow_mul]
    exact pow_succ (numbers.L^j) (k+2)
  change Geometry numbers.labels (Q^(k+2)*Q) Q h numbers.extraBudget numbers.signalBudget
    (numbers.ordinaryBudget+2*Fintype.card numbers.labels) fullEpisode
  rw [← P]
  exact installed h (by dsimp [h]; positivity) Q (Nat.pow_pos (by have := numbers.large; omega))
    (Q^(k+2)) fullEpisode (fullEpisodes_separated _)

end HirschJournal.StageBudget
