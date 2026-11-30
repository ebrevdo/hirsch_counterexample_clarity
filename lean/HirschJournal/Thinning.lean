import HirschJournal.Pins

/-!
# Appendix A.2. Conditional thinning after the search is revealed

A selected branch depends only on the coarser observations. On that
branch's previously successful rank coordinates, requiring the tighter
cutoff multiplies its probability by an independent product of cutoff
ratios. The proof uses the same finite rank grid for both laws.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.AppendixA2.RankGrid

variable {Key Site : Type} [Fintype Key] [Fintype (Key ⊕ Site)] {h : ℕ}
  (grid : RankGrid h) (permit : Site → ℝ) (permit_pos : ∀ j, 0 < permit j) (permit_le : ∀ j, permit j ≤ 1)
  {earlier later : ℕ} (order : earlier ≤ later) (later_le : later ≤ h + 1) (later_pos : 0 < grid.below later)

def rankPins (S : Finset Key) : Finset (Key ⊕ Site) := S.image Sum.inl

omit [Fintype Key] [Fintype (Key ⊕ Site)] in
private theorem rank_weight (S : Finset Key) (r : ℕ) (r_le : r ≤ h+1) (r_pos : 0 < grid.below r) :
    (grid.law permit permit_pos permit_le r r_le r_pos).weight (rankPins (Site := Site) S) =
      (grid.below r) ^ S.card := by
  have rankOdds (g : Key) : (grid.law permit permit_pos permit_le r r_le r_pos).odds (Sum.inl g) = grid.below r :=
    grid.rank_cdf r r_le
  simp only [Pins.weight, rankPins]
  rw [Finset.prod_image Sum.inl_injective.injOn]
  simp only [rankOdds, Finset.prod_const]

include order in
/-- Appendix A.2. The chance of finding a fully thinned `K`-key selection in
a bounded revealed search is at most `N ζ^K` times the old coverage
probability. The count and selection depend only on coarse observations. -/
theorem thinning_bound (select : ((Key ⊕ Site) → Fin (earlier+1) → Bool) → Finset (Finset Key))
    (oldCover : ((Key ⊕ Site) → Fin (earlier+1) → Bool) → Prop) (N K : ℕ)
    (size : ∀ obs S, S ∈ select obs → S.card = K)
    (number : ∀ obs, (select obs).card ≤ N)
    (needsOld : ∀ obs, (select obs).Nonempty → oldCover obs)
    (priorPins : ∀ x : Pins.Draw (Coordinate Key Site h), ∀ S,
      S ∈ select (fun i => observe earlier i (x i)) → ∀ g ∈ S, earlier ≤ (x (Sum.inl g) : Fin (h+1)).val) :
    let fresh : Pins (Key ⊕ Site) (Coordinate Key Site h) := grid.law permit permit_pos permit_le later later_le later_pos
    let ζ := grid.below later / grid.below earlier
    fresh.prob (fun x => ∃ S ∈ select (fun i => observe earlier i (x i)), fresh.present (rankPins S) x) ≤
      N * ζ^K * fresh.prob (fun x => oldCover (fun i => observe earlier i (x i))) := by
  intro fresh ζ
  have before_pos : 0 < grid.below earlier := later_pos.trans_le (grid.decreasing order)
  let old : Pins (Key ⊕ Site) (Coordinate Key Site h) :=
    grid.law permit permit_pos permit_le earlier (order.trans later_le) before_pos
  let revealed := fun x : Pins.Draw (Coordinate Key Site h) => select (fun i => observe earlier i (x i))
  let E := fun x : Pins.Draw (Coordinate Key Site h) => oldCover (fun i => observe earlier i (x i))
  let chosen := fun S x => S ∈ revealed x
  have ζnon : 0 ≤ ζ := div_nonneg later_pos.le before_pos.le
  have selected_pins (S : Finset Key) (x : Pins.Draw (Coordinate Key Site h)) (hs : chosen S x) :
      old.present (rankPins S) x := by
    intro i hi
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hi
    exact priorPins x S hs g hg
  have factor (S : Finset Key) : fresh.prob (fun x => chosen S x ∧ fresh.present (rankPins S) x) =
      fresh.prob (chosen S) * ζ ^ S.card := by
    have obs := grid.earlier_screen_given permit permit_pos permit_le order later_le later_pos
      (rankPins (Site := Site) S) (fun o => S ∈ select o)
    change old.given (chosen S) (rankPins S) = fresh.given (chosen S) (rankPins S) at obs
    have he : (fun x => chosen S x ∧ old.present (rankPins S) x) = chosen S := by
      funext x
      exact propext ⟨fun h => h.1, fun h => ⟨h,selected_pins S x h⟩⟩
    unfold Pins.given at obs
    rw [he] at obs
    have hEq := (div_eq_div_iff (old.weight_positive _).ne' (fresh.weight_positive _).ne').mp obs
    have hFresh : fresh.weight (rankPins S) = grid.below later ^ S.card := grid.rank_weight permit permit_pos permit_le S later later_le later_pos
    have hOld : old.weight (rankPins S) = grid.below earlier ^ S.card :=
      grid.rank_weight permit permit_pos permit_le S earlier (order.trans later_le) before_pos
    have hSame : old.prob (chosen S) = fresh.prob (chosen S) := rfl
    rw [hFresh, hOld, hSame] at hEq
    dsimp only [ζ]
    rw [div_pow, ← mul_div_assoc]
    apply (eq_div_iff (pow_pos before_pos _).ne').mpr
    exact hEq.symm
  have each (S : Finset Key) : fresh.prob (fun x => chosen S x ∧ fresh.present (rankPins S) x) =
      fresh.prob (chosen S) * ζ ^ K := by
    rw [factor]
    by_cases hs : S.card = K
    · rw [hs]
    · have no (x : Pins.Draw (Coordinate Key Site h)) : ¬chosen S x := fun h => hs (size _ _ h)
      simp [Pins.prob,Pins.mean,Pins.ind,no]
  have count : (∑ S : Finset Key, fresh.prob (chosen S)) ≤ (N:ℝ) * fresh.prob E := by
    simp only [Pins.prob, ← fresh.mean_sum, ← fresh.mean_scale]
    apply fresh.mean_mono
    intro x
    have equal : (∑ S : Finset Key, Pins.ind (chosen S) x) = ((revealed x).card : ℝ) := by
      simp only [Pins.ind,← Finset.sum_filter,chosen,Finset.sum_const,nsmul_eq_mul,mul_one]
      rw [Finset.filter_mem_eq_of_subset (Finset.subset_univ _)]
    rw [equal]
    by_cases hs : (revealed x).Nonempty
    · have old := needsOld _ hs
      have holds : E x := old
      rw [show Pins.ind E x = 1 from ite_eq_left holds,mul_one]
      exact Nat.cast_le.mpr (number _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp only [Finset.card_empty,Nat.cast_zero]
      exact mul_nonneg (by positivity) (by unfold Pins.ind; split <;> norm_num)
  calc
    _ ≤ ∑ S : Finset Key, fresh.prob (fun x => chosen S x ∧ fresh.present (rankPins S) x) := by
      apply le_trans _ (fresh.prob_union Finset.univ _)
      apply fresh.prob_mono
      rintro x ⟨S,hs,ht⟩
      exact ⟨S,Finset.mem_univ _,hs,ht⟩
    _ = (∑ S : Finset Key, fresh.prob (chosen S)) * ζ ^ K := by simp only [each,Finset.sum_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right count (pow_nonneg ζnon _)).trans_eq (by ring)

end HirschJournal.AppendixA2.RankGrid
