import HirschJournal.ModuleRows
import HirschJournal.NativeSupport

/-!
# Geometric supports of the scheduler rows (§§4, 6)

The support bounds use the actual linear forms in `ModuleRows`. The price
pair is shared by the two colors when a propagated output is paired.
-/

noncomputable section

namespace HirschJournal.Scheduler

open SupportCount

variable {L C D : Type} [Fintype L] [Fintype C] [Fintype D]
  [DecidableEq (Coord L C D)] [DecidableEq D]

omit [DecidableEq D] in
/-- The direct `F` output uses its width and colored entry. -/
theorem direct_f_support (i : L) (c : C) :
    support (F (D := D) i c) ⊆ {wCoord i, fCoord i c} := by
  let origin : OutputOrigin (Coord L C D) C := .f (wCoord i) (fCoord i)
  exact origin.support_subset_charge c

omit [DecidableEq D] in
/-- The direct `G` output uses its price pair and colored entry. -/
theorem direct_g_support (i : L) (c : C) :
    support (G (D := D) i c) ⊆ {wCoord i, pCoord i, gCoord i c} := by
  let origin : OutputOrigin (Coord L C D) C := .g (wCoord i) (pCoord i) (gCoord i)
  exact origin.support_subset_charge c

omit [DecidableEq D] in
/-- The two common entries are the entire support of the price form. -/
theorem price_support (i : L) : support (P (C := C) (D := D) i) ⊆ {wCoord i, pCoord i} := by
  apply (support_add _ _).trans
  unfold W
  rw [support_proj, support_proj]
  simp

omit [Fintype L] [Fintype C] [Fintype D] in
private theorem childProjection_single (child : D) :
    childProjection (L := L) (C := C) (Pi.single (childCoord child) (1 : ℝ)) = Pi.single child (1 : ℝ) := by
  funext idx
  change Pi.single (M := fun _ : Coord L C D => ℝ) (childCoord child) 1 (childCoord idx) =
    Pi.single (M := fun _ : D => ℝ) child 1 idx
  by_cases h : child = idx
  · subst idx
    simp
  · have hn : childCoord (L := L) (C := C) child ≠ childCoord idx := by
      simpa [childCoord] using h
    rw [Pi.single_eq_of_ne (Ne.symm hn), Pi.single_eq_of_ne (Ne.symm h)]

omit [Fintype L] [Fintype C] [Fintype D] [DecidableEq D] in
private theorem childProjection_single_other (entry : Coord L C D)
    (h : ∀ child : D, childCoord child ≠ entry) :
    childProjection (Pi.single entry (1 : ℝ)) = 0 := by
  funext child
  change Pi.single (M := fun _ : Coord L C D => ℝ) entry 1 (childCoord child) = 0
  exact Pi.single_eq_of_ne (h child) 1

/-- Inserting a child form in the parent retains precisely the child entries
that it used. -/
theorem support_child (form : Form D) :
    support (form.comp (childProjection (L := L) (C := C))) = (support form).image childCoord := by
  classical
  ext entry
  by_cases he : ∃ child : D, childCoord child = entry
  · obtain ⟨child, rfl⟩ := he
    rw [mem_support]
    change form (childProjection (Pi.single (childCoord child) (1 : ℝ))) ≠ 0 ↔ _
    rw [childProjection_single, ← mem_support]
    constructor
    · exact fun hx => Finset.mem_image.mpr ⟨child, hx, rfl⟩
    · rintro hx
      obtain ⟨other, hother, h⟩ := Finset.mem_image.mp hx
      have heq : other = child := by simpa [childCoord] using h
      exact heq ▸ hother
  · have hn : ∀ child : D, childCoord child ≠ entry := fun x h => he ⟨x, h⟩
    rw [mem_support]
    change form (childProjection (Pi.single entry (1 : ℝ))) ≠ 0 ↔ _
    rw [childProjection_single_other entry hn, map_zero]
    exact iff_of_false (fun h => h rfl) (fun hx => by
      obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hx
      exact hn c hc)

namespace ModuleData

variable {K T S B : Type} (data : ModuleData L C D K T S B)

/-- The actual propagated `Y` form adds the parent's price pair to the child
support. -/
theorem propagated_support (k : K) (c : C) : support (data.propagated k c) ⊆
    {wCoord (data.attach k), pCoord (data.attach k)} ∪ (support (data.output k c)).image childCoord := by
  unfold propagated
  apply (support_add _ _).trans
  refine Finset.union_subset_union (price_support _) ?_
  exact (support_smul _ _).trans (support_child _).subset

/-- The actual `Y` pair row uses one copy of the parent's price pair and the
union of the two child supports. -/
theorem yPair_support (k : K) (pair : ColorPair C) : support (data.normal (.yPair k pair)) ⊆
    {wCoord (data.attach k), pCoord (data.attach k)} ∪
      ((support (data.output k pair.val.1)).image childCoord ∪
        (support (data.output k pair.val.2)).image childCoord) := by
  change support (data.propagated k pair.val.1 + data.propagated k pair.val.2) ⊆ _
  apply (support_add _ _).trans
  intro entry he
  rcases Finset.mem_union.mp he with h | h
  · rcases Finset.mem_union.mp (data.propagated_support k pair.val.1 h) with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
  · rcases Finset.mem_union.mp (data.propagated_support k pair.val.2 h) with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)

omit [DecidableEq D] in
/-- Ordinary price tests use two common coordinates per label. -/
theorem price_row_support_count (test : T) : (support (data.normal (.price test))).card ≤ 2 * Fintype.card L := by
  classical
  let footprint : Finset (Coord L C D) := Finset.univ.biUnion fun i : L => {wCoord i, pCoord i}
  have hsub : support (data.normal (.price test)) ⊆ footprint := by
    change support (∑ i : L, data.testWeight test i • P i) ⊆ footprint
    apply (support_sum Finset.univ _).trans
    intro x hx
    obtain ⟨i, hi, hx'⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨i, hi, price_support i (support_smul _ _ hx')⟩
  apply (Finset.card_le_card hsub).trans
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _ : L, 2 := Finset.sum_le_sum (fun i _ => (Finset.card_insert_le _ _).trans (by simp))
    _ = _ := by simp [Nat.mul_comm]

omit [DecidableEq D] in
/-- Signal tests use one width coordinate per label. -/
theorem signal_row_support_count (test : S) : (support (data.normal (.signal test))).card ≤ Fintype.card L := by
  classical
  let footprint : Finset (Coord L C D) := Finset.univ.image wCoord
  have hsub : support (data.normal (.signal test)) ⊆ footprint := by
    change support (∑ i : L, data.signalWeight test i • W i) ⊆ footprint
    apply (support_sum Finset.univ _).trans
    intro x hx
    obtain ⟨i, hi, hx'⟩ := Finset.mem_biUnion.mp hx
    have hh := support_smul _ _ hx'
    change x ∈ support (projection (wCoord i)) at hh
    rw [support_proj, Finset.mem_singleton] at hh
    exact Finset.mem_image.mpr ⟨i, hi, hh.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

end ModuleData
end HirschJournal.Scheduler
