import HirschJournal.ProbeTimes

/-!
# The ordered time sites supplied to the scheduler (§§3–4)

The incoming list can have any size up to the reserved capacity P. Dummy
episodes fit below its first left endpoint, including when the input is
empty. Sorting the combined list preserves each original episode exactly.
Within each episode distinct rational probes can then be assigned to all
the colors.
-/

noncomputable section

open Set

namespace HirschJournal.Episode

/-- §§3–4. Pad an arbitrary separated list to the reserved size and sort it
on the physical time axis. The embedding records each original episode. -/
theorem pad_ordered {n P : ℕ} (parent : Fin n → Episode) (sep : Separated parent) (room : n ≤ P) :
    ∃ (ep : Fin P → Episode) (embed : Fin n ↪ Fin P),
      (∀ i j, i < j → (ep i).right < (ep j).left) ∧ ∀ i, ep (embed i) = parent i := by
  classical
  let lefts := insert 1 (Finset.univ.image (fun i => (parent i).left))
  let nonempty : lefts.Nonempty := Finset.insert_nonempty ..
  let δ := lefts.min' nonempty
  have positive : 0 < δ := by
    rcases Finset.mem_insert.mp (lefts.min'_mem nonempty) with one | member
    · change 0 < lefts.min' nonempty; rw [one]; norm_num
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp member
      exact (parent i).positive.trans_le eq.le
  have before (i) : δ ≤ (parent i).left := lefts.min'_le _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have leOne : δ ≤ 1 := lefts.min'_le _ (Finset.mem_insert_self ..)
  let m := P-n
  let step := δ/(2*(m:ℚ)+2)
  have stepPos : 0 < step := div_pos positive (by positivity)
  have last : (2*(m:ℚ)+2)*step = δ := by
    dsimp [step]
    field_simp
  let lo (i : Fin m) := (2*(i.val:ℚ)+1)*step
  let hi (i : Fin m) := (2*(i.val:ℚ)+2)*step
  have below (i : Fin m) : hi i < δ := by
    have bound : (i.val:ℚ)<m := by exact_mod_cast i.isLt
    rw [← last]
    exact mul_lt_mul_of_pos_right (by linarith) stepPos
  let dummy (i : Fin m) : Episode := ⟨lo i,hi i, by dsimp [lo]; positivity,
    mul_lt_mul_of_pos_right (by linarith) stepPos,(below i).trans_le leOne⟩
  let whole : Fin n ⊕ Fin m → Episode := Sum.elim parent dummy
  have dummyBefore (i j : Fin m) (ij : i < j) : (dummy i).right < (dummy j).left := by
    have gap : (i.val:ℚ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from ij)
    exact mul_lt_mul_of_pos_right (by linarith) stepPos
  have apart : Separated whole := by
    rintro (i|i) (j|j) ne
    · exact sep (fun h => ne (congrArg Sum.inl h))
    · exact Or.inr ((below j).trans_le (before i))
    · exact Or.inl ((below i).trans_le (before j))
    · exact (lt_or_gt_of_ne (fun eq => ne (congrArg Sum.inr eq))).imp (dummyBefore i j) (dummyBefore j i)
  obtain ⟨order,sorted⟩ := ordered_list whole (fun _ _ ne => apart ne)
  have size : Fintype.card (Fin n ⊕ Fin m) = P := by
    simp only [Fintype.card_sum,Fintype.card_fin]; dsimp [m]; omega
  let names := (finCongr size.symm).trans order
  let label (i : Fin n) := names.symm (.inl i)
  refine ⟨whole ∘ names,⟨label,fun _ _ eq => Sum.inl_injective (names.symm.injective eq)⟩,?_,?_⟩
  · intro i j ij
    exact sorted _ _ ij
  · intro i
    change whole (names (names.symm (.inl i))) = parent i
    rw [names.apply_symm_apply]; rfl

/-- §3. Distinct rational probe times for all colors, strictly between the
endpoints of the assigned episode. The choice also works for a single color. -/
theorem interior_probes {I C : Type} [Fintype C] (ep : I → Episode) (sep : Separated ep) :
    ∃ probe : I × C → ℚ, Function.Injective probe ∧
      ∀ i c, (ep i).left < probe (i,c) ∧ probe (i,c) < (ep i).right := by
  classical
  let den : ℚ := (Fintype.card C:ℚ)+1
  have pos : 0 < den := by dsimp [den]; positivity
  let name := Fintype.equivFin C
  let step i := ((ep i).right-(ep i).left)/den
  have good i : 0 < step i := div_pos (sub_pos.mpr (ep i).width) pos
  let center (i : I) (c : C) := (ep i).left + ((name c).val+1:ℚ)*step i
  have inside (i c) : (ep i).left < center i c ∧ center i c < (ep i).right := by
    have less : ((name c).val:ℚ) < Fintype.card C := by exact_mod_cast (name c).isLt
    have width : den * step i = (ep i).right-(ep i).left := by
      dsimp only [step]
      field_simp
    have bound := mul_lt_mul_of_pos_right (show ((name c).val+1:ℚ) < den by dsimp [den]; linarith) (good i)
    dsimp only [center]
    constructor
    · exact lt_add_of_pos_right _ (mul_pos (by positivity) (good i))
    · linarith
  refine ⟨fun (i,c) => center i c,?_,inside⟩
  rintro ⟨i,c⟩ ⟨j,b⟩ eq
  change center i c = center j b at eq
  have ij : i = j := by
    by_contra ne
    rcases sep ne with before | before <;> linarith [(inside i c).1,(inside i c).2,(inside j b).1,(inside j b).2]
  subst j
  have idx : ((name c).val:ℚ)+1 = (name b).val+1 := by
    apply mul_right_cancel₀ (good i).ne'
    exact add_left_cancel eq
  have same : (name c).val = (name b).val := by exact_mod_cast (add_right_cancel idx)
  exact Prod.ext rfl (name.injective (Fin.ext same))

end HirschJournal.Episode
