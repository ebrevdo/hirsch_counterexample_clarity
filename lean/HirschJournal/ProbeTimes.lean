import HirschJournal.PhysicalEpisodes

/-!
# Rational probe bands inside arbitrary parent episodes (§3)

The construction works for any prescribed interior probes. A single rational
width obeys all the local upper bounds and separates all probe bands. The same
finite-minimum argument leaves room for the clock to reset between episodes.
-/

noncomputable section

namespace HirschJournal

private theorem small_width {I : Type} [Fintype I] (radius : I → ℚ) (positive : ∀ i, 0 < radius i) :
    ∃ w : ℚ, 0 < w ∧ ∀ i, 6*w < radius i := by
  classical
  let values := insert 1 (Finset.univ.image radius)
  have nonempty : values.Nonempty := Finset.insert_nonempty ..
  let least := values.min' nonempty
  have good : 0 < least := by
    change 0 < values.min' nonempty
    obtain one | r := Finset.mem_insert.mp (values.min'_mem nonempty)
    · rw [one]; norm_num
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp r
      exact eq ▸ positive i
  refine ⟨least/12,by positivity,?_⟩
  intro i
  have bounds := values.min'_le (radius i) (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  change least ≤ radius i at bounds
  linarith

/-- §3. The chosen width may have to respect a previous finite-normal
perturbation radius at every probe. All those radii may be prescribed here. -/
theorem ProbeBands.choose_inside {I : Type} [Fintype I] (ep : I → Episode)
    (center limit : I → ℚ) (inside : ∀ i, (ep i).left < center i ∧ center i < (ep i).right)
    (distinct : Function.Injective center) (limitPos : ∀ i, 0 < limit i) :
    ∃ bands : ProbeBands I, bands.center = center ∧
      ∀ i, (ep i).left < center i - 3*bands.width ∧
        center i + 3*bands.width < (ep i).right ∧ 3*bands.width < limit i := by
  classical
  let gap : I × I → ℚ := fun (i,j) => if i = j then 1 else |center i-center j|
  let margin i := min (limit i) (min (center i - (ep i).left) ((ep i).right - center i))
  have pos i : 0 < margin i :=
    lt_min (limitPos i) (lt_min (sub_pos.mpr (inside i).1) (sub_pos.mpr (inside i).2))
  have apart (v : I × I) : 0 < gap v := by
    rcases v with ⟨i,j⟩
    by_cases eq : i = j
    · simp [gap,eq]
    · simp [gap,eq,abs_pos,sub_ne_zero.mpr (distinct.ne eq)]
  obtain ⟨w,hw,bounds⟩ := small_width (Sum.elim margin gap) (by rintro (i|v); exacts [pos i,apart v])
  have fits (i : I) := bounds (Sum.inl i)
  change ∀ i, 6*w < margin i at fits
  have inner (i : I) : (ep i).left < center i - 3*w ∧ center i + 3*w < (ep i).right ∧ 3*w < limit i := by
    obtain ⟨localLimit,low,high⟩ := lt_min_iff.mp (fits i) |>.imp_right lt_min_iff.mp
    exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨{ center := center, width := w, positive := hw
            leftInside := fun i => (ep i).positive.trans (inner i).1
            rightInside := fun i => (inner i).2.1.trans (ep i).interior
            separated := ?_ },rfl,inner⟩
  intro i j ne
  have hg := bounds (Sum.inr (i,j))
  change 6*w < gap (i,j) at hg
  simp only [gap,ne,ite_false,lt_abs] at hg
  rcases hg with left|right
  · right; linarith
  · left; linarith

namespace Episode

/-- §3. Reserve a reset interval immediately after every episode. None
of these intervals extends into the next episode. -/
theorem exists_reset_width {I : Type} [Fintype I] (ep : I → Episode) (sep : Separated ep) :
    ∃ d : ℚ, 0 < d ∧ (∀ i, (ep i).right + d < 1) ∧
      ∀ i j, i ≠ j → (ep i).right + d < (ep j).left ∨ (ep j).right + d < (ep i).left := by
  classical
  let gap : I × I → ℚ := fun (i,j) =>
    if (ep i).right < (ep j).left then (ep j).left - (ep i).right else 1
  obtain ⟨d,hd,bounds⟩ := small_width (Sum.elim (fun i => 1-(ep i).right) gap) (by
    rintro (i|⟨i,j⟩)
    · exact sub_pos.mpr (ep i).interior
    · by_cases left : (ep i).right < (ep j).left
      · simp [gap,left]
      · simp [gap,left])
  have endGap (i j : I) (lr : (ep i).right < (ep j).left) : (ep i).right + d < (ep j).left := by
    have b := bounds (Sum.inr (i,j))
    change 6*d < gap (i,j) at b
    simp only [gap,lr,ite_true] at b
    linarith
  refine ⟨d,hd,fun i => ?_,fun i j ne => (sep ne).imp (endGap i j) (endGap j i)⟩
  have b := bounds (Sum.inl i)
  change 6*d < 1-(ep i).right at b
  linarith

end Episode
end HirschJournal
