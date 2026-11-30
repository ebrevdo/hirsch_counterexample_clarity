import HirschJournal.ProbeTimes
import HirschJournal.ClockFloors

/-!
# Installing clock phases on the prescribed episodes (§3)

There is one pulse per episode for each color. Its rising interval surrounds
the color's probe. Its falling interval starts at the end of the episode and
finishes before the next episode begins. A single cap serves the whole slab.
-/

noncomputable section

open Set

namespace HirschJournal

/-- §3. Each clock is bounded by its value at the right endpoint of the slab. -/
theorem ClockFloors.Jumps.monotone_value {K : Type} [Fintype K] (jumps : Jumps K) : Monotone jumps.value := by
  intro x y le
  apply add_le_add le_rfl
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub_right le _) le_rfl) (jumps.nonneg i))

/-- §3. A single cap is high enough for every floor in the driver. -/
theorem ClockFloors.exists_cap {C K : Type} [Fintype C] [Fintype K] (floor : C → Bool → Jumps K) :
    ∃ cap : ℝ, 0 ≤ cap ∧ ∀ c b x, x ≤ 1 → (floor c b).value x ≤ cap := by
  obtain ⟨M,bound⟩ := Finite.bddAbove_range (fun p : C × Bool => (floor p.1 p.2).value 1)
  refine ⟨max 0 M,le_max_left ..,fun c b x hx => ?_⟩
  exact (((floor c b).monotone_value hx).trans (bound (mem_range_self (c,b)))).trans (le_max_right ..)

/-- §3. Both phases, including the ends of each episode, are realized by
the same convex floors on all episodes of that color. -/
theorem ProbeBands.exists_floors {I C : Type} [Fintype I] (ep : I → Episode)
    (sep : Episode.Separated ep) (bands : ProbeBands (I × C))
    (inside : ∀ i c, (ep i).left < bands.center (i,c)-3*bands.width ∧
      bands.center (i,c)+3*bands.width < (ep i).right) {M : ℝ} (positive : 0 ≤ M) :
    ∃ floor : C → Bool → ClockFloors.Jumps (I × Bool),
      ∀ i c x, x ∈ (ep i).passage.interval →
        (x ≤ (bands.center (i,c):ℝ)-bands.width →
          (floor c false).value x - (floor c true).value x = 0) ∧
        ((bands.center (i,c):ℝ)+bands.width ≤ x →
          (floor c false).value x - (floor c true).value x = M) := by
  obtain ⟨d,hd,_,apart⟩ := Episode.exists_reset_width ep sep
  have width : (0:ℝ) < bands.width := by exact_mod_cast bands.positive
  have reset : (0:ℝ) < d := by exact_mod_cast hd
  have left (i c) : ((ep i).left:ℝ) < (bands.center (i,c):ℝ)-3*bands.width := by exact_mod_cast (inside i c).1
  have right (i c) : (bands.center (i,c):ℝ)+3*bands.width < (ep i).right := by exact_mod_cast (inside i c).2
  let pulse (c : C) (i : I) : ClockFloors.Pulse :=
    { start := (bands.center (i,c):ℝ)-bands.width
      stop := (bands.center (i,c):ℝ)+bands.width
      reset := (ep i).right
      finish := ((ep i).right:ℝ)+d
      rise := by linarith
      plateau := by linarith [right i c]
      fall := by linarith }
  refine ⟨fun c => ClockFloors.floor (pulse c) M positive,?_⟩
  intro i c x hx
  change ((ep i).left:ℝ) ≤ x ∧ x ≤ (ep i).right at hx
  have isolated (j) (ne : j ≠ i) : x ≤ (pulse c j).start ∨ (pulse c j).finish ≤ x := by
    rcases apart i j ne.symm with before | after
    · left
      change x ≤ (bands.center (j,c):ℝ)-bands.width
      have gap : ((ep i).right:ℝ)+d < (ep j).left := by exact_mod_cast before
      linarith [left j c,hx.2]
    · right
      have gap : ((ep j).right:ℝ)+d < (ep i).left := by exact_mod_cast after
      exact gap.le.trans hx.1
  rw [ClockFloors.single_episode (pulse c) M positive i x isolated]
  exact ⟨fun h => (pulse c i).before M h,fun h => (pulse c i).high M ⟨h,hx.2⟩⟩

end HirschJournal
