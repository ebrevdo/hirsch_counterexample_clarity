import HirschJournal.CapFromStages

/-!
# Using a window crossing in the stage recursion (§§2–3)

Sort the actual interior breaks of the outer passage together with its ends.
There is exactly one more piece than interior breaks. The midpoint certificate
from a window can therefore be used piece by piece with no loss in the break
count. The input time can traverse the slab in either direction.
-/

noncomputable section

open Set AffineMap

namespace HirschJournal.Passage

/-- §3. Canonical affine pieces for an outer passage. -/
theorem sorted_breaks (p : Passage) (breaks : Finset ℝ) :
    ∃ knot : Fin (p.breakCount breaks + 1 + 1) → ℝ, StrictMono knot ∧
      knot 0 = p.left ∧ knot (Fin.last (p.breakCount breaks+1)) = p.right ∧
      ∀ i : Fin (p.breakCount breaks+1), ∀ t ∈ breaks,
        ¬ (knot i.castSucc < t ∧ t < knot i.succ) := by
  classical
  let knots := insert p.left (insert p.right (p.interiorBreaks breaks))
  have mem (t : ℝ) : t ∈ knots ↔ t = p.left ∨ t = p.right ∨ t ∈ breaks ∧ t ∈ p.interior := by
    simp [knots,mem_interiorBreaks]
  have size : knots.card = p.breakCount breaks+1+1 := by
    have l : p.left ∉ insert p.right (p.interiorBreaks breaks) := by
      simp [p.left_lt_right.ne,Passage.interior,mem_interiorBreaks]
    have r : p.right ∉ p.interiorBreaks breaks := by simp [Passage.interior,mem_interiorBreaks]
    simp [knots,Finset.card_insert_of_notMem l,Finset.card_insert_of_notMem r,breakCount]
  let iso := knots.orderIsoOfFin size
  let knot (i : Fin (p.breakCount breaks+1+1)) := (iso i).val
  have mono : StrictMono knot := fun _ _ lt => iso.strictMono lt
  have bounds (i) : knot i ∈ p.interval := by
    rcases (mem _).mp (iso i).property with l|r|h
    · change knot i = p.left at l
      rw [l]; exact ⟨le_rfl,p.left_lt_right.le⟩
    · change knot i = p.right at r
      rw [r]; exact ⟨p.left_lt_right.le,le_rfl⟩
    · exact ⟨h.2.1.le,h.2.2.le⟩
  have at_knot (t : ℝ) (ht : t ∈ knots) : ∃ i, knot i = t := by
    obtain ⟨i,hi⟩ := iso.surjective ⟨t,ht⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  obtain ⟨li,hl⟩ := at_knot _ ((mem _).mpr (Or.inl rfl))
  obtain ⟨ri,hr⟩ := at_knot _ ((mem _).mpr (Or.inr (Or.inl rfl)))
  refine ⟨knot,mono,le_antisymm ((mono.monotone (Fin.zero_le li)).trans hl.le) (bounds 0).1,
    le_antisymm (bounds _).2 (hr.ge.trans (mono.monotone (Fin.le_last ri))),?_⟩
  intro i t ht ⟨lo,hi⟩
  have inside : t ∈ p.interior := ⟨(bounds _).1.trans_lt lo,hi.trans_le (bounds _).2⟩
  obtain ⟨j,eq⟩ := at_knot _ ((mem _).mpr (Or.inr (Or.inr ⟨ht,inside⟩)))
  have l := mono.lt_iff_lt.mp (lo.trans_le eq.ge)
  have r := mono.lt_iff_lt.mp (eq.le.trans_lt hi)
  change i.val < j.val at l
  change j.val < i.val+1 at r
  omega

end HirschJournal.Passage

namespace HirschJournal.System

variable {allowance : ℕ}

variable {Γ Δ : Type} {h d : ℕ}

/-- §3. Transfer a one-chord reading to a bound on the number of breaks of
the original qualifying passage. Its endpoint readings may bracket the slab
in either order. The midpoint certificates are supplied by the selected
resource or clock window. -/
theorem charge_reading {outer : System Γ h} {inner : System Δ d} {n D : ℕ}
    {episodes : Fin n → Episode} (hard : inner.Hard episodes D allowance) (sep : Episode.Separated episodes)
    {p : Passage} (path : outer.Path p allowance) (read : Point outer.Coord → Point inner.Coord)
    (ends : ((read (path.point p.left)).1 ≤ 0 ∧ 1 ≤ (read (path.point p.right)).1) ∨
      ((read (path.point p.right)).1 ≤ 0 ∧ 1 ≤ (read (path.point p.left)).1))
    (chord : ∀ part : Passage, part.Within p → part.breakCount path.breaks = 0 →
      segment ℝ (read (path.point part.left)) (read (path.point part.right)) ⊆ {x | inner.qualifiesAt allowance x}) :
    n*D ≤ p.breakCount path.breaks := by
  classical
  let len := p.breakCount path.breaks + 1
  obtain ⟨knot,mono,first,last,consecutive⟩ := p.sorted_breaks path.breaks
  let node (i : Fin (len+1)) := read (path.point (knot i))
  have good (i : Fin len) : segment ℝ (node i.castSucc) (node i.succ) ⊆ {x | inner.qualifiesAt allowance x} := by
    let part : Passage := ⟨knot i.castSucc,knot i.succ,mono Fin.castSucc_lt_succ⟩
    apply chord part
    · exact ⟨first.ge.trans (mono.monotone (Fin.zero_le _)),(mono.monotone (Fin.le_last _)).trans last.le⟩
    · rw [Passage.breakCount,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
      intro t ht
      obtain ⟨hb,inside⟩ := Passage.mem_interiorBreaks.mp ht
      exact consecutive i t hb inside
  obtain ⟨innerPath,start,finish,count⟩ := unit_path_at allowance (s := inner) (Nat.succ_pos _) node good
  let unit := unitDomain len (Nat.succ_pos _)
  have e0 : innerPath.time unit.left = (read (path.point p.left)).1 := by
    change (innerPath.point 0).1 = _
    rw [start]
    simp [node,first]
  have e1 : innerPath.time unit.right = (read (path.point p.right)).1 := by
    change (innerPath.point len).1 = _
    rw [finish]
    simp [node,last,len]
  have slab : ∃ sub : Passage, sub.Within unit ∧ sub.Crosses innerPath.time ⟨0,1,zero_lt_one⟩ := by
    have a : unit.left ∈ unit.interval := ⟨le_rfl,unit.left_lt_right.le⟩
    have b : unit.right ∈ unit.interval := ⟨unit.left_lt_right.le,le_rfl⟩
    have continuous := continuous_fst.comp_continuousOn innerPath.continuous
    rcases ends with ⟨low,high⟩|⟨low,high⟩
    · exact Passage.trim_visits continuous a b (e0.le.trans low) (high.trans e1.ge)
    · exact Passage.trim_visits continuous b a (e1.le.trans low) (high.trans e0.ge)
  obtain ⟨sub,within,cross⟩ := slab
  have lower := charge_full hard (fun {_ _} ne => (sep ne).imp LT.lt.le LT.lt.le)
    (innerPath.trim within) cross.2
  have le : sub.breakCount innerPath.breaks ≤ unit.breakCount innerPath.breaks := by
    apply Finset.card_le_card
    intro t hsub
    obtain ⟨hb,hi⟩ := Passage.mem_interiorBreaks.mp hsub
    exact Passage.mem_interiorBreaks.mpr ⟨hb,Passage.interior_subset within hi⟩
  change n*D ≤ sub.breakCount innerPath.breaks at lower
  change unit.breakCount innerPath.breaks < p.breakCount path.breaks+1 at count
  omega

end HirschJournal.System
