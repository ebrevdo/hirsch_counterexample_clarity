import HirschJournal.Crossings
import HirschJournal.FixedPolygon

/-!
# Choosing the physical or decoded windows (§3)

The path parameter, physical time and tangent variable are three distinct
quantities. We first split in the tangent variable into disjoint triples.
Physical time selects a phase on each triple, or crosses one of the physical
input episodes. Either variable may run backward along the parameter.
-/

noncomputable section

namespace HirschJournal.Passage

open Set

def interval (p : Passage) := Icc p.left p.right

/-- §2. A crossing stays in the time interval and visits its ends in either order. -/
def Crosses (p : Passage) (f : ℝ → ℝ) (target : Passage) : Prop :=
  MapsTo f p.interval target.interval ∧
    (f p.left = target.left ∧ f p.right = target.right ∨
      f p.left = target.right ∧ f p.right = target.left)

theorem within_trans {p q r : Passage} (pq : p.Within q) (qr : q.Within r) : p.Within r :=
  ⟨qr.1.trans pq.1,pq.2.trans qr.2⟩

/-- §2. Visits anywhere on a passage enclosing the target interval give a genuine
subcrossing, independently of the order of the visits. -/
theorem trim_visits {p target : Passage} {f : ℝ → ℝ} (cont : ContinuousOn f p.interval)
    {lo hi : ℝ} (hlo : lo ∈ p.interval) (hhi : hi ∈ p.interval)
    (below : f lo ≤ target.left) (above : target.right ≤ f hi) :
    ∃ child : Passage, child.Within p ∧ child.Crosses f target := by
  have ne : lo ≠ hi := by
    intro he
    exact target.left_lt_right.not_ge (above.trans (he ▸ below))
  have choose (part : Passage) (inside : part.Within p)
      (enc : (f part.left ≤ target.left ∧ target.right ≤ f part.right) ∨
        (target.right ≤ f part.left ∧ f part.right ≤ target.left)) :
      ∃ child : Passage, child.Within p ∧ child.Crosses f target := by
    obtain ⟨out, sub, _, crosses⟩ := trimSeparatedEpisodes
      (cont.mono (Icc_subset_Icc inside.1 inside.2)) (fun _ : Fin 1 => target)
      (fun i j ne => (ne (Subsingleton.elim i j)).elim)
      (enc.elim (fun h => Or.inl ⟨fun _ => h.1, fun _ => h.2⟩)
        (fun h => Or.inr ⟨fun _ => h.2, fun _ => h.1⟩))
    exact ⟨out 0, within_trans (sub 0) inside, crosses 0⟩
  obtain h | h := lt_or_gt_of_ne ne
  · exact choose ⟨lo,hi,h⟩ ⟨hlo.1,hhi.2⟩ (Or.inl ⟨below,above⟩)
  · exact choose ⟨hi,lo,h⟩ ⟨hhi.1,hlo.2⟩ (Or.inr ⟨above,below⟩)

/-- §3. Trimming to a window contained in the triple preserves the physical phase. -/
theorem subwindow {p big small : Passage} {f : ℝ → ℝ} (cont : ContinuousOn f p.interval)
    (cross : p.Crosses f big) (nested : small.Within big) :
    ∃ part : Passage, part.Within p ∧ part.Crosses f small := by
  have left : p.left ∈ p.interval := ⟨le_rfl,p.left_lt_right.le⟩
  have right : p.right ∈ p.interval := ⟨p.left_lt_right.le,le_rfl⟩
  rcases cross.2 with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact trim_visits cont left right (hl ▸ nested.1) (hr ▸ nested.2)
  · exact trim_visits cont right left (hr ▸ nested.1) (hl ▸ nested.2)

end HirschJournal.Passage

namespace HirschJournal.FixedPolygon

open Set Passage

def windowPassage (j : ℕ) : Passage := ⟨(j : ℝ)-1/4, j+1/4, by linarith⟩
def triplePassage (i : ℕ) : Passage := ⟨3*(i : ℝ)+3/4, 3*(i : ℝ)+13/4, by linarith⟩

private theorem window_within (i : ℕ) (pos : Fin 3) :
    (windowPassage (3*i+pos+1)).Within (triplePassage i) := by
  have subset := window_subset_triple i pos
  let w := windowPassage (3*i+pos+1)
  change (triplePassage i).left ≤ w.left ∧ w.right ≤ (triplePassage i).right
  exact ⟨(subset (show w.left ∈ w.interval from ⟨le_rfl,w.left_lt_right.le⟩)).1,
    (subset (show w.right ∈ w.interval from ⟨w.left_lt_right.le,le_rfl⟩)).2⟩

/-- §3. The three full-input windows have different physical phases. -/
def phase (probe width : ℝ) (j : Fin 3) : Set ℝ :=
  if j = 0 then Iic (probe-width) else if j = 1 then Ici (probe+width)
  else Icc (probe-3*width) (probe+3*width)

/-- §3. A selected passage either stays in the appropriate phase across its
polygon window, or crosses an episode of the shared physical input. -/
def Selected (part : Passage) (i : ℕ) (time tangent : ℝ → ℝ) (probe width : ℝ)
    (early late : Passage) : Prop :=
  (∃ j : Fin 3, MapsTo time part.interval (phase probe width j) ∧
    part.Crosses tangent (windowPassage (3*i+j+1))) ∨
  part.Crosses time early ∨ part.Crosses time late

/-- §3, extracting the passages. Phase containment is tested on the entire
triple. If it fails in all three phases, continuity yields a physical crossing. -/
theorem select_from_triple {p early late : Passage} {time tangent : ℝ → ℝ} {i : ℕ}
    {probe width : ℝ} (ct : ContinuousOn time p.interval) (cw : ContinuousOn tangent p.interval)
    (cross : p.Crosses tangent (triplePassage i))
    (he : early.interval ⊆ Icc (probe-3*width) (probe-width))
    (hl : late.interval ⊆ Icc (probe+width) (probe+3*width)) :
    ∃ part : Passage, part.Within p ∧ Selected part i time tangent probe width early late := by
  obtain ⟨lo, hlo, minimum⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr p.left_lt_right.le) ct
  obtain ⟨hi, hhi, maximum⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr p.left_lt_right.le) ct
  have range : MapsTo time p.interval (Icc (time lo) (time hi)) :=
    fun _ ht => ⟨minimum ht,maximum ht⟩
  have chooseWindow (j : Fin 3) (ok : Icc (time lo) (time hi) ⊆ phase probe width j) :
      ∃ part : Passage, part.Within p ∧ Selected part i time tangent probe width early late := by
    obtain ⟨part, sub, chosen⟩ := subwindow cw cross (window_within i j)
    exact ⟨part,sub,Or.inl ⟨j,fun _ ht => ok (range (Icc_subset_Icc sub.1 sub.2 ht)),chosen⟩⟩
  have choosePhysical (ep : Passage) (fits : ep.interval ⊆ Icc (time lo) (time hi)) :
      ∃ part : Passage, part.Within p ∧ part.Crosses time ep :=
    trim_visits ct hlo hhi (fits ⟨le_rfl,ep.left_lt_right.le⟩).1 (fits ⟨ep.left_lt_right.le,le_rfl⟩).2
  rcases phase_or_overlap probe width (time lo) (time hi) with e | l | b | e | l
  · exact chooseWindow 0 (by simpa [phase] using e)
  · exact chooseWindow 1 (by simpa [phase] using l)
  · exact chooseWindow 2 (by simpa [phase] using b)
  · obtain ⟨part, sub, chosen⟩ := choosePhysical early (he.trans e)
    exact ⟨part,sub,Or.inr (Or.inl chosen)⟩
  · obtain ⟨part, sub, chosen⟩ := choosePhysical late (hl.trans l)
    exact ⟨part,sub,Or.inr (Or.inr chosen)⟩

/-- §3. A passage spanning the polygon yields Q selected portions with pairwise
disjoint parameter interiors, even when either time coordinate turns back. -/
theorem select_passages {Q : ℕ} {p early late : Passage} {time tangent : ℝ → ℝ}
    {probe width : ℝ} (ct : ContinuousOn time p.interval) (cw : ContinuousOn tangent p.interval)
    (ends : (tangent p.left ≤ 0 ∧ 3*(Q:ℝ)+1 ≤ tangent p.right) ∨
      (tangent p.right ≤ 0 ∧ 3*(Q:ℝ)+1 ≤ tangent p.left))
    (he : early.interval ⊆ Icc (probe-3*width) (probe-width))
    (hl : late.interval ⊆ Icc (probe+width) (probe+3*width)) :
    ∃ parts : Fin Q → Passage, (∀ i, (parts i).Within p) ∧
      Pairwise (fun i j => Disjoint (parts i).interior (parts j).interior) ∧
      ∀ i, Selected (parts i) i time tangent probe width early late := by
  let triples (i : Fin Q) := triplePassage i
  have bounds (i : Fin Q) : 0 ≤ (triples i).left ∧ (triples i).right ≤ 3*(Q:ℝ)+1 := by
    have hi : (i.val : ℝ) + 1 ≤ Q := by exact_mod_cast i.isLt
    dsimp [triples,triplePassage]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]
  obtain ⟨whole, within, disjoint, covers⟩ := Passage.trimSeparatedEpisodes cw triples
    (fun i j h => (lt_or_gt_of_ne h).elim (fun lt => Or.inl (triple_far_lt_near lt).le)
      (fun lt => Or.inr (triple_far_lt_near lt).le))
    (ends.elim (fun h => Or.inl ⟨fun i => h.1.trans (bounds i).1, fun i => (bounds i).2.trans h.2⟩)
      (fun h => Or.inr ⟨fun i => h.1.trans (bounds i).1, fun i => (bounds i).2.trans h.2⟩))
  choose parts sub selected using fun i => select_from_triple (i := (i : Fin Q).val)
    (ct.mono (Icc_subset_Icc (within i).1 (within i).2))
    (cw.mono (Icc_subset_Icc (within i).1 (within i).2)) (covers i) he hl
  exact ⟨parts,fun i => within_trans (sub i) (within i),
    fun i j ne => (disjoint ne).mono (interior_subset (sub i)) (interior_subset (sub j)),selected⟩

end HirschJournal.FixedPolygon
