import HirschJournal.PathPieces
import HirschJournal.PolygonFamily

/-!
# Charging the actual reading of a tangent window (§3)

The affine forms used here are the slacks of the installed rows. A midpoint
certifier may differ from piece to piece. The sorted original breaks and the
strict integer-piece count show that the full crossing costs the outer passage
at least one break for every break forced by the input episodes.
-/

noncomputable section

open Set AffineMap
open scoped BigOperators

namespace HirschJournal.FixedPolygon.Packet

variable {allowance : ℕ}

variable {Γ Δ : Type} {h d : ℕ} {Y : Type} [Fintype Y]
variable (inner : System Δ d) (packet : Packet inner.Coord Y)

def reading (target : Target) (Q j : ℕ) (ε : ℝ) (p : Point Y) : Point inner.Coord :=
  target.read Q j (packet.minima p) (fun i => packet.minimum (.inl i) p) ε

/-- §3. The single straight chord between the endpoint readings qualifies
whenever the installed packet rows hold at the outer endpoints and the reading
of their outer midpoint qualifies. -/
theorem actual_chord (target : Target) {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q)
    {ε : ℝ} (eps : 0 < ε) (normalized : ∀ r, (inner.rows r).totalWeight = 1)
    (small : ∀ r, |4*ε*(inner.rows r).bound.linear 1| ≤ 1/8) (p q : Point Y)
    (feasible : ∀ r c, let row := packet.row target start stop ε (inner.rows r) (small r) c
      0 ≤ row.slack p ∧ 0 ≤ row.slack q)
    (mid : inner.qualifiesAt allowance (packet.reading inner target Q j ε (lineMap p q (1/2 : ℝ)))) :
    segment ℝ (packet.reading inner target Q j ε p) (packet.reading inner target Q j ε q) ⊆
      {x | inner.qualifiesAt allowance x} := by
  classical
  let rows r := packet.row target start stop ε (inner.rows r) (small r)
  let expansion r := range (fun c => EntryList.rowSlack (rows r c))
  obtain ⟨U,instU,cert⟩ := mid
  let _ := instU
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨U,instU,certifies_chord_of_least_slack U (packet.reading inner target Q j ε) eps
    expansion ?_ ?_ cert ht⟩
  · intro r s _
    dsimp only [expansion]
    rw [← range_comp']
    exact packet.scaled_reading_is_least target start stop eps (inner.rows r) (normalized r)
      (small r) (lineMap p q s)
  · rintro r _ ⟨c,rfl⟩
    exact feasible r c

end HirschJournal.FixedPolygon.Packet

namespace HirschJournal.System

variable {allowance : ℕ}

variable {Γ Δ : Type} {h d : ℕ}

/-- §3, the full-input alternative of a selected passage. The numerical cost
uses the actual hard input, the actual packet rows of the driver, and the
pointwise certificates furnished by its window kernel lift. -/
theorem charge_packet_window {outer : System Γ h} {inner : System Δ d}
    (packet : FixedPolygon.Packet inner.Coord outer.Coord) (target : FixedPolygon.Target)
    {Q j n D : ℕ} (start : 0 < j) (stop : j ≤ 3*Q) {ε : ℝ} (eps : 0 < ε)
    (normalized : ∀ r, (inner.rows r).totalWeight = 1)
    (small : ∀ r, |4*ε*(inner.rows r).bound.linear 1| ≤ 1/8)
    (installed : ∀ r c, ∃ k, outer.rows k = packet.row target start stop ε (inner.rows r) (small r) c)
    {episodes : Fin n → Episode} (hard : inner.Hard episodes D allowance) (sep : Episode.Separated episodes)
    {p : Passage} (path : outer.Path p allowance)
    (valid : ∀ t ∈ p.interval, inner.qualifiesAt allowance (packet.reading inner target Q j ε (path.point t)))
    (ends : let read := packet.reading inner target Q j ε
      ((read (path.point p.left)).1 ≤ 0 ∧ 1 ≤ (read (path.point p.right)).1) ∨
      ((read (path.point p.right)).1 ≤ 0 ∧ 1 ≤ (read (path.point p.left)).1)) :
    n*D ≤ p.breakCount path.breaks := by
  apply charge_reading hard sep path _ ends
  intro part sub noBreak
  obtain ⟨f,hf⟩ := path.affine part sub noBreak
  have l : part.left ∈ part.interval := ⟨le_rfl,part.left_lt_right.le⟩
  have r : part.right ∈ part.interval := ⟨part.left_lt_right.le,le_rfl⟩
  have included := Icc_subset_Icc sub.1 sub.2
  have okay (t : ℝ) (ht : t ∈ part.interval) : Feasible outer.rows (path.point t) := by
    obtain ⟨_,_,f,_,_⟩ := path.qualifying t (included ht)
    exact f
  apply packet.actual_chord inner target start stop eps normalized small
  · intro row c
    obtain ⟨idx,eq⟩ := installed row c
    exact ⟨eq ▸ okay _ l idx,eq ▸ okay _ r idx⟩
  · let m := lineMap part.left part.right (1/2 : ℝ)
    have half : (1/2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have hm : m ∈ part.interval := by
      rw [Passage.interval,← segment_eq_Icc part.left_lt_right.le]
      exact lineMap_mem_segment ℝ _ _ half
    have middle := valid m (included hm)
    rw [hf hm,f.apply_lineMap,← hf l,← hf r] at middle
    exact middle

end HirschJournal.System
