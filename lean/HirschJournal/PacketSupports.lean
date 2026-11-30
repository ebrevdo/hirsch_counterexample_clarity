import HirschJournal.DriverEntries
import HirschJournal.RequestFootprints

/-!
# Support of an actual expanded resource row (§6)

The transverse coefficient of the packet is a sum of nonnegative terms.
Only positively weighted target representatives and the two idle clocks
can appear in a resource target row.
-/

noncomputable section

open scoped BigOperators

namespace HirschJournal.FixedPolygon.Packet

variable {I Y : Type} [Fintype I] [Fintype Y]

/-- A positive packet coefficient occurs in some selected representative
whose packet weight is positive. -/
theorem row_positive_in_entry (packet : Packet I Y) (t : Target)
    {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q) (ε : ℝ) (input : BlockingRow I)
    (small : |4*ε*input.bound.linear 1| ≤ 1/8)
    (choice : ExpansionRows.Choices (t.packetWeights Q j ε input) packet.Entry)
    (i : Y) (pos : 0 < (packet.row t start stop ε input small choice).coefficients i) :
    ∃ k, 0 < t.packetWeights Q j ε input k ∧
      0 < ExpansionRows.coefficient (packet.entry k (ExpansionRows.fill choice k)) i := by
  rw [Packet.row_coeff] at pos
  have weights := t.packetWeights_nonneg start stop ε input small
  obtain ⟨k, _, positive⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun k _ => mul_nonneg (weights k) (packet.monotone k _ i))).mp pos
  rcases mul_pos_iff.mp positive with both | both
  · exact ⟨k, both.1, both.2⟩
  · exact ((weights k).not_gt both.1).elim

end HirschJournal.FixedPolygon.Packet

namespace HirschJournal.FixedPolygon.ColorLists

variable {Clock Client Y : Type} [Fintype Clock] [Fintype Client] [Fintype Y] [Nonempty Client]
variable (lists : ColorLists Clock Client Y)

private def clockFootprint [DecidableEq Y] (b : Bool) : Option Clock → Finset Y
  | none => ∅
  | some c => {lists.clock b c}

omit [Fintype Clock] [Fintype Client] [Nonempty Client] in
private theorem clockFootprint_count [DecidableEq Y] (b : Bool) (entry : Option Clock) :
    (lists.clockFootprint b entry).card ≤ 1 := by
  cases entry <;> simp [clockFootprint]

omit [Fintype Client] [Nonempty Client] in
private theorem clockFootprint_mem [DecidableEq Y] (b : Bool) (entry : Option Clock)
    (i : Y) (pos : 0 < ExpansionRows.coefficient ((EntryList.capped (lists.clock b) lists.cap).value entry) i) :
    i ∈ lists.clockFootprint b entry := by
  cases entry with
  | none => simp [EntryList.capped, ExpansionRows.coefficient] at pos
  | some c =>
    by_contra hn
    have hne : lists.clock b c ≠ i := fun he => hn (by simp [clockFootprint, he])
    simp [EntryList.capped, EntryList.coordinate_coeff, hne] at pos

/-- The actual expanded resource row uses the shared target footprint
and at most one coordinate from each idle clock. -/
theorem resource_row_positive_count {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q)
    (input : BlockingRow Client) (small : |4*lists.ε*input.bound.linear 1| ≤ 1/8)
    (choice : ExpansionRows.Choices (Target.resource.packetWeights Q j lists.ε input)
      lists.resourcePacket.Entry)
    (targets : Finset Y)
    (targetSupport : ∀ i, 0 < input.coefficients i → ∀ y, 0 < ExpansionRows.coefficient
      (lists.resourcePacket.entry (.inl i) (ExpansionRows.fill choice (.inl i))) y → y ∈ targets) :
    Fintype.card {y // 0 < (lists.resourcePacket.row .resource start stop lists.ε input small choice).coefficients y} ≤
      targets.card + 2 := by
  classical
  let head0 : Option Clock := ExpansionRows.fill choice (.inr 0)
  let head1 : Option Clock := ExpansionRows.fill choice (.inr 1)
  let idle0 := lists.clockFootprint false head0
  let idle1 := lists.clockFootprint true head1
  let covered := targets ∪ idle0 ∪ idle1
  have included (y : Y) (hy : 0 < (lists.resourcePacket.row .resource start stop lists.ε input small choice).coefficients y) :
      y ∈ covered := by
    obtain ⟨k, hp, hc⟩ := lists.resourcePacket.row_positive_in_entry .resource start stop lists.ε input small choice y hy
    cases k with
    | inl i =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (targetSupport i hp _ hc))
    | inr i =>
      fin_cases i
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (lists.clockFootprint_mem false head0 y hc))
      · exact Finset.mem_union_right _ (lists.clockFootprint_mem true head1 y hc)
      · simp [Target.packetWeights, Target.idleWeights] at hp
  let embed (y : {y // 0 < (lists.resourcePacket.row .resource start stop lists.ε input small choice).coefficients y}) :
      ↥covered := ⟨y.val, included y.val y.property⟩
  have hc := Fintype.card_le_of_injective embed (fun a b eq => Subtype.ext (congrArg (fun y : ↥covered => y.val) eq))
  rw [Fintype.card_coe] at hc
  apply hc.trans
  have cardAdd := (Finset.card_union_le (targets ∪ idle0) idle1).trans
    (Nat.add_le_add_right (Finset.card_union_le targets idle0) _)
  have n0 : idle0.card ≤ 1 := lists.clockFootprint_count false head0
  have n1 : idle1.card ≤ 1 := lists.clockFootprint_count true head1
  exact cardAdd.trans (by change targets.card + idle0.card + idle1.card ≤ _; omega)

end HirschJournal.FixedPolygon.ColorLists
