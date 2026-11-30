import HirschJournal.Driver

/-!
# Which coordinates the installed representatives use (§3)

An input coordinate appears with its original coefficient in the clock window
where it is a target. All red terms use scheduler coordinates only. No entry of
one color can read a clock coordinate of any other color.
-/

noncomputable section

open Set AffineMap
open scoped BigOperators

namespace HirschJournal

namespace FixedPolygon.Packet

variable {I Y : Type} [Fintype I] [Fintype Y] (packet : Packet I Y)

/-- §3. The normal of an installed packet row is the weighted sum of the
normals of its chosen representatives, including repeated entries. -/
theorem row_coeff (t : Target) {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q) (ε : ℝ)
    (r : BlockingRow I) (small : |4*ε*r.bound.linear 1| ≤ 1/8)
    (c : ExpansionRows.Choices (t.packetWeights Q j ε r) packet.Entry) (i : Y) :
    (packet.row t start stop ε r small c).coefficients i =
      ∑ k, t.packetWeights Q j ε r k * ExpansionRows.coefficient (packet.entry k (ExpansionRows.fill c k)) i :=
  ExpansionRows.coefficient_sum .. 

end FixedPolygon.Packet

namespace Driver.Data

open FixedPolygon

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client Jump : Type} [Fintype Color] [Fintype Client] [Nonempty Client]
variable (driver : Data scheduler clock resource Color Client Jump)

omit [Fintype Color] [Nonempty Client] in
private theorem red_coeff (color dest : Color) (side : Bool) (i : Client) (k : driver.Class i) (j : clock.Coord) :
    ((driver.red i k color).embed (schedIn scheduler clock Color)).coefficients
      (clockIn scheduler clock dest side j) = 0 :=
  Coordinate.extend_outside _ _ (by rintro ⟨x,eq⟩; cases eq)

private theorem target_clock_coeff [DecidableEq clock.Coord] (color : Color) (side : Bool)
    (i j : clock.Coord) (k : ((driver.lists color).clockPacket side).Entry (.inl i)) :
    ExpansionRows.coefficient (((driver.lists color).clockPacket side).entry (.inl i) k)
      (clockIn scheduler clock color side j) = if i = j then 1 else 0 := by
  classical
  change ExpansionRows.coefficient (EntryList.coordinate (clockIn scheduler clock color side i)) _ = _
  rw [EntryList.coordinate_coeff]
  simp

private theorem capped_coeff_of_diff {c c' : Color} {b b' : Bool} (diff : (c,b) ≠ (c',b'))
    (cap : ℝ) (k : Option clock.Coord) (j : clock.Coord) :
    ExpansionRows.coefficient ((EntryList.capped (clockIn scheduler clock c b) cap).value k)
      (clockIn scheduler clock c' b' j) = 0 := by
  classical
  cases k with
  | none => rfl
  | some i =>
    change ExpansionRows.coefficient (EntryList.coordinate (clockIn scheduler clock c b i)) _ = _
    have different : clockIn scheduler clock c b i ≠ clockIn scheduler clock c' b' j := fun h =>
      diff (congrArg (fun t : Color × Bool × clock.Coord => (t.1,t.2.1)) (Sum.inr_injective h))
    simp [EntryList.coordinate_coeff,different]

private theorem resource_coeff {color dest : Color} {side : Bool} (k : Σ i, driver.Class i) (j : clock.Coord) :
    ExpansionRows.coefficient
      (((driver.lists color).idle 2).value k) (clockIn scheduler clock dest side j) = 0 := by
  change driver.ε⁻¹ * ExpansionRows.coefficient (EntryList.rowSlack ((driver.lists color).red k.1 k.2)) _ = 0
  rw [EntryList.rowSlack_coeff]
  exact mul_eq_zero_of_right _ (driver.red_coeff ..)

private theorem clock_idle_vanishes (color : Color) (side : Bool) (w : Fin 3) (j : clock.Coord)
    (k : ((driver.lists color).idle w).Index) (Q n : ℕ) (r : BlockingRow clock.Coord) :
    (clockTarget side).packetWeights Q n driver.ε r (.inr w) *
      ExpansionRows.coefficient (((driver.lists color).idle w).value k)
        (clockIn scheduler clock color side j) = 0 := by
  cases side <;> fin_cases w
  · simp [clockTarget,Target.packetWeights,Target.idleWeights]
  · exact mul_eq_zero_of_right _ (capped_coeff_of_diff (by simp) driver.cap k j)
  · exact mul_eq_zero_of_right _ (driver.resource_coeff k j)
  · exact mul_eq_zero_of_right _ (capped_coeff_of_diff (by simp) driver.cap k j)
  · simp [clockTarget,Target.packetWeights,Target.idleWeights]
  · exact mul_eq_zero_of_right _ (driver.resource_coeff k j)

/-- §3. No idle term of a clock-target row contributes a coordinate of its own
target clock. The resulting row has the original input coefficient at each
such coordinate. This also identifies the support of every tight clock row. -/
theorem clock_row_coeff (color : Color) (side : Bool) {Q n : ℕ} (start : 0 < n) (stop : n ≤ 3*Q)
    (r : BlockingRow clock.Coord) (small : |4*driver.ε*r.bound.linear 1| ≤ 1/8) (choice)
    (j : clock.Coord) :
    (((driver.lists color).clockPacket side).row (clockTarget side) start stop driver.ε r small choice).coefficients
      (clockIn scheduler clock color side j) = r.coefficients j := by
  classical
  rw [Packet.row_coeff,Fintype.sum_sum_type]
  have idle : (∑ k : Fin 3, (clockTarget side).packetWeights Q n driver.ε r (.inr k) *
      ExpansionRows.coefficient (((driver.lists color).clockPacket side).entry (.inr k) (ExpansionRows.fill choice (.inr k)))
        (clockIn scheduler clock color side j)) = 0 := by
    apply Finset.sum_eq_zero
    exact fun k _ => driver.clock_idle_vanishes color side k j _ Q n r
  rw [idle,add_zero]
  simp_rw [driver.target_clock_coeff]
  simp [Target.packetWeights]

/-- No idle clock or red entry of one color uses a clock coordinate of a
different color. -/
private theorem idle_other {color dest : Color} (ne : color ≠ dest) (side : Bool) (slot : Fin 3)
    (k : ((driver.lists color).idle slot).Index) (j : clock.Coord) :
    ExpansionRows.coefficient (((driver.lists color).idle slot).value k) (clockIn scheduler clock dest side j) = 0 := by
  fin_cases slot
  · exact capped_coeff_of_diff (fun eq => ne (congrArg Prod.fst eq)) driver.cap k j
  · exact capped_coeff_of_diff (fun eq => ne (congrArg Prod.fst eq)) driver.cap k j
  · exact driver.resource_coeff k j

private theorem all_entries_zero {K : Type} [Fintype K] (packet : Packet K (Coord scheduler clock Color))
    (t : Target) {Q n : ℕ} (start : 0 < n) (stop : n ≤ 3*Q) (ε : ℝ) (r : BlockingRow K)
    (small : |4*ε*r.bound.linear 1| ≤ 1/8) (choice) (coord : Coord scheduler clock Color)
    (zero : ∀ k e, ExpansionRows.coefficient (packet.entry k e) coord = 0) :
    (packet.row t start stop ε r small choice).coefficients coord = 0 := by
  rw [Packet.row_coeff]
  exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (zero k _)

private theorem clock_entries_other {color dest : Color} (ne : color ≠ dest) (late side : Bool) (j : clock.Coord)
    (k : clock.Coord ⊕ Fin 3) (choice : ((driver.lists color).clockPacket late).Entry k) :
    ExpansionRows.coefficient (((driver.lists color).clockPacket late).entry k choice)
      (clockIn scheduler clock dest side j) = 0 := by
  classical
  cases k with
  | inl i =>
    have diff : clockIn scheduler clock color late i ≠ clockIn scheduler clock dest side j :=
      fun h => ne (congrArg Prod.fst (Sum.inr_injective h))
    change ExpansionRows.coefficient (EntryList.coordinate (clockIn scheduler clock color late i)) _ = _
    simp [EntryList.coordinate_coeff,diff]
  | inr slot => exact driver.idle_other ne side slot choice j

private theorem resource_entries_other {color dest : Color} (ne : color ≠ dest) (side : Bool) (j : clock.Coord)
    (k : Client ⊕ Fin 3) (choice : ((driver.lists color).resourcePacket).Entry k) :
    ExpansionRows.coefficient (((driver.lists color).resourcePacket).entry k choice)
      (clockIn scheduler clock dest side j) = 0 := by
  cases k with
  | inl i => exact driver.resource_coeff (color := color) ⟨i,choice⟩ j
  | inr slot => exact driver.idle_other ne side slot choice j

/-- §3. The cap expansion depends only on the opposite clock and on a red
output. This formula applies to the selected clock as well as foreign colors. -/
theorem cap_coeff_zero {color dest : Color} {late side : Bool} (diff : (color,!late) ≠ (dest,side))
    {Q n : ℕ} (start : 0 < n) (stop : n ≤ 3*Q) (choice) (j : clock.Coord) :
    ((driver.lists color).installedCap late start stop choice).coefficients
      (clockIn scheduler clock dest side j) = 0 := by
  change ExpansionRows.coefficient (clockCapExpansion late Q n driver.cap _ _) _ = 0
  rw [cap_normal]
  have hc := capped_coeff_of_diff (scheduler := scheduler) (clock := clock) diff driver.cap choice.1 j
  have hr := driver.resource_coeff (color := color) (dest := dest) (side := side) choice.2 j
  change _ * ExpansionRows.coefficient ((EntryList.capped (clockIn scheduler clock color (!late)) driver.cap).value choice.1) _ +
    _ * ExpansionRows.coefficient (((driver.lists color).idle 2).value choice.2) _ = 0
  rw [hc,hr,mul_zero,mul_zero,zero_add]

/-- §3. Every actual polygon inequality of a different color has zero
coefficient on the selected clock. -/
theorem other_color_coeff_zero {color dest : Color} (ne : color ≠ dest) (side : Bool)
    (w : driver.WindowLabel color) (j : clock.Coord) :
    ((driver.lists color).polygonRow clock.rows driver.resRows driver.q driver.clockSmall
      (fun r => driver.resSmall r.val) w).coefficients (clockIn scheduler clock dest side j) = 0 := by
  rcases w with ⟨t,(⟨late, ⟨r,choice⟩ | cap⟩ | ⟨r,choice⟩)⟩
  · exact all_entries_zero _ _ (ColorLists.clockIndex_bounds t late).1 (ColorLists.clockIndex_bounds t late).2
      driver.ε (clock.rows r) (driver.clockSmall r) choice _ (driver.clock_entries_other ne late side j)
  · exact driver.cap_coeff_zero (fun eq => ne (congrArg Prod.fst eq)) (ColorLists.clockIndex_bounds t late).1
      (ColorLists.clockIndex_bounds t late).2 cap j
  · exact all_entries_zero _ _ (ColorLists.resourceIndex_bounds t).1 (ColorLists.resourceIndex_bounds t).2
      driver.ε (driver.resRows r) (driver.resSmall r.val) choice _ (driver.resource_entries_other ne side j)

end Driver.Data
end HirschJournal
