import HirschJournal.UsedRed

/-!
# Restricting a driver normal to the scheduler coordinates (§3)

Clock entries disappear when only the scheduler moves. A clock or cap row
therefore contributes a positive multiple of its one red normal. A resource
row contributes exactly the input-weighted sum of its chosen red normals.
These identities hold on every coordinate, before restricting the kernel.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Driver.Data

open FixedPolygon

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client Jump : Type} [Fintype Color] [Fintype Client] [Nonempty Client]
variable (driver : Data scheduler clock resource Color Client Jump)

omit [Nonempty Client] in
private theorem capped_sched (color : Color) (b : Bool) (i : scheduler.Coord) (k : Option clock.Coord) :
    ExpansionRows.coefficient ((EntryList.capped (clockIn scheduler clock color b) driver.cap).value k)
      (schedIn scheduler clock Color i) = 0 := by
  classical
  cases k with
  | none => rfl
  | some z =>
    change ExpansionRows.coefficient (EntryList.coordinate (clockIn scheduler clock color b z)) _ = 0
    simp [EntryList.coordinate_coeff,clockIn,schedIn]

private theorem red_sched (color : Color) (k : Σ i, driver.Class i) (i : scheduler.Coord) :
    ExpansionRows.coefficient (((driver.lists color).idle 2).value k) (schedIn scheduler clock Color i) =
      driver.ε⁻¹ * (driver.red k.1 k.2 color).coefficients i := by
  change driver.ε⁻¹ * ExpansionRows.coefficient (EntryList.rowSlack ((driver.red k.1 k.2 color).embed _)) _ = _
  rw [EntryList.rowSlack_coeff]
  exact congrArg (driver.ε⁻¹ * ·) (Coordinate.extend_at ..)

/-- A clock-target expansion with the clocks fixed uses only its idle red class. -/
theorem clock_sched (color : Color) (b : Bool) {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q)
    (r : BlockingRow clock.Coord) (small : |4*driver.ε*r.bound.linear 1| ≤ 1/8) (choice) (i : scheduler.Coord) :
    let t := clockTarget b
    let k : Σ i, driver.Class i := ExpansionRows.fill choice (.inr (2 : Fin 3))
    (((driver.lists color).clockPacket b).row t start stop driver.ε r small choice).coefficients (schedIn scheduler clock Color i) =
      (t.packetWeights Q j driver.ε r (.inr 2) * driver.ε⁻¹) * (driver.red k.1 k.2 color).coefficients i := by
  classical
  intro t k
  let packet := (driver.lists color).clockPacket b
  let e := schedIn scheduler clock Color i
  have zero (x : clock.Coord) : ExpansionRows.coefficient
      (packet.entry (.inl x) (ExpansionRows.fill choice (.inl x))) e = 0 := by
    change ExpansionRows.coefficient (EntryList.coordinate (clockIn scheduler clock color b x)) e = 0
    simp [EntryList.coordinate_coeff,e,clockIn,schedIn]
  rw [Packet.row_coeff,Fintype.sum_sum_type,Fin.sum_univ_three]
  have noTarget : (∑ x : clock.Coord, t.packetWeights Q j driver.ε r (.inl x) *
        ExpansionRows.coefficient (packet.entry (.inl x) (ExpansionRows.fill choice (.inl x))) e) = 0 :=
    Finset.sum_eq_zero (fun x _ => mul_eq_zero_of_right _ (zero x))
  rw [noTarget]
  have ca := driver.capped_sched color false i (ExpansionRows.fill choice (.inr 0))
  have cc := driver.capped_sched color true i (ExpansionRows.fill choice (.inr 1))
  change ExpansionRows.coefficient (((driver.lists color).idle 0).value (ExpansionRows.fill choice (.inr 0))) e = 0 at ca
  change ExpansionRows.coefficient (((driver.lists color).idle 1).value (ExpansionRows.fill choice (.inr 1))) e = 0 at cc
  have red := driver.red_sched color k i
  change 0 + (_ * ExpansionRows.coefficient (((driver.lists color).idle 0).value _) e +
    _ * ExpansionRows.coefficient (((driver.lists color).idle 1).value _) e +
    _ * ExpansionRows.coefficient (((driver.lists color).idle 2).value k) e) = _
  rw [ca,cc,red]
  ring

/-- A cap row with the clocks fixed also uses just its one red class. -/
theorem cap_sched (color : Color) (b : Bool) {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q)
    (cap) (i : scheduler.Coord) :
    ((driver.lists color).installedCap b start stop cap).coefficients (schedIn scheduler clock Color i) =
      ((capDenominator b Q j)⁻¹ * driver.ε⁻¹) * (driver.red cap.2.1 cap.2.2 color).coefficients i := by
  change ExpansionRows.coefficient (clockCapExpansion b Q j driver.cap _ _) _ = _
  rw [cap_normal]
  have ca := driver.capped_sched color (!b) i cap.1
  have red := driver.red_sched color cap.2 i
  change _ * ExpansionRows.coefficient ((EntryList.capped (clockIn scheduler clock color (!b)) driver.cap).value cap.1) _ +
    _ * ExpansionRows.coefficient (((driver.lists color).idle 2).value cap.2) _ = _
  rw [ca,red]
  ring

/-- The scheduler part of a resource normal has precisely the weights of the
projected input row, multiplied by the inverse polygon scale. -/
theorem resource_sched (color : Color) {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q)
    (r : BlockingRow Client) (small : |4*driver.ε*r.bound.linear 1| ≤ 1/8) (choice) (i : scheduler.Coord) :
    (((driver.lists color).resourcePacket).row .resource start stop driver.ε r small choice).coefficients
        (schedIn scheduler clock Color i) = driver.ε⁻¹ * ∑ x, r.coefficients x *
          (driver.red x (ExpansionRows.fill choice (.inl x)) color).coefficients i := by
  let packet := (driver.lists color).resourcePacket
  let e := schedIn scheduler clock Color i
  have each (x : Client) :
      ExpansionRows.coefficient (packet.entry (.inl x) (ExpansionRows.fill choice (.inl x))) e =
        driver.ε⁻¹ * (driver.red x (ExpansionRows.fill choice (.inl x)) color).coefficients i :=
    driver.red_sched color ⟨x,ExpansionRows.fill choice (.inl x)⟩ i
  rw [Packet.row_coeff,Fintype.sum_sum_type,Fin.sum_univ_three]
  have ca := driver.capped_sched color false i (ExpansionRows.fill choice (.inr 0))
  have cc := driver.capped_sched color true i (ExpansionRows.fill choice (.inr 1))
  change ExpansionRows.coefficient (((driver.lists color).idle 0).value (ExpansionRows.fill choice (.inr 0))) e = 0 at ca
  change ExpansionRows.coefficient (((driver.lists color).idle 1).value (ExpansionRows.fill choice (.inr 1))) e = 0 at cc
  have idle : Target.resource.packetWeights Q j driver.ε r (.inr 2) = 0 := rfl
  change (∑ x, _) + (_ * ExpansionRows.coefficient (((driver.lists color).idle 0).value _) e +
    _ * ExpansionRows.coefficient (((driver.lists color).idle 1).value _) e + _) = _
  rw [ca,cc,idle]
  simp only [mul_zero,zero_mul,add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change r.coefficients x * ExpansionRows.coefficient (packet.entry (.inl x) (ExpansionRows.fill choice (.inl x))) e = _
  rw [each x]
  ring

end HirschJournal.Driver.Data
