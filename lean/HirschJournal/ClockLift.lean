import HirschJournal.DriverEntries
import HirschJournal.AboveTangents
import HirschJournal.ClockPacket

/-!
# The retained clock kernel inside the actual driver (§3)

Extend a velocity on the retained target clock by zero. Every supported
equation of the outer kernel either vanishes on this copy or agrees there
with a supported tight clock row. At the selected clock window its cap
moves only with the opposite clock and the scheduler.
-/

noncomputable section

open Set AffineMap
open scoped BigOperators

namespace HirschJournal

variable {allowance : ℕ}

/-- §3. Extend velocities by zero on disjoint coordinates. The hypotheses
describe the coefficients of the actual tight supported outer rows. -/
theorem kernel_embeds_on_copy {Y I R S : Type} [Fintype Y] [Fintype I]
    (e : I ↪ Y) (rows : R → BlockingRow I) (outer : S → BlockingRow Y) (p : Point Y) (q : Point I)
    (U : Set Y) [Fintype U] [Fintype (e ⁻¹' U)]
    (forms : ∀ s ∈ tightSupported outer U p,
      (∀ i, (outer s).coefficients (e i) = 0) ∨
      ∃ r ∈ tightSupported rows (e ⁻¹' U) q, ∀ i, (outer s).coefficients (e i) = (rows r).coefficients i) :
    Module.finrank ℝ (restrictedKernel rows (e ⁻¹' U) q) ≤ Module.finrank ℝ (restrictedKernel outer U p) := by
  let V := e ⁻¹' U
  let pick : V ↪ U := ⟨fun i => ⟨e i.val,i.property⟩, fun i j eq =>
    Subtype.ext (e.injective (congrArg Subtype.val eq))⟩
  have maps {z} (hz : z ∈ restrictedKernel rows V q) : Coordinate.extend pick z ∈ restrictedKernel outer U p := by
    rw [restrictedKernel,Submodule.mem_iInf] at hz ⊢
    rintro ⟨s,hs⟩
    change (outer s).normalOn U (Coordinate.extend pick z) = 0
    simp only [BlockingRow.normalOn,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
    rw [Coordinate.sum_extend]
    change ∑ i : V, (outer s).coefficients (e i.val) * z i = 0
    rcases forms s hs with zero | ⟨r,hr,equal⟩
    · simp [zero]
    · simp_rw [equal]
      have eq := hz ⟨r,hr⟩
      simpa [BlockingRow.normalOn,LinearMap.sum_apply] using eq
  let lift := ((Coordinate.extend pick).domRestrict (restrictedKernel rows V q)).codRestrict
    (restrictedKernel outer U p) (fun z => maps z.property)
  apply LinearMap.finrank_le_finrank_of_injective (f := lift)
  intro x y eq
  apply Subtype.ext
  funext i
  have same := congrFun (congrArg Subtype.val eq) (pick i)
  change Coordinate.extend pick x.val (pick i) = Coordinate.extend pick y.val (pick i) at same
  simpa using same

namespace Driver.Data

variable {allowance : ℕ}

open FixedPolygon

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client Jump : Type} [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable (driver : Data scheduler clock resource Color Client Jump)

/-- The number of the tangent which produced a window row. -/
def tangentNumber {color : Color} : driver.WindowLabel color → ℕ
  | ⟨t,.inl ⟨late,_⟩⟩ => ColorLists.clockIndex t late
  | ⟨t,.inr _⟩ => ColorLists.resourceIndex t

private theorem clock_index_injective {Q : ℕ} {t u : Fin Q} {a b : Bool}
    (same : ColorLists.clockIndex t a = ColorLists.clockIndex u b) : t = u ∧ a = b := by
  cases a <;> cases b <;> simp [ColorLists.clockIndex] at same ⊢ <;> first | (apply Fin.ext; omega) | omega

private theorem resource_ne_clock {Q : ℕ} (t u : Fin Q) (a : Bool) :
    ColorLists.resourceIndex t ≠ ColorLists.clockIndex u a := by
  cases a <;> simp [ColorLists.resourceIndex,ColorLists.clockIndex] <;> omega

omit [Nonempty Client] in
theorem floor_off {c dest : Color} {b side : Bool} (i j : clock.Coord)
    (ne : (c,b) ≠ (dest,side)) (arm : Option Jump) :
    ((driver.floor c b).row (clockIn scheduler clock c b i) arm).coefficients
      (clockIn scheduler clock dest side j) = 0 := by
  classical
  have different : clockIn scheduler clock c b i ≠ clockIn scheduler clock dest side j := fun eq =>
    ne (congrArg (fun v : Color × Bool × clock.Coord => (v.1,v.2.1)) (Sum.inr_injective eq))
  simp [ClockFloors.Jumps.row,BlockingRow.zeroFloor,different]

/-- §3, clock window. The previous scale estimates are used only to exclude
other tangents of the same color. The strict target floors and the actual
driver rows then give a clock certificate on the retained target coordinates. -/
theorem clock_qualifies {p : Point (Coord scheduler clock Color)} (outer : driver.system.qualifiesAt allowance p)
    (color : Color) (late : Bool) (t : Fin driver.q)
    (norm : ∀ r, (clock.rows r).totalWeight = 1)
    (strict : ∀ i, (driver.floor color late).value p.1 < p.2 (clockIn scheduler clock color late i))
    (near : ∀ w : driver.WindowLabel color, (driver.row (.inr (.inr ⟨color,w⟩))).slack p = 0 →
      driver.tangentNumber w = ColorLists.clockIndex t late) :
    clock.qualifiesAt allowance ((clockTarget late).read driver.q (ColorLists.clockIndex t late)
      ((driver.lists color).observed p) (fun i => p.2 (clockIn scheduler clock color late i)) driver.ε) := by
  classical
  obtain ⟨U,finite,feas,viable,dim⟩ := outer
  let _ := finite
  let e := clockIn scheduler clock color late
  let packet := (driver.lists color).clockPacket late
  let q := (clockTarget late).read driver.q (ColorLists.clockIndex t late) (packet.minima p)
    (fun i => packet.minimum (.inl i) p) driver.ε
  have targetCoords : (fun i => packet.minimum (.inl i) p) = fun i => p.2 (e i) :=
    funext ((driver.lists color).single_entry p late)
  have inner := (driver.lists color).clock_feasible clock.rows driver.resRows driver.clockSmall
    (fun r => driver.resSmall r.val) norm ((driver.feasible_components feas).2.2 color) t late
  suffices clock.qualifiesAt allowance q by
    have sameMin : packet.minima p = (driver.lists color).observed p := (driver.lists color).clock_observed late p
    simpa only [q,targetCoords,sameMin] using this
  refine ⟨e ⁻¹' U,inferInstance,inner,(driver.viable_components U viable).2 color late,?_⟩
  apply (kernel_embeds_on_copy e clock.rows driver.row p q U ?_).trans dim
  intro s hs
  obtain ⟨support,tight⟩ := hs
  rcases s with r | ⟨c,b,i,arm⟩ | ⟨c,w⟩
  · left
    intro j
    exact Coordinate.extend_outside _ _ (by rintro ⟨x,eq⟩; cases eq)
  · by_cases eq : (c,b) = (color,late)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      change ((driver.floor c b).row _ arm).slack p = 0 at tight
      rw [ClockFloors.Jumps.row_slack] at tight
      exact ((lt_of_le_of_lt ((driver.floor c b).arm_le arm p.1) (strict i)).ne (sub_eq_zero.mp tight).symm).elim
    · exact Or.inl (fun j => driver.floor_off i j eq arm)
  · by_cases sameColor : c = color
    · subst c
      have same := near w tight
      rcases w with ⟨u,⟨b,choice⟩ | resourceChoice⟩
      · obtain ⟨rfl,rfl⟩ := clock_index_injective same
        rcases choice with ⟨r,choice⟩ | k
        · have cf (i) := driver.clock_row_coeff color b (ColorLists.clockIndex_bounds u b).1
              (ColorLists.clockIndex_bounds u b).2 (clock.rows r) (driver.clockSmall r) choice i
          refine Or.inr ⟨r,⟨fun i hi => support (e i) ((cf i).symm ▸ hi),?_⟩,cf⟩
          have least := packet.scaled_reading_is_least (clockTarget b) (ColorLists.clockIndex_bounds u b).1
            (ColorLists.clockIndex_bounds u b).2 driver.positive (clock.rows r) (norm r) (driver.clockSmall r) p
          have le := least.2 (mem_range_self choice)
          have nonneg := inner r
          change driver.ε * (clock.rows r).slack q ≤ _ at le
          change (packet.row (clockTarget b) (ColorLists.clockIndex_bounds u b).1 (ColorLists.clockIndex_bounds u b).2 driver.ε (clock.rows r) (driver.clockSmall r) choice).slack p = 0 at tight
          rw [tight] at le
          exact le_antisymm (nonpos_of_mul_nonpos_right le driver.positive) nonneg
        · exact Or.inl (fun j => driver.cap_coeff_zero (by cases b <;> simp)
            (ColorLists.clockIndex_bounds u b).1 (ColorLists.clockIndex_bounds u b).2 k j)
      · exact (resource_ne_clock u t late same).elim
    · exact Or.inl (driver.other_color_coeff_zero sameColor late w)

end Driver.Data
end HirschJournal
