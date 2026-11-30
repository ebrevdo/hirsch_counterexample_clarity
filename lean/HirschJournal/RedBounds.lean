import HirschJournal.UsedRed

/-!
# Uniform red-slack bounds for the temporary slice (§3)

Every red row has a lower bound proportional to the polygon scale. Every
representative occurring in a tight packet also has an upper bound of that
order. Both constants can be fixed before choosing the scale.
-/

noncomputable section

open Set

namespace HirschJournal.FixedPolygon

/-- All tangent heights are bounded uniformly on the clock interval. -/
theorem bounded_tangents (Q : ℕ) (cap : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ j, j ≤ 3*Q → ∀ w, |w| ≤ cap → |tangent Q j w| ≤ T := by
  let f (k : Fin (3*Q+1)) (w : ℝ) := |tangent Q k w|
  have continuous (k) : Continuous (f k) := by unfold f tangent; fun_prop
  choose bound bounded using fun k => (isCompact_Icc (a := -cap) (b := cap)).bddAbove_image (continuous k).continuousOn
  obtain ⟨M,top⟩ := Finite.bddAbove_range bound
  refine ⟨max 0 M,le_max_left ..,fun j hj w hw => ?_⟩
  let k : Fin (3*Q+1) := ⟨j,by omega⟩
  exact ((bounded k (mem_image_of_mem _ (abs_le.mp hw))).trans (top (mem_range_self k))).trans (le_max_right ..)

end HirschJournal.FixedPolygon

namespace HirschJournal.Driver.Data

open FixedPolygon

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client Jump : Type} [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable (driver : Data scheduler clock resource Color Client Jump)

/-- §3. Every red inequality is almost feasible, including rows unused by any
tight expansion. The first early clock tangent suffices for the lower bound. -/
theorem red_lower {p : Point (Coord scheduler clock Color)} (feasible : Feasible driver.system.rows p)
    (color : Color) (t : Fin driver.q)
    (clockNorm : ∀ r, (clock.rows r).totalWeight = 1) (clockZero : ∀ i, ∃ r, clock.rows r = BlockingRow.zeroFloor i)
    (caps : ∀ b, (driver.floor color b).value p.1 ≤ driver.cap)
    {T : ℝ} (tangentBound : ∀ j, j ≤ 3*driver.q → ∀ w, |w| ≤ driver.cap → |tangent driver.q j w| ≤ T)
    (k : Σ i, driver.Class i) :
    driver.ε*(-T-2*driver.cap) ≤ driver.classSlack color p k := by
  let lists := driver.lists color
  let m := lists.observed p
  have feas := driver.feasible_components feasible
  have above := lists.above_clock clock.rows driver.resRows driver.clockSmall (fun r => driver.resSmall r.val)
    clockNorm clockZero (feas.2.2 color) t false
  have w := (driver.observed_bounds feasible color caps).1
  have a := (lists.clock_bounds false p _ (caps false) (feas.2.1 color false)).2
  have c := (lists.clock_bounds true p _ (caps true) (feas.2.1 color true)).2
  have clocks : m.a + m.c ≤ 2*driver.cap := by
    change m.a ≤ driver.cap at a
    change m.c ≤ driver.cap at c
    linarith
  have lower := (abs_le.mp (tangentBound _ (ColorLists.clockIndex_bounds t false).2 _ w)).1
  have red := (lists.resourcePacket.minimum_least (.inr 2) p).2 (mem_range_self k)
  change m.resource ≤ driver.ε⁻¹ * ((driver.red k.1 k.2 color).embed _).slack p at red
  rw [BlockingRow.slack_embed,mul_comm,← div_eq_mul_inv] at red
  exact red_slack_lower _ _ m driver.positive lower above clocks red

/-- §3. A red representative used by a tight row has small positive slack
uniformly over all outer points, before restricting to a retained set. -/
theorem red_upper {p : Point (Coord scheduler clock Color)} (feasible : Feasible driver.system.rows p)
    (color : Color) (w : driver.WindowLabel color) (k : Σ i, driver.Class i)
    (active : (driver.row (.inr (.inr ⟨color,w⟩))).slack p = 0) (used : driver.UsesRed color w k)
    (clockNorm : ∀ r, (clock.rows r).totalWeight = 1) (resNorm : ∀ r, (driver.resRows r).totalWeight = 1)
    (resZero : ∀ i, ∃ r, driver.resRows r = BlockingRow.zeroFloor i)
    (caps : ∀ b, (driver.floor color b).value p.1 ≤ driver.cap)
    {B C T : ℝ} (bp : 0 ≤ B) (cp : 0 ≤ C) (eps : driver.ε ≤ 1) (small : 2*driver.ε*C < 1/8)
    (reciprocal : ∀ r i, 0 < (driver.resRows r).coefficients i → ((driver.resRows r).coefficients i)⁻¹ ≤ B)
    (tangentBound : ∀ j, j ≤ 3*driver.q → ∀ w, |w| ≤ driver.cap → |tangent driver.q j w| ≤ T)
    (clockBounds : ∀ r j, j ≤ 3*driver.q → |(clock.rows r).bound (rawTime j ((driver.lists color).observed p))| ≤ C)
    (resBounds : ∀ r j, j ≤ 3*driver.q → |(driver.resRows r).bound (rawTime j ((driver.lists color).observed p))| ≤ C) :
    driver.classSlack color p k ≤ driver.ε*(T+1+C*B) := by
  let lists := driver.lists color
  let m := lists.observed p
  obtain ⟨horizontal,floors⟩ := driver.observed_bounds feasible color caps
  obtain ⟨a,witness⟩ := driver.red_at_active feasible color ⟨w,active⟩ clockNorm resNorm cp clockBounds resBounds
    (fun j hj => (le_abs_self _).trans (tangentBound j hj _ horizontal)) floors
  have low := (lists.resourcePacket.minimum_least (.inr 2) p).2 (mem_range_self a)
  change m.resource ≤ driver.ε⁻¹ * ((driver.red a.1 a.2 color).embed _).slack p at low
  rw [BlockingRow.slack_embed] at low
  have scaled := low.trans (mul_le_mul_of_nonneg_left witness (inv_pos.mpr driver.positive).le)
  rw [← mul_assoc,inv_mul_cancel₀ driver.positive.ne',one_mul] at scaled
  have error := driver.used_excess feasible color w k active used clockNorm resNorm resZero bp cp reciprocal resBounds
  have budget := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right eps cp) bp
  rw [one_mul] at budget
  have upper : driver.ε⁻¹ * driver.classSlack color p k ≤ T+1+C*B := by
    change driver.ε⁻¹ * driver.classSlack color p k ≤ m.resource + _ at error
    linarith
  have result := mul_le_mul_of_nonneg_left upper driver.positive.le
  rwa [← mul_assoc,mul_inv_cancel₀ driver.positive.ne',one_mul] at result

end HirschJournal.Driver.Data
