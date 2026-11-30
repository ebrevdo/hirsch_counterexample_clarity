import HirschJournal.InactiveColor

/-!
# Detecting an active color by an actual scheduler class (§3)

At a tight row, the sum of the two clock minima and the resource minimum
is within the displacement bound of that row's tangent. The finite red
list attains its minimum, so a specific class witnesses the estimate.
-/

noncomputable section

open Set

namespace HirschJournal.FixedPolygon

/-- §3. The displacement bound controls the vertical distance above a tangent.
This one-sided statement also applies below the tangent. -/
theorem Target.height_le (target : Target) {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q)
    (m : Minima) {E : ℝ} (pos : 0 ≤ E) (bound : target.displacement Q j m ≤ E) :
    m.vertical ≤ tangent Q j m.horizontal + (23/20)*E := by
  let d := 1-target.sign*slope Q j
  have dp : 0 ≤ d := (target.denominator_pos start stop).le
  have upper : d ≤ 23/20 := by
    have slope := slope_bounds start stop
    cases target <;> simp only [d,Target.sign] <;> linarith
  have eq : target.displacement Q j m * d = m.vertical - tangent Q j m.horizontal :=
    div_mul_cancel₀ _ (target.denominator_pos start stop).ne'
  have prod := (mul_le_mul_of_nonneg_right bound dp).trans (mul_le_mul_of_nonneg_left upper pos)
  linarith

/-- §3. A tight input expansion bounds the height, whichever side of its
tangent contains the observed point. -/
theorem Target.height_of_row {I : Type} [Fintype I] (target : Target) {Q j : ℕ}
    (start : 0 < j) (stop : j ≤ 3*Q) (m : Minima) (entry : I → ℝ)
    {ε C : ℝ} (eps : 0 < ε) (cpos : 0 ≤ C) (r : BlockingRow I)
    (norm : r.totalWeight = 1) (small : |4*ε*r.bound.linear 1| ≤ 1/8)
    (active : r.slack (target.read Q j m entry ε) = 0) (leEntry : ∀ i, target.value m ≤ entry i)
    (bounded : |r.bound (rawTime j m)| ≤ C) :
    m.vertical ≤ tangent Q j m.horizontal + (23/20)*(2*ε*C) := by
  have pos : 0 ≤ 2*ε*C := by positivity
  apply target.height_le start stop m pos
  rcases le_total (target.displacement Q j m) 0 with neg | nonneg
  · exact neg.trans pos
  · exact ((target.tight_row_estimates Q j m entry eps r norm active nonneg leEntry
      (factor_bound target small)).1).trans (mul_le_mul_of_nonneg_left bounded (by positivity))

end HirschJournal.FixedPolygon

namespace HirschJournal.Driver.Data

open FixedPolygon

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client Jump : Type} [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable (driver : Data scheduler clock resource Color Client Jump)

/-- §3, endpoint inactivity. The witness is a red class of the actual
scheduler, and the proof considers every possible active driver row. -/
theorem red_at_active {p : Point (Coord scheduler clock Color)} (feasible : Feasible driver.system.rows p)
    (color : Color) (active : driver.Active p color)
    (clockNorm : ∀ r, (clock.rows r).totalWeight = 1) (resNorm : ∀ r, (driver.resRows r).totalWeight = 1)
    {C T : ℝ} (cpos : 0 ≤ C)
    (clockBounds : ∀ r j, j ≤ 3*driver.q →
      |(clock.rows r).bound (rawTime j ((driver.lists color).observed p))| ≤ C)
    (resBounds : ∀ r j, j ≤ 3*driver.q →
      |(driver.resRows r).bound (rawTime j ((driver.lists color).observed p))| ≤ C)
    (tangentBound : ∀ j, j ≤ 3*driver.q → tangent driver.q j ((driver.lists color).observed p).horizontal ≤ T)
    (floorBound : 0 ≤ ((driver.lists color).observed p).a + ((driver.lists color).observed p).c) :
    ∃ k, driver.classSlack color p k ≤ driver.ε*(T + (23/20)*(2*driver.ε*C)) := by
  let lists := driver.lists color
  let m := lists.observed p
  have feas := (driver.feasible_components feasible).2.2 color
  have pos : 0 ≤ 2*driver.ε*C := mul_nonneg (mul_nonneg (by norm_num) driver.positive.le) cpos
  obtain ⟨w,ht⟩ := active
  have height : m.vertical ≤ T + (23/20)*(2*driver.ε*C) := by
    rcases w with ⟨t,⟨b,⟨r,choice⟩|cap⟩ | ⟨r,choice⟩⟩
    · let j := ColorLists.clockIndex t b
      obtain ⟨start,stop⟩ := ColorLists.clockIndex_bounds t b
      have input := (lists.clockPacket b).tight_reading (clockTarget b) start stop driver.positive (clock.rows r)
        (clockNorm r) (driver.clockSmall r) p (fun c => feas ⟨t,.inl ⟨b,.inl ⟨r,c⟩⟩⟩) ht
      have leEntry (i) : (clockTarget b).value m ≤ (lists.clockPacket b).minimum (.inl i) p := by
        rw [lists.single_entry]
        have le := (lists.clock_least b p).2 (Or.inl (mem_range_self i))
        cases b <;> exact le
      exact ((clockTarget b).height_of_row start stop m _ driver.positive cpos (clock.rows r) (clockNorm r)
        (driver.clockSmall r) input leEntry (clockBounds r j stop)).trans (add_le_add (tangentBound j stop) le_rfl)
    · let j := ColorLists.clockIndex t b
      obtain ⟨start,stop⟩ := ColorLists.clockIndex_bounds t b
      have eq := (clockTarget b).lowered_value_eq_idleTarget start stop m
      rw [Target.lower_value] at eq
      have capAbove : (clockTarget b).value m ≤ lists.cap := by
        have le := (lists.clock_least b p).2 (Or.inr rfl)
        cases b <;> exact le
      have atCap := (lists.installedCap_least b start stop p).2 (mem_range_self cap)
      change (lists.installedCap b start stop cap).slack p = 0 at ht
      rw [ht] at atCap
      have disp : (clockTarget b).displacement driver.q j m ≤ 0 := by linarith
      exact ((clockTarget b).height_le start stop m pos (disp.trans pos)).trans (add_le_add (tangentBound j stop) le_rfl)
    · let j := ColorLists.resourceIndex t
      obtain ⟨start,stop⟩ := ColorLists.resourceIndex_bounds t
      have input := lists.resourcePacket.tight_reading .resource start stop driver.positive (driver.resRows r)
        (resNorm r) (driver.resSmall r.val) p (fun c => feas ⟨t,.inr ⟨r,c⟩⟩) ht
      exact (Target.resource.height_of_row start stop m _ driver.positive cpos (driver.resRows r) (resNorm r)
        (driver.resSmall r.val) input (fun i => (lists.resource_least p).2 (mem_range_self i))
        (resBounds r j stop)).trans (add_le_add (tangentBound j stop) le_rfl)
  obtain ⟨k,hit⟩ := (lists.resourcePacket.minimum_least (.inr 2) p).1
  change driver.ε⁻¹ * ((driver.red k.1 k.2 color).embed (schedIn scheduler clock Color)).slack p = m.resource at hit
  rw [BlockingRow.slack_embed] at hit
  have actual : driver.classSlack color p k = driver.ε*m.resource := by
    rw [← hit,← mul_assoc,mul_inv_cancel₀ driver.positive.ne',one_mul]
  refine ⟨k,actual.le.trans (mul_le_mul_of_nonneg_left ?_ driver.positive.le)⟩
  change 0 ≤ m.a+m.c at floorBound
  change m.a+m.c+m.resource ≤ _ at height
  linarith

end HirschJournal.Driver.Data
