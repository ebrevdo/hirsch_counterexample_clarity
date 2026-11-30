import HirschJournal.EndpointColor

/-!
# The red representatives used by tight polygon rows (§3)

A clock or cap row uses one representative of the whole red list. A resource
row uses one representative of each client with positive coefficient. A tight
row attains every used minimum. For a resource target the weighted excess of
that minimum over the whole-list minimum is bounded by the input-row estimate.
-/

noncomputable section

open Set

namespace HirschJournal.FixedPolygon.Packet

variable {I Y : Type} [Fintype I] [Fintype Y] (packet : Packet I Y)

theorem tight_choices (target : Target) {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q)
    {ε : ℝ} (eps : 0 < ε) (r : BlockingRow I) (norm : r.totalWeight = 1)
    (small : |4*ε*r.bound.linear 1| ≤ 1/8) (p : Point Y)
    (feasible : ∀ c, 0 ≤ (packet.row target start stop ε r small c).slack p)
    {c} (active : (packet.row target start stop ε r small c).slack p = 0) :
    ∀ k, 0 < target.packetWeights Q j ε r k →
      packet.entry k (ExpansionRows.fill c k) p = packet.minimum k p := by
  have eq := (ExpansionRows.packetRow_slack ..).symm.trans active
  have each := (target.tight_packet_expansion start stop p _ _ eps r norm small packet.entry (packet.least_lists p)
    ((packet.all_rows_iff target start stop eps r norm small p).mp feasible) (ExpansionRows.fill c) eq).2
  intro k hk
  exact (each k hk).trans (le_antisymm ((packet.least_lists p k).2 ((packet.minimum_least k p).1))
    ((packet.minimum_least k p).2 ((packet.least_lists p k).1)))

end HirschJournal.FixedPolygon.Packet

namespace HirschJournal.FixedPolygon

private theorem cap_red_le {Y : Type} [Fintype Y] {b : Bool} {Q j : ℕ}
    (start : 0 < j) (stop : j ≤ 3*Q) (cap : ℝ) (clock red : EntryList Y) (u : red.uses)
    (c : clock.Index) (k a : red.Index) (p : Point Y)
    (active : (capRow b start stop cap clock red u c k).slack p = 0)
    (feas : 0 ≤ (capRow b start stop cap clock red u c a).slack p) :
    red.value k p ≤ red.value a p := by
  have cmp := active.le.trans feas
  rw [capRow_slack,capRow_slack] at cmp
  change _ + (capDenominator b Q j)⁻¹ * red.value k p ≤ _ + (capDenominator b Q j)⁻¹ * red.value a p at cmp
  have positive : 0 < capDenominator b Q j := by
    have slope := slope_bounds start stop
    cases b <;> simp [capDenominator] <;> linarith [slope.1,slope.2]
  exact le_of_mul_le_mul_left (le_of_add_le_add_left cmp) (inv_pos.mpr positive)

end HirschJournal.FixedPolygon

namespace HirschJournal.Driver.Data

open FixedPolygon

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client Jump : Type} [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable (driver : Data scheduler clock resource Color Client Jump)

/-- A class occurs with a positive coefficient in the indicated polygon row. -/
def UsesRed (color : Color) (w : driver.WindowLabel color) (k : Σ i, driver.Class i) : Prop :=
  match w with
  | ⟨_,.inl ⟨_,.inl ⟨_,choice⟩⟩⟩ => ExpansionRows.fill choice (.inr 2) = k
  | ⟨_,.inl ⟨_,.inr cap⟩⟩ => cap.2 = k
  | ⟨_,.inr ⟨r,choice⟩⟩ => ∃ i, 0 < (driver.resRows r).coefficients i ∧
      (⟨i,ExpansionRows.fill choice (.inl i)⟩ : Σ i, driver.Class i) = k

omit [Fintype Jump] in
/-- The cap's two coefficients are positive. Replacing just its red
representative by a minimizing one cannot reduce a tight feasible row. -/
private theorem tight_cap_red (color : Color) (b : Bool) {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q)
    (p : Point (Coord scheduler clock Color)) {cap : Option clock.Coord × (Σ i, driver.Class i)}
    (feas : ∀ choice, 0 ≤ ((driver.lists color).installedCap b start stop choice).slack p)
    (active : ((driver.lists color).installedCap b start stop cap).slack p = 0) :
    driver.ε⁻¹ * driver.classSlack color p cap.2 = ((driver.lists color).observed p).resource := by
  let lists := driver.lists color
  obtain ⟨a,attains⟩ := (lists.resourcePacket.minimum_least (.inr 2) p).1
  have lower := (lists.resourcePacket.minimum_least (.inr 2) p).2 (mem_range_self cap.2)
  have least := FixedPolygon.cap_red_le start stop lists.cap (EntryList.capped (lists.clock (!b)) lists.cap)
    lists.allRed lists.allRed_uses cap.1 cap.2 a p active (feas (cap.1,a))
  have same := (le_antisymm (least.trans attains.le) lower)
  change driver.ε⁻¹ * ((driver.red cap.2.1 cap.2.2 color).embed _).slack p = _ at same
  rwa [BlockingRow.slack_embed] at same

/-- §3. At any tight row the excess of each actual red choice over the global
red minimum is bounded uniformly by the value bound times the worst
reciprocal of a positive input coefficient. -/
theorem used_excess {p : Point (Coord scheduler clock Color)} (feasible : Feasible driver.system.rows p)
    (color : Color) (w : driver.WindowLabel color) (k : Σ i, driver.Class i)
    (active : (driver.row (.inr (.inr ⟨color,w⟩))).slack p = 0) (used : driver.UsesRed color w k)
    (clockNorm : ∀ r, (clock.rows r).totalWeight = 1) (resNorm : ∀ r, (driver.resRows r).totalWeight = 1)
    (resZero : ∀ i, ∃ r, driver.resRows r = BlockingRow.zeroFloor i)
    {B C : ℝ} (bp : 0 ≤ B) (cp : 0 ≤ C)
    (reciprocal : ∀ r i, 0 < (driver.resRows r).coefficients i → ((driver.resRows r).coefficients i)⁻¹ ≤ B)
    (resBounds : ∀ r j, j ≤ 3*driver.q → |(driver.resRows r).bound
      (rawTime j ((driver.lists color).observed p))| ≤ C) :
    driver.ε⁻¹ * driver.classSlack color p k ≤ ((driver.lists color).observed p).resource + driver.ε*C*B := by
  let lists := driver.lists color
  let m := lists.observed p
  have feas := (driver.feasible_components feasible).2.2 color
  have pos := mul_nonneg (mul_nonneg driver.positive.le cp) bp
  rcases w with ⟨t,⟨b,⟨r,choice⟩|cap⟩ | ⟨r,choice⟩⟩
  · obtain rfl := used
    obtain ⟨start,stop⟩ := ColorLists.clockIndex_bounds t b
    have positive : 0 < (clockTarget b).packetWeights driver.q (ColorLists.clockIndex t b) driver.ε
        (clock.rows r) (.inr 2) := by
      cases b
      · exact (Target.clockA.idleWeights_pos start stop (driver.clockSmall r)).2
      · exact (Target.clockC.idleWeights_pos start stop (driver.clockSmall r)).2
    have eq := (lists.clockPacket b).tight_choices _ start stop driver.positive (clock.rows r) (clockNorm r)
      (driver.clockSmall r) p (fun c => feas ⟨t,.inl ⟨b,.inl ⟨r,c⟩⟩⟩) active (.inr 2) positive
    change driver.ε⁻¹ * ((driver.red _ _ color).embed _).slack p = m.resource at eq
    rw [BlockingRow.slack_embed] at eq
    exact eq.le.trans (le_add_of_nonneg_right pos)
  · obtain rfl := used
    exact (driver.tight_cap_red color b (ColorLists.clockIndex_bounds t b).1 (ColorLists.clockIndex_bounds t b).2
      p (fun c => feas ⟨t,.inl ⟨b,.inr c⟩⟩) active).le.trans (le_add_of_nonneg_right pos)
  · obtain ⟨i,hi,rfl⟩ := used
    let j := ColorLists.resourceIndex t
    obtain ⟨start,stop⟩ := ColorLists.resourceIndex_bounds t
    let packet := lists.resourcePacket
    let entry i := packet.minimum (.inl i) p
    let row := driver.resRows r
    have tight := packet.tight_reading .resource start stop driver.positive row (resNorm r) (driver.resSmall r.val)
      p (fun c => feas ⟨t,.inr ⟨r,c⟩⟩) active
    have eq := packet.tight_choices .resource start stop driver.positive row (resNorm r) (driver.resSmall r.val)
      p (fun c => feas ⟨t,.inr ⟨r,c⟩⟩) active (.inl i) hi
    change driver.ε⁻¹ * ((driver.red _ _ color).embed _).slack p = entry i at eq
    rw [BlockingRow.slack_embed] at eq
    have above := lists.above_resource clock.rows driver.resRows driver.clockSmall (fun r => driver.resSmall r.val)
      resNorm resZero feas t
    have weighted := (Target.resource.tight_row_estimates driver.q j m entry driver.positive row (resNorm r)
      tight (Target.resource.displacement_nonneg start stop m above)
      (fun i => (lists.resource_least p).2 (mem_range_self i)) (factor_bound _ (driver.resSmall r.val))).2 i
    have bound := weighted.trans (mul_le_mul_of_nonneg_left (resBounds r j stop) driver.positive.le)
    have excess : entry i - m.resource ≤ driver.ε*C/row.coefficients i :=
      (le_div_iff₀ hi).mpr (by simpa only [mul_comm (row.coefficients i),Target.value,row] using bound)
    have upper := mul_le_mul_of_nonneg_left (reciprocal r i hi) (mul_nonneg driver.positive.le cp)
    rw [div_eq_mul_inv] at excess
    exact eq.le.trans (by linarith [excess.trans upper])

end HirschJournal.Driver.Data
