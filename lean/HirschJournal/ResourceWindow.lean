import HirschJournal.DriverProbe
import HirschJournal.ProbeParameters
import HirschJournal.DriverResource

/-!
# The full resource-window certificate in the actual driver (§3)

Service is required only at vertices of the fixed-time scheduler restriction.
Uniform stability, the actual red-slack estimates and tangent separation
transfer it to all qualifying points of the outer path in the probe band.
The client set produced at a point is allowed to depend on that point.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Driver.Data

variable {allowance : ℕ}

open FixedPolygon FixedNormals

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client Jump : Type} [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable (driver : Data scheduler clock resource Color Client Jump)

omit [Fintype Color] [Nonempty Client] [Fintype Jump] in
/-- Projecting the full resource keeps each represented client's zero floor. -/
theorem represented_zero (floor : ∀ i, ∃ r, resource.rows r = BlockingRow.zeroFloor i) :
    ∀ i, ∃ r, driver.resRows r = BlockingRow.zeroFloor i := by
  classical
  intro i
  obtain ⟨r,eq⟩ := floor (driver.represented i)
  have sup : (resource.rows r).SupportedOn (range driver.represented) := by
    intro j pos
    rw [eq] at pos
    by_contra outside
    have ne : driver.represented i ≠ j := fun h => outside ⟨i,h⟩
    simp [BlockingRow.zeroFloor,ne] at pos
  refine ⟨⟨r,sup⟩,?_⟩
  change (resource.rows r).onRepresented driver.represented sup = BlockingRow.zeroFloor i
  generalize row_eq : resource.rows r = row at sup ⊢
  have same := row_eq.symm.trans eq
  subst row
  simp [BlockingRow.onRepresented,BlockingRow.zeroFloor,eq]

open Classical in
/-- The scheduler ingredients at a fixed probe. Both use only the supported
rows of the scheduler and its shared client-color parameters. -/
def ProbeService (s : ℝ) (c : Color) (parameter : Color × Client → ℝ) : Prop :=
  ∀ V : Set scheduler.Coord, Viable scheduler.roots V →
    parameter ∈ genericParameters (groupedSlack (restrictedNormal driver.probeRow V)
      (driver.probeFixed V s parameter) (fun r => driver.group r.val)) ∧
    ∀ b : RowBasis (restrictedNormal driver.probeRow V),
      (∀ r, 0 ≤ b.slack r (fun r => (driver.probeRow r.val).bound s)) →
      Viable resource.roots (driver.represented '' representedClients b (fun r => driver.group r.val)
        (fun r => (driver.probeRow r.val).bound s) c)

/-- §3, the resource part of the crossing lemma. A sufficiently narrow band
and small scale work for all retained coordinate sets of this polygon driver. -/
theorem window_clients {p : Point (Coord scheduler clock Color)} (qual : driver.system.qualifiesAt allowance p)
    {s : ℝ} (color : Color) (t : Fin driver.q) (parameter : Color × Client → ℝ)
    (service : driver.ProbeService s color parameter)
    (inside : ((driver.lists color).observed p).horizontal ∈ window (ColorLists.resourceIndex t))
    (caps : ∀ c b, (driver.floor c b).value p.1 ≤ driver.cap)
    (clockNorm : ∀ r, (clock.rows r).totalWeight = 1) (resNorm : ∀ r, (driver.resRows r).totalWeight = 1)
    (clockZero : ∀ i, ∃ r, clock.rows r = BlockingRow.zeroFloor i)
    (resZero : ∀ i, ∃ r, driver.resRows r = BlockingRow.zeroFloor i)
    {B C T δ : ℝ} (bp : 0 ≤ B) (cp : 0 ≤ C)
    (room : ∀ V, δ ≤ sliceRadius driver.probeRow V s)
    (close : ∀ r : driver.ProbeLabel, |(driver.probeRow r).bound p.1 - (driver.probeRow r).bound s| < δ)
    (eps : driver.ε ≤ 1) (shift : 2*driver.ε*C < 1/8)
    (sep : (23/20 : ℝ)*(2*driver.ε*C) < 1/(80*(driver.q:ℝ)))
    (low : driver.ε*(T+2*driver.cap) < δ) (high : driver.ε*(T+1+C*B) < δ)
    (reciprocal : ∀ r i, 0 < (driver.resRows r).coefficients i → ((driver.resRows r).coefficients i)⁻¹ ≤ B)
    (clockBounds : ∀ r j, j ≤ 3*driver.q → ∀ w, |w| ≤ driver.cap →
      |(clock.rows r).bound (1/2+4*(w-(j:ℝ)))| ≤ C)
    (resBounds : ∀ r j, j ≤ 3*driver.q → ∀ w, |w| ≤ driver.cap →
      |(driver.resRows r).bound (1/2+4*(w-(j:ℝ)))| ≤ C)
    (tangentBound : ∀ j, j ≤ 3*driver.q → ∀ w, |w| ≤ driver.cap → |tangent driver.q j w| ≤ T) :
    ∃ (W : Set Client) (_ : Fintype W), Viable resource.roots (driver.represented '' W) ∧
      Module.finrank ℝ (restrictedKernel driver.resRows W
        ((driver.lists color).resourcePacket.resourceReading driver.q (ColorLists.resourceIndex t) driver.ε p)) ≤ allowance := by
  classical
  obtain ⟨U,finite,feas,served,dim⟩ := qual
  let _ := finite
  let V := keptCoords U
  have hv := (driver.viable_components U served).1
  obtain ⟨generic,bases⟩ := service V hv
  have certificate := driver.resource_probe_radius U s color parameter generic bases
  let margin := sliceRadius driver.probeRow V s
  change 0 < margin ∧ _ at certificate
  have horiz (c) := (driver.observed_bounds feas c (caps c)).1
  have upperC (c r j) (hj : j ≤ 3*driver.q) := clockBounds r j hj _ (horiz c)
  have upperR (c r j) (hj : j ≤ 3*driver.q) := resBounds r j hj _ (horiz c)
  have above := (driver.lists color).above_resource clock.rows driver.resRows driver.clockSmall
    (fun r => driver.resSmall r.val) resNorm resZero ((driver.feasible_components feas).2.2 color) t
  have only := driver.tangent_of_tight feas color (Nat.zero_lt_of_lt t.isLt) inside above clockNorm resNorm
    (upperC color) (upperR color) sep
  have lower (c k) : -δ < driver.classSlack c p k := by
    have bound := driver.red_lower feas c t clockNorm clockZero (caps c) tangentBound k
    linarith only [bound,low]
  have used (c k) (mem : (.inr (c,k) : driver.ProbeLabel) ∈ driver.usedAt U p) : |driver.classSlack c p k| < δ := by
    obtain ⟨d,l,eq,w,_,active,uses⟩ := mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr_injective eq)
    have upper := driver.red_upper feas c w k active uses clockNorm resNorm resZero (caps c) bp cp eps shift
      reciprocal tangentBound (upperC c) (upperR c)
    exact abs_lt.mpr ⟨lower c k,upper.trans_lt high⟩
  obtain ⟨W,iW,viable,rank⟩ := certificate.2 p t feas resNorm only
    (fun r => (close r).trans_le (room V)) (fun c k => (neg_le_neg (room V)).trans_lt (lower c k))
    (fun c k hm => (used c k hm).trans_le (room V))
  exact ⟨W,iW,viable,rank.trans dim⟩

end HirschJournal.Driver.Data
