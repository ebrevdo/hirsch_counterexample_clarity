import HirschJournal.DriverProbeRows

/-!
# From service at a probe to service on a resource window (§3)

Fix the scheduler coordinates retained by an outer certificate. The generic
group raises and the scheduler's service at feasible probe vertices give a
radius before the point on the passage is known. Within it, the actual
ordinary and red slacks satisfy the temporary-slice hypotheses. The motion
uses every tight supported outer equation checked in the preceding section.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Driver.Data

open FixedPolygon FixedNormals

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client Jump : Type} [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable (driver : Data scheduler clock resource Color Client Jump)

/-- §3, transferring the kernel bound. There is a common tolerance for
all points on a resource window with the given retained set. -/
theorem resource_probe_radius (U : Set (Coord scheduler clock Color)) [Fintype U] [Fintype (keptCoords U)]
    [Fintype (driver.keptLabels U)] (s : ℝ) (color : Color) (parameter : Color × Client → ℝ)
    (generic : parameter ∈ genericParameters (groupedSlack (restrictedNormal driver.probeRow (keptCoords U))
      (driver.probeFixed (keptCoords U) s parameter) (fun r => driver.group r.val)))
    (service : ∀ basis : RowBasis (restrictedNormal driver.probeRow (keptCoords U)),
      (∀ r, 0 ≤ basis.slack r (fun r => (driver.probeRow r.val).bound s)) →
      Viable resource.roots (driver.represented '' representedClients basis (fun r => driver.group r.val)
        (fun r => (driver.probeRow r.val).bound s) color)) :
    let δ := stabilityRadius (restrictedNormal driver.probeRow (keptCoords U)) (fun r => (driver.probeRow r.val).bound s) / 2
    0 < δ ∧ ∀ (p : Point (Coord scheduler clock Color)) (t : Fin driver.q),
      Feasible driver.system.rows p →
      (∀ r, (driver.resRows r).totalWeight = 1) →
      (∀ w : driver.WindowLabel color, (driver.row (.inr (.inr ⟨color,w⟩))).slack p = 0 →
        driver.tangentNumber w = ColorLists.resourceIndex t) →
      (∀ r : driver.ProbeLabel, |(driver.probeRow r).bound p.1 - (driver.probeRow r).bound s| < δ) →
      (∀ c k, -δ < driver.classSlack c p k) →
      (∀ c k, (.inr (c,k) : driver.ProbeLabel) ∈ driver.usedAt U p → |driver.classSlack c p k| < δ) →
      ∃ (W : Set Client) (_ : Fintype W), Viable resource.roots (driver.represented '' W) ∧
        Module.finrank ℝ (restrictedKernel driver.resRows W
          ((driver.lists color).resourcePacket.resourceReading driver.q (ColorLists.resourceIndex t) driver.ε p)) ≤
          Module.finrank ℝ (restrictedKernel driver.row U p) := by
  classical
  let V := keptCoords U
  let R := driver.keptLabels U
  let normal := restrictedNormal driver.probeRow V
  let group (r : R) := driver.group r.val
  let fixed := driver.probeFixed V s parameter
  let bounds := groupedBounds fixed group parameter
  have eq : bounds = fun r : R => (driver.probeRow r.val).bound s := funext (driver.probeBounds V s parameter)
  let viable (W : Set Client) := Viable resource.roots (driver.represented '' W)
  obtain ⟨δ,positive,same,transfer⟩ := resource_reading_certificate (InputRow := driver.ResLabel)
    (Y := U → ℝ) normal group fixed parameter generic
    (driver.probe_floors V) color viable (fun b hb => by
      change viable (representedClients b group bounds color)
      change ∀ r, 0 ≤ b.slack r bounds at hb
      rw [eq] at hb ⊢
      exact service b hb)
  change δ = stabilityRadius normal bounds at same
  rw [eq] at same
  change 0 < stabilityRadius normal _ / 2 ∧ _
  rw [← same]
  refine ⟨half_pos positive,?_⟩
  intro p t feasible resNorm eligible close lower small
  let point := probePoint U p
  let ordinary (r : R) := (driver.probeRow r.val).bound p.1
  let used (r : R) := r.val ∈ driver.usedAt U p
  have observed (r : R) : normal r point = (driver.probeRow r.val).normal (p.2 ∘ schedIn scheduler clock Color) :=
    restrictedNormal_apply driver.probeRow V r (p.2 ∘ schedIn scheduler clock Color)
  have feasibleOrd (r : R) (g : group r = none) : ordinary r ≤ normal r point := by
    rw [observed]
    obtain ⟨r|⟨c,k⟩,sup⟩ := r
    · exact sub_nonneg.mp ((driver.feasible_components feasible).1 r)
    · contradiction
  have grouped (r : R) (mem : used r) : group r ≠ none := by
    obtain ⟨c,k,eq,_,_,_,_⟩ := mem
    change driver.group r.val ≠ none
    rw [eq]; exact Option.some_ne_none _
  have ordinaryClose (r : R) (_ : group r = none) : |ordinary r - bounds r| < δ := by
    rw [eq]; exact (close r.val).trans (half_lt_self positive)
  have redLower (r : R) (g : group r ≠ none) : bounds r - δ < normal r point := by
    rw [eq,observed]
    obtain ⟨r|⟨c,k⟩,sup⟩ := r
    · exact (g rfl).elim
    · have ind := (abs_lt.mp (close (.inr (c,k)))).1
      have slack := lower c k
      change -_ < (driver.red k.1 k.2 c).bound p.1 - (driver.red k.1 k.2 c).bound s at ind
      change -_ < (driver.red k.1 k.2 c).normal _ - (driver.red k.1 k.2 c).bound p.1 at slack
      change (driver.red k.1 k.2 c).bound s - δ < (driver.red k.1 k.2 c).normal _
      linarith
  have usedNear (r : R) (mem : used r) : |normal r point - bounds r| < δ := by
    rw [eq,observed]
    have original : r.val ∈ driver.usedAt U p := mem
    obtain ⟨c,k,h,_,_,_,_⟩ := mem
    rw [h] at original
    have good := abs_lt.mp (small c k original)
    have near := abs_lt.mp (close (.inr (c,k)))
    change |(driver.probeRow r.val).normal (p.2 ∘ schedIn scheduler clock Color) - (driver.probeRow r.val).bound s| < δ
    rw [h]
    change |(driver.red k.1 k.2 c).normal _ - (driver.red k.1 k.2 c).bound s| < δ
    let v := (driver.red k.1 k.2 c).normal (p.2 ∘ schedIn scheduler clock Color)
    let b := (driver.red k.1 k.2 c).bound
    change -(δ/2) < v - b p.1 ∧ v - b p.1 < δ/2 at good
    change -(δ/2) < b p.1 - b s ∧ b p.1 - b s < δ/2 at near
    change |v - b s| < δ
    apply abs_lt.mpr; constructor <;> linarith [good.1,good.2,near.1,near.2]
  let e := schedIn scheduler clock Color
  let E := Coordinate.extend (Coordinate.retained e U)
  let read := (driver.lists color).resourcePacket.resourceReading driver.q (ColorLists.resourceIndex t) driver.ε p
  exact transfer point ordinary used feasibleOrd grouped ordinaryClose redLower usedNear driver.positive
    driver.resRows read (fun a : tightSupported driver.row U p => (driver.row a.val).normalOn U)
    E (Coordinate.extend_injective _) (driver.all_probe_rows U p feasible color t resNorm eligible)

end HirschJournal.Driver.Data
