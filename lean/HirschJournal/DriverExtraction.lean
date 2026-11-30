import HirschJournal.EndpointColor
import HirschJournal.DriverResource
import HirschJournal.ProbeFloors
import HirschJournal.Stages

/-!
# Extracting the physical and full passages from one driver (§3)

The witnesses for the early and late alternatives are actual entries of the
single physical list. The other three alternatives use the two full clock
windows and the projected resource window, respectively. The hypotheses on
the scheduler are its pair separation and its resource certificate near a probe.
-/

noncomputable section

open Set

namespace HirschJournal.Driver.Data

variable {allowance : ℕ}

open FixedPolygon

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client Jump : Type} [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable (driver : Data scheduler clock resource Color Client Jump)

/-- §3. For a fixed driver, a viable projected resource certificate throughout
every probe band and the ordinary separation inequalities suffice for passage
extraction. The costs are those of the two actual inputs on their own lists. -/
theorem extracts {n m D : ℕ} (parents : Fin n → Episode) (bands : ProbeBands (Fin n × Color))
    (inside : ∀ i c, (parents i).left < bands.center (i,c)-3*bands.width ∧
      bands.center (i,c)+3*bands.width < (parents i).right)
    (phaseFloor : ∀ i c x, x ∈ (parents i).passage.interval →
      (x ≤ (bands.center (i,c):ℝ)-bands.width →
        (driver.floor c false).value x - (driver.floor c true).value x = 0) ∧
      ((bands.center (i,c):ℝ)+bands.width ≤ x →
        (driver.floor c false).value x - (driver.floor c true).value x = 3*(driver.q:ℝ)+1))
    (caps : ∀ c b x, x ≤ 1 → (driver.floor c b).value x ≤ driver.cap)
    {epClock epResource : Fin m → Episode} (clockHard : clock.Hard epClock D allowance)
    (resHard : resource.Hard epResource D allowance) (sc : Episode.Separated epClock) (sr : Episode.Separated epResource)
    (many : clock.MoreThan allowance) (clockNorm : ∀ r, (clock.rows r).totalWeight = 1)
    (clockZero : ∀ i, ∃ r, clock.rows r = BlockingRow.zeroFloor i)
    (resNorm : ∀ r, (resource.rows r).totalWeight = 1)
    {C η : ℝ} (cp : 0 ≤ C) (small : 2*driver.ε*C < 1/8)
    (scale : driver.ε*(driver.cap+1) ≤ η)
    (separate : (23/20 : ℝ)*(2*driver.ε*C) < 1/(80*(driver.q:ℝ)))
    (clockBounds : ∀ r j, j ≤ 3*driver.q → ∀ w, |w| ≤ driver.cap →
      |(clock.rows r).bound (1/2+4*(w-(j:ℝ)))| ≤ C)
    (resBounds : ∀ r j, j ≤ 3*driver.q → ∀ w, |w| ≤ driver.cap →
      |(driver.resRows r).bound (1/2+4*(w-(j:ℝ)))| ≤ C)
    (pair : ∀ x, Feasible driver.system.rows x → ∀ k a b, a ≠ b →
      2*η < driver.classSlack a x k + driver.classSlack b x k)
    (enough : 2 * Fintype.card (Σ i, driver.Class i) < Fintype.card Color)
    (clients : ∀ i c (t : Fin driver.q) x, driver.system.qualifiesAt allowance x →
      x.1 ∈ Icc ((bands.center (i,c):ℝ)-3*bands.width) ((bands.center (i,c):ℝ)+3*bands.width) →
      ((driver.lists c).observed x).horizontal ∈ window (ColorLists.resourceIndex t) →
      ∃ (U : Set Client) (_ : Fintype U), Viable resource.roots (driver.represented '' U) ∧
        Module.finrank ℝ (restrictedKernel driver.resRows U
          ((driver.lists c).resourcePacket.resourceReading driver.q (ColorLists.resourceIndex t) driver.ε x)) ≤ allowance) :
    ∃ child : Fin (Fintype.card (Fin n × Color)*2) → Episode,
      Episode.Separated child ∧ driver.system.Extracts parents child driver.q (m*D) allowance := by
  classical
  obtain ⟨order,ordered⟩ := bands.one_physical_list
  let child z := bands.physical (order z).1 (order z).2
  refine ⟨child,(fun i j ne => (lt_or_gt_of_ne ne).imp (ordered i j) (ordered j i)),?_⟩
  have rn (r : driver.ResLabel) : (driver.resRows r).totalWeight = 1 :=
    ((resource.rows r.val).onRepresented_weight driver.represented r.property).trans (resNorm r.val)
  apply System.extracts_of_windows
  intro i p path cross
  have l : p.left ∈ p.interval := ⟨le_rfl,p.left_lt_right.le⟩
  have r : p.right ∈ p.interval := ⟨p.left_lt_right.le,le_rfl⟩
  let ends : Set (Point driver.system.Coord) := {path.point p.left,path.point p.right}
  have atEnd (x) (hx : x ∈ ends) : ∃ z ∈ p.interval, path.point z = x := by
    rcases hx with rfl | h
    · exact ⟨_,l,rfl⟩
    · exact ⟨_,r,(mem_singleton_iff.mp h).symm⟩
  have quals (x) (hx : x ∈ ends) : driver.system.qualifiesAt allowance x := by
    obtain ⟨z,hz,rfl⟩ := atEnd x hx
    exact path.qualifying z hz
  have inSlab (z) (hz : z ∈ p.interval) : path.time z ≤ 1 := by
    have high : ((parents i).right:ℝ) < 1 := by exact_mod_cast (parents i).interior
    exact (cross.1 hz).2.trans high.le
  have endCaps (x) (hx : x ∈ ends) (c b) : (driver.floor c b).value x.1 ≤ driver.cap := by
    obtain ⟨z,hz,rfl⟩ := atEnd x hx
    exact caps c b _ (inSlab z hz)
  obtain ⟨c,floors⟩ := driver.endpoint_color _ _ quals many clockNorm rn endCaps cp small scale
    clockBounds resBounds (fun x hx => by obtain ⟨_,_,feas,_,_⟩ := quals x hx; exact pair x feas) enough
  let probe := (bands.center (i,c):ℝ)
  let w := (bands.width:ℝ)
  let horizontal z := ((driver.lists c).observed (path.point z)).horizontal
  have wpos : 0 < w := by dsimp [w]; exact_mod_cast bands.positive
  have low : ((parents i).left:ℝ) < probe-3*w := by dsimp [w,probe]; exact_mod_cast (inside i c).1
  have high : probe+3*w < (parents i).right := by dsimp [w,probe]; exact_mod_cast (inside i c).2
  have he (z) (hz : z ∈ p.interval) (e : path.point z ∈ ends) :
      (path.time z = (parents i).left → horizontal z = 0) ∧
      (path.time z = (parents i).right → horizontal z = 3*(driver.q:ℝ)+1) := by
    rw [show horizontal z = _ from floors _ e]
    have f := phaseFloor i c _ (cross.1 hz)
    exact ⟨fun eq => f.1 (show path.time z ≤ probe-w by linarith),
      fun eq => f.2 (show probe+w ≤ path.time z by linarith)⟩
  have hl := he p.left l (by simp [ends])
  have hr := he p.right r (by simp [ends])
  have crossEnds : (horizontal p.left ≤ 0 ∧ 3*(driver.q:ℝ)+1 ≤ horizontal p.right) ∨
      (horizontal p.right ≤ 0 ∧ 3*(driver.q:ℝ)+1 ≤ horizontal p.left) := by
    rcases cross.2 with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨(hl.1 a).le,(hr.2 b).ge⟩
    · exact Or.inr ⟨(hr.1 b).le,(hl.2 a).ge⟩
  refine ⟨probe,w,horizontal,order.symm ((i,c),false),order.symm ((i,c),true),
    (driver.lists c).continuous_horizontal.comp_continuousOn path.continuous,crossEnds,?_,?_,?_⟩
  · simpa [child] using (bands.in_overlaps (i,c)).1
  · simpa [child] using (bands.in_overlaps (i,c)).2
  intro j kind part within phasewindow win
  let trimmed := path.trim within
  have sub := Icc_subset_Icc within.1 within.2
  have bounds (z) (hz : z ∈ part.interval) : |horizontal z| ≤ driver.cap := by
    obtain ⟨_,_,feas,_,_⟩ := path.qualifying z (sub hz)
    exact (driver.observed_bounds feas c (fun b => caps c b _ (inSlab z (sub hz)))).1
  have chargeClock (b : Bool)
      (window : part.Crosses horizontal (windowPassage (ColorLists.clockIndex j b)))
      (phase : ∀ z ∈ part.interval, (driver.floor c false).value (path.time z) -
        (driver.floor c true).value (path.time z) = (if b then 3*(driver.q:ℝ)+1 else 0)) :=
    driver.clock_crossing clockHard sc many clockNorm clockZero rn c b j trimmed window phase
      (fun z hz k => caps c k _ (inSlab z (sub hz)))
      (fun z hz row j hj => clockBounds row j hj _ (bounds z hz))
      (fun z hz row j hj => resBounds row j hj _ (bounds z hz)) separate small
  fin_cases kind
  · apply chargeClock false win
    intro z hz
    exact (phaseFloor i c _ (cross.1 (sub hz))).1 (phasewindow hz)
  · apply chargeClock true win
    intro z hz
    exact (phaseFloor i c _ (cross.1 (sub hz))).2 (phasewindow hz)
  · apply driver.resource_crossing resHard sr resNorm c j trimmed win
    intro z hz
    exact clients i c j _ (path.qualifying z (sub hz)) (phasewindow hz) (win.1 hz)

end HirschJournal.Driver.Data
