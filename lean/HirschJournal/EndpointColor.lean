import HirschJournal.RedMinimum

/-!
# The horizontal reading at both ends of a passage (§3)

The clock floors bound the horizontal coordinate before the resource scale is
chosen. Together with the ordinary pair rows this gives one inactive color
at both endpoints. Its two readings are the prescribed floor differences.
-/

noncomputable section

open Set

namespace HirschJournal.Driver.Data

variable {allowance : ℕ}

open FixedPolygon

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client Jump : Type} [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable (driver : Data scheduler clock resource Color Client Jump)

/-- Both clock minima lie in the common interval from zero to the cap. -/
theorem observed_bounds {p : Point (Coord scheduler clock Color)} (feasible : Feasible driver.system.rows p)
    (color : Color) (cap : ∀ b, (driver.floor color b).value p.1 ≤ driver.cap) :
    let m := (driver.lists color).observed p
    |m.horizontal| ≤ driver.cap ∧ 0 ≤ m.a + m.c := by
  have bounds (b) := (driver.lists color).clock_bounds b p _ (cap b) ((driver.feasible_components feasible).2.1 color b)
  have a := bounds false
  have c := bounds true
  change (driver.floor color false).value p.1 ≤ ((driver.lists color).observed p).a ∧
    ((driver.lists color).observed p).a ≤ driver.cap at a
  change (driver.floor color true).value p.1 ≤ ((driver.lists color).observed p).c ∧
    ((driver.lists color).observed p).c ≤ driver.cap at c
  have a0 := (driver.floor color false).one_le p.1
  have c0 := (driver.floor color true).one_le p.1
  change |((driver.lists color).observed p).a - ((driver.lists color).observed p).c| ≤ driver.cap ∧ _
  constructor
  · apply abs_le.mpr; constructor <;> linarith [a.1,a.2,c.1,c.2]
  · linarith [a.1,c.1]

private theorem tangent_le_cap {Q j : ℕ} {w cap : ℝ} (stop : j ≤ 3*Q) (bounded : |w| ≤ cap) :
    tangent Q j w ≤ cap := by
  have cp : 0 ≤ cap := (abs_nonneg w).trans bounded
  rw [tangent_eq_slope_sub]
  have intercept : 0 ≤ interceptMagnitude Q j := by unfold interceptMagnitude; positivity
  rcases Nat.eq_zero_or_pos j with zero | pos
  · simp [zero,slope,interceptMagnitude,cp]
  · have bound := slope_bounds pos stop
    have upper := mul_le_mul_of_nonneg_left ((le_abs_self w).trans bounded) bound.1.le
    have prod : slope Q j * cap ≤ 1*cap := mul_le_mul_of_nonneg_right (by linarith [bound.2]) cp
    linarith

/-- §3. One and the same color reads its floor differences at two qualifying
points. The pair inequalities concern the ordinary scheduler on these points. -/
theorem endpoint_color (p q : Point (Coord scheduler clock Color))
    (qual : ∀ x ∈ ({p,q} : Set _), driver.system.qualifiesAt allowance x)
    (many : clock.MoreThan allowance) (clockNorm : ∀ r, (clock.rows r).totalWeight = 1)
    (resNorm : ∀ r, (driver.resRows r).totalWeight = 1)
    (caps : ∀ x ∈ ({p,q} : Set _), ∀ c b, (driver.floor c b).value x.1 ≤ driver.cap)
    {C η : ℝ} (cp : 0 ≤ C) (small : 2*driver.ε*C < 1/8)
    (scale : driver.ε*(driver.cap+1) ≤ η)
    (clockBounds : ∀ r j, j ≤ 3*driver.q → ∀ w, |w| ≤ driver.cap →
      |(clock.rows r).bound (1/2+4*(w-(j:ℝ)))| ≤ C)
    (resBounds : ∀ r j, j ≤ 3*driver.q → ∀ w, |w| ≤ driver.cap →
      |(driver.resRows r).bound (1/2+4*(w-(j:ℝ)))| ≤ C)
    (pair : ∀ x ∈ ({p,q} : Set _), ∀ k a b, a ≠ b →
      2*η < driver.classSlack a x k + driver.classSlack b x k)
    (enough : 2 * Fintype.card (Σ i, driver.Class i) < Fintype.card Color) :
    ∃ c, ∀ x ∈ ({p,q} : Set _), ((driver.lists c).observed x).horizontal =
      (driver.floor c false).value x.1 - (driver.floor c true).value x.1 := by
  have witness (x) (hx : x ∈ ({p,q} : Set _)) (c : Color) (active : driver.Active x c) :
      ∃ k, driver.classSlack c x k ≤ η := by
    obtain ⟨_,_,feasible,_,_⟩ := qual x hx
    obtain ⟨horizontal,lower⟩ := driver.observed_bounds feasible c (caps x hx c)
    obtain ⟨k,hk⟩ := driver.red_at_active feasible c active clockNorm resNorm cp
      (fun r j hj => clockBounds r j hj _ horizontal) (fun r j hj => resBounds r j hj _ horizontal)
      (fun _ hj => tangent_le_cap hj horizontal) lower
    have le : driver.cap + (23/20)*(2*driver.ε*C) ≤ driver.cap+1 := by linarith
    exact ⟨k,(hk.trans (mul_le_mul_of_nonneg_left le driver.positive.le)).trans scale⟩
  have hp : p ∈ ({p,q} : Set _) := by simp
  have hq : q ∈ ({p,q} : Set _) := by simp
  obtain ⟨c,first,last⟩ := driver.common_inactive p q (witness p hp) (witness q hq) (pair p hp) (pair q hq) enough
  refine ⟨c,?_⟩
  intro x hx
  have inactive : ¬driver.Active x c := by rcases hx with rfl | h; exact first; exact (mem_singleton_iff.mp h) ▸ last
  exact congrArg₂ Sub.sub (driver.floor_at_inactive (qual x hx) many c false inactive (caps x hx c false))
    (driver.floor_at_inactive (qual x hx) many c true inactive (caps x hx c true))

end HirschJournal.Driver.Data
