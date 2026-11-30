import HirschJournal.ClockLift
import HirschJournal.WindowScale

/-!
# Uniqueness of the tangent at a tight driver row (§3)

The least slack of a finite family of nonnegative numbers is zero when one
member vanishes. For an input expansion this gives a tight input row at its
reading. For a cap row it puts the observed minima on its tangent. The
uniform scale excludes both possibilities away from their tangent window.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.FixedPolygon

private theorem zero_least {I : Type} (f : I → ℝ) {v : ℝ} (least : IsLeast (range f) v)
    (feas : ∀ i, 0 ≤ f i) {i : I} (active : f i = 0) : v = 0 := by
  obtain ⟨⟨j,eq⟩,lb⟩ := least
  exact le_antisymm ((lb (mem_range_self i)).trans active.le) (eq ▸ feas j)

theorem Packet.tight_reading {I Y : Type} [Fintype I] [Fintype Y] (packet : Packet I Y)
    (target : Target) {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q) {ε : ℝ} (eps : 0 < ε)
    (r : BlockingRow I) (norm : r.totalWeight = 1) (small : |4*ε*r.bound.linear 1| ≤ 1/8)
    (p : Point Y) (feas : ∀ c, 0 ≤ (packet.row target start stop ε r small c).slack p)
    {c} (active : (packet.row target start stop ε r small c).slack p = 0) :
    r.slack (target.read Q j (packet.minima p) (fun i => packet.minimum (.inl i) p) ε) = 0 :=
  (mul_eq_zero.mp (zero_least _ (packet.scaled_reading_is_least target start stop eps r norm small p)
    feas active)).resolve_left eps.ne'

theorem factor_bound (t : Target) {ε slope : ℝ} (small : |4*ε*slope| ≤ 1/8) :
    1/2 ≤ 1+4*ε*t.sign*slope := by
  obtain ⟨low,high⟩ := abs_le.mp small
  cases t <;> simp [Target.sign] <;> linarith

end HirschJournal.FixedPolygon

namespace HirschJournal.Driver.Data

open FixedPolygon

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client Jump : Type} [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable (driver : Data scheduler clock resource Color Client Jump)

theorem tangent_of_tight {p : Point (Coord scheduler clock Color)} (feasible : Feasible driver.system.rows p)
    (color : Color) {j : ℕ} (qpos : 0 < driver.q)
    (inWindow : ((driver.lists color).observed p).horizontal ∈ window j)
    (above : tangent driver.q j ((driver.lists color).observed p).horizontal ≤
      ((driver.lists color).observed p).vertical)
    (clockNorm : ∀ r, (clock.rows r).totalWeight = 1) (resNorm : ∀ r, (driver.resRows r).totalWeight = 1)
    {C : ℝ} (clockBounds : ∀ r a, a ≤ 3*driver.q →
      |(clock.rows r).bound (rawTime a ((driver.lists color).observed p))| ≤ C)
    (resBounds : ∀ r a, a ≤ 3*driver.q →
      |(driver.resRows r).bound (rawTime a ((driver.lists color).observed p))| ≤ C)
    (scale : (23/20 : ℝ)*(2*driver.ε*C) < 1/(80*(driver.q : ℝ)))
    (w : driver.WindowLabel color) (active : (driver.row (.inr (.inr ⟨color,w⟩))).slack p = 0) :
    driver.tangentNumber w = j := by
  classical
  let lists := driver.lists color
  let m := lists.observed p
  have feas := (driver.feasible_components feasible).2.2 color
  by_contra ne
  rcases w with ⟨t,⟨b,⟨r,choice⟩|cap⟩ | ⟨r,choice⟩⟩
  · let a := ColorLists.clockIndex t b
    obtain ⟨start,stop⟩ := ColorLists.clockIndex_bounds t b
    have tight := (lists.clockPacket b).tight_reading (clockTarget b) start stop driver.positive (clock.rows r)
      (clockNorm r) (driver.clockSmall r) p (fun c => feas ⟨t,.inl ⟨b,.inl ⟨r,c⟩⟩⟩) active
    have min (i) : (clockTarget b).value m ≤ (lists.clockPacket b).minimum (.inl i) p := by
      rw [lists.single_entry]
      have le := (lists.clock_least b p).2 (Or.inl (mem_range_self i))
      cases b <;> exact le
    have out := (clockTarget b).other_window_not_tight qpos (Ne.symm ne) start stop m inWindow above
      _ min driver.positive (clock.rows r) (clockNorm r) (clockBounds r a stop) scale (factor_bound _ (driver.clockSmall r))
    exact out tight
  · let a := ColorLists.clockIndex t b
    obtain ⟨start,stop⟩ := ColorLists.clockIndex_bounds t b
    have least := lists.installedCap_least b start stop p
    have z := FixedPolygon.zero_least _ least (fun c => feas ⟨t,.inl ⟨b,.inr c⟩⟩) active
    have targetCap : (clockTarget b).value m ≤ lists.cap := by
      have le := (lists.clock_least b p).2 (Or.inr rfl)
      cases b <;> exact le
    have eq := (clockTarget b).lowered_value_eq_idleTarget start stop m
    rw [Target.lower_value] at eq
    have gap := tangent_gap_on_window qpos (Ne.symm ne) inWindow
    have denom := (clockTarget b).denominator_pos start stop
    have pos : 0 < (clockTarget b).displacement driver.q a m := by
      apply div_pos _ denom
      have strict : 0 < 1/(80*(driver.q : ℝ)) := by positivity
      change 1/(80*(driver.q : ℝ)) ≤ tangent driver.q j m.horizontal - tangent driver.q a m.horizontal at gap
      linarith
    change lists.cap - (clockTarget b).idleTarget driver.q a m = 0 at z
    change (clockTarget b).value m - (clockTarget b).displacement driver.q a m = (clockTarget b).idleTarget driver.q a m at eq
    linarith
  · let a := ColorLists.resourceIndex t
    obtain ⟨start,stop⟩ := ColorLists.resourceIndex_bounds t
    have tight := lists.resourcePacket.tight_reading .resource start stop driver.positive (driver.resRows r)
      (resNorm r) (driver.resSmall r.val) p (fun c => feas ⟨t,.inr ⟨r,c⟩⟩) active
    have min (i) := (lists.resource_least p).2 (mem_range_self i)
    exact Target.resource.other_window_not_tight qpos (Ne.symm ne) start stop m inWindow above
      _ min driver.positive (driver.resRows r) (resNorm r) (resBounds r a stop) scale
      (factor_bound _ (driver.resSmall r.val)) tight

end HirschJournal.Driver.Data
