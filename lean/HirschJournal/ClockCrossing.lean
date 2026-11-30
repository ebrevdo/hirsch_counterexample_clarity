import HirschJournal.TangentEligibility
import HirschJournal.PacketCost
import HirschJournal.BaseStage

/-!
# A full clock crossing in an actual driver (§3)

On the early or late phase the two floor values have prescribed difference.
The selected clock is therefore strictly above its floor on the window.
Tangent separation, the kernel lift, and the exact chord charge then give
the full ND bound. The statement includes backtracking in both time variables.
-/

noncomputable section

open Set AffineMap
open scoped BigOperators

namespace HirschJournal.Driver.Data

variable {allowance : ℕ}

open FixedPolygon

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client Jump : Type} [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable (driver : Data scheduler clock resource Color Client Jump)

theorem clock_crossing {n D : ℕ} {ep : Fin n → Episode} (hard : clock.Hard ep D allowance)
    (sep : Episode.Separated ep) (many : clock.MoreThan allowance)
    (clockNorm : ∀ r, (clock.rows r).totalWeight = 1)
    (clockZero : ∀ i, ∃ r, clock.rows r = BlockingRow.zeroFloor i)
    (resNorm : ∀ r, (driver.resRows r).totalWeight = 1)
    (color : Color) (late : Bool) (t : Fin driver.q)
    {part : Passage} (path : driver.system.Path part allowance)
    (window : part.Crosses (fun z => ((driver.lists color).observed (path.point z)).horizontal)
      (windowPassage (ColorLists.clockIndex t late)))
    (phases : ∀ z ∈ part.interval, (driver.floor color false).value (path.time z) -
      (driver.floor color true).value (path.time z) = (if late then 3*(driver.q:ℝ)+1 else 0))
    (cap : ∀ z ∈ part.interval, ∀ b, (driver.floor color b).value (path.time z) ≤ driver.cap)
    {C : ℝ}
    (clockBound : ∀ z ∈ part.interval, ∀ r k, k ≤ 3*driver.q →
      |(clock.rows r).bound (rawTime k ((driver.lists color).observed (path.point z)))| ≤ C)
    (resBound : ∀ z ∈ part.interval, ∀ r k, k ≤ 3*driver.q →
      |(driver.resRows r).bound (rawTime k ((driver.lists color).observed (path.point z)))| ≤ C)
    (scale : (23/20 : ℝ)*(2*driver.ε*C) < 1/(80*(driver.q:ℝ))) (smallShift : 2*driver.ε*C < 1/8) :
    n*D ≤ part.breakCount path.breaks := by
  classical
  let lists := driver.lists color
  let idx := ColorLists.clockIndex t late
  let target := clockTarget late
  let packet := lists.clockPacket late
  let m z := lists.observed (path.point z)
  let entry z i := (path.point z).2 (clockIn scheduler clock color late i)
  obtain ⟨start,stop⟩ := ColorLists.clockIndex_bounds t late
  have qpos := Nat.zero_lt_of_lt t.isLt
  have valid (z : ℝ) (hz : z ∈ part.interval) :
      clock.qualifiesAt allowance (target.read driver.q idx (m z) (entry z) driver.ε) ∧
        |target.displacement driver.q idx (m z)| < 1/8 := by
    have qualifies := path.qualifying z hz
    obtain ⟨_,_,feas,_,_⟩ := qualifies
    have feasible := driver.feasible_components feas
    have inside : (m z).horizontal ∈ FixedPolygon.window idx := window.1 hz
    have above := lists.above_clock clock.rows driver.resRows driver.clockSmall (fun r => driver.resSmall r.val)
      clockNorm clockZero (feasible.2.2 color) t late
    have minimum (i) : target.value (m z) ≤ entry z i := by
      have b := (lists.clock_least late (path.point z)).2 (Or.inl (mem_range_self i))
      cases late <;> exact b
    have bounds (b : Bool) := lists.clock_bounds b (path.point z) ((driver.floor color b).value (path.time z))
      (cap z hz b) (feasible.2.1 color b)
    have floorStrict : (driver.floor color late).value (path.time z) < target.value (m z) := by
      have phase := phases z hz
      have lo : 0 < (idx : ℝ) := by exact_mod_cast start
      have lo1 : (1:ℝ) ≤ idx := by exact_mod_cast start
      have hi : (idx : ℝ) ≤ 3*(driver.q:ℝ) := by exact_mod_cast stop
      have hw : (idx:ℝ)-1/4 ≤ (m z).horizontal ∧ (m z).horizontal ≤ (idx:ℝ)+1/4 := inside
      cases late
      · apply early_clock_floor_strict (m z) (bounds true).1
        · exact sub_eq_zero.mp phase
        · linarith
      · apply late_clock_floor_strict (m z) (bounds false).1 phase
        change (m z).horizontal < 3*(driver.q:ℝ)+1
        linarith
    have cert := driver.clock_qualifies (path.qualifying z hz) color late t clockNorm
      (fun i => floorStrict.trans_le (minimum i))
      (fun w active => driver.tangent_of_tight feas color qpos inside above clockNorm resNorm
        (clockBound z hz) (resBound z hz) scale w active)
    exact ⟨cert,target.displacement_lt_of_qualifies start stop (m z) (entry z) driver.positive
      clockNorm driver.clockSmall above minimum (fun r => clockBound z hz r _ stop) smallShift many cert⟩
  have equalRead (z) : packet.reading clock target driver.q idx driver.ε (path.point z) =
      target.read driver.q idx (m z) (entry z) driver.ε := by
    change target.read _ _ (packet.minima _) _ _ = _
    have sameMin : packet.minima (path.point z) = m z := lists.clock_observed late _
    rw [sameMin]
    congr 1 
  apply System.charge_packet_window (outer := driver.system) (inner := clock) packet target start stop driver.positive clockNorm driver.clockSmall
    (fun r c => ⟨.inr (.inr ⟨color,t,.inl ⟨late,.inl ⟨r,c⟩⟩⟩),rfl⟩) hard sep path
  · intro z hz
    rw [equalRead]
    exact (valid z hz).1
  · dsimp only
    rw [equalRead,equalRead]
    have l := (valid part.left ⟨le_rfl,part.left_lt_right.le⟩).2
    have r := (valid part.right ⟨part.left_lt_right.le,le_rfl⟩).2
    rcases window.2 with ⟨low,high⟩|⟨high,low⟩
    · exact Or.inl ((target.reading_times_straddle _ _ _ _ (entry part.left) (entry part.right) driver.ε low high l r).imp LT.lt.le LT.lt.le)
    · exact Or.inr ((target.reading_times_straddle _ _ _ _ (entry part.right) (entry part.left) driver.ε low high r l).imp LT.lt.le LT.lt.le)

end HirschJournal.Driver.Data
