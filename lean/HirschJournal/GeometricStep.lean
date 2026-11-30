import HirschJournal.DriverExtraction
import HirschJournal.DriverScale
import HirschJournal.FloorCapacity

/-!
# A polygon driver from fixed-time scheduler service (§3)

The scheduler, the class representatives and their raises are fixed first.
The proof then chooses the probe bands, clock floors, cap and common polygon
scale, in that order. Every crossing feeds into the one physical episode
list. No pointwise qualification of a window reading is assumed.
-/

noncomputable section

open Set

namespace HirschJournal.Driver.Data

variable {allowance : ℕ}

open FixedPolygon FixedNormals

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client : Type} [Fintype Color] [Fintype Client] [Nonempty Client] {P : ℕ}
variable (seed : Data scheduler clock resource Color Client (Fin P × Bool))

/-- Install the polygon constants after fixing the scheduler and its representatives. -/
def setPolygon (floor : Color → Bool → ClockFloors.Jumps (Fin P × Bool)) (cap ε : ℝ)
    (positive : 0 < ε) (Q : ℕ)
    (cSmall : ∀ r, |4*ε*(clock.rows r).bound.linear 1| ≤ 1/8)
    (rSmall : ∀ r, |4*ε*(resource.rows r).bound.linear 1| ≤ 1/8) : Data scheduler clock resource Color Client (Fin P × Bool) :=
  {seed with floor := floor,cap := cap,ε := ε,positive := positive,q := Q,clockSmall := cSmall,resSmall := rSmall}

/-- §3, crossing lemma. Starting from service at the finitely many probe
vertices and ordinary pair separation, build the geometric part of one
invocation for an arbitrary incoming list of up to P episodes. -/
theorem extracting_polygon {n m D Q : ℕ} (qpos : 0 < Q)
    (parents : Fin n → Episode) (separated : Episode.Separated parents) (capacity : n ≤ P)
    (probe : Fin n × Color → ℚ) (distinct : Function.Injective probe)
    (inside : ∀ z : Fin n × Color, (parents z.1).left < probe z ∧ probe z < (parents z.1).right)
    (parameter : Color × Client → ℝ) (service : ∀ i c, seed.ProbeService (probe (i,c)) c parameter)
    {η : ℝ} (ηpos : 0 < η) (pair : ∀ p, Feasible scheduler.rows p →
      ∀ (k : Σ i, seed.Class i) (a b : Color), a ≠ b →
        2*η < (seed.red k.1 k.2 a).slack p + (seed.red k.1 k.2 b).slack p)
    (enough : 2*Fintype.card (Σ i, seed.Class i) < Fintype.card Color)
    {ec er : Fin m → Episode} (sc : Episode.Separated ec) (sr : Episode.Separated er)
    (clockHard : clock.Hard ec D allowance) (resHard : resource.Hard er D allowance) (many : clock.MoreThan allowance)
    (clockNorm : ∀ r, (clock.rows r).totalWeight = 1) (resNorm : ∀ r, (resource.rows r).totalWeight = 1)
    (clockZero : ∀ i, ∃ r, clock.rows r = BlockingRow.zeroFloor i)
    (resZero : ∀ i, ∃ r, resource.rows r = BlockingRow.zeroFloor i) :
    ∃ floor cap ε pos cSmall rSmall,
      let driver := seed.setPolygon floor cap ε pos Q cSmall rSmall
      ∃ children : Fin (Fintype.card (Fin n × Color)*2) → Episode, Episode.Separated children ∧
        driver.system.Extracts parents children Q (m*D) allowance := by
  obtain ⟨δ,δpos,room,limit,limPos,boundAt⟩ := uniform_probe_room seed.probeRow probe
  obtain ⟨bands,centers,margin⟩ := ProbeBands.choose_inside (fun z : Fin n × Color => parents z.1)
    probe (fun _ => limit) inside distinct (fun _ => limPos)
  have fits (i c) : (parents i).left < bands.center (i,c)-3*bands.width ∧
      bands.center (i,c)+3*bands.width < (parents i).right := by
    rw [centers]; exact ⟨(margin (i,c)).1,(margin (i,c)).2.1⟩
  have height : (0:ℝ) ≤ 3*(Q:ℝ)+1 := by positivity
  obtain ⟨smallFloor,phases⟩ := bands.exists_floors parents separated fits height
  let floor c b := (smallFloor c b).extend (ClockFloors.Jumps.reserve capacity)
  have same (c b x) : (floor c b).value x = (smallFloor c b).value x := ClockFloors.Jumps.extend_value .. 
  obtain ⟨cap,_,capBounds⟩ := ClockFloors.exists_cap floor
  obtain ⟨C,T,B,ε,cp,bp,pos,eps,cBound,rBound,tBound,recip,cSmall,rSmall,shift,spacing,pairScale,low,high⟩ :=
    choose_driver_scale clock resource Q qpos cap δ η δpos ηpos
  let driver := seed.setPolygon floor cap ε pos Q cSmall rSmall
  refine ⟨floor,cap,ε,pos,cSmall,rSmall,?_⟩
  have rn (r : driver.ResLabel) : (driver.resRows r).totalWeight = 1 :=
    ((resource.rows r.val).onRepresented_weight driver.represented r.property).trans (resNorm r.val)
  refine driver.extracts parents bands fits ?_ capBounds clockHard resHard sc sr many clockNorm clockZero resNorm cp
    shift pairScale spacing cBound (fun r => rBound r.val) (fun x hx => pair _ ((driver.feasible_components hx).1)) enough ?_
  · intro i c x hx
    change (_ → (floor c false).value x-(floor c true).value x=0) ∧ (_ → (floor c false).value x-(floor c true).value x=3*(Q:ℝ)+1)
    rw [same,same]
    exact phases i c x hx
  · intro i c t x qual band window
    have width : 3*(bands.width:ℝ) < limit := by exact_mod_cast (margin (i,c)).2.2
    have upper : x.1 ≤ 1 := band.2.trans (by exact_mod_cast (bands.rightInside (i,c)).le)
    have near : |x.1-(probe (i,c):ℝ)| < limit := by
      rw [centers] at band
      exact (abs_le.mpr ⟨by linarith [band.1],by linarith [band.2]⟩).trans_lt width
    exact driver.window_clients qual c t parameter (service i c) window (fun a b => capBounds a b _ upper)
      clockNorm rn clockZero (driver.represented_zero resZero) bp cp (fun V => room V (i,c))
      (fun r => boundAt (i,c) r x.1 near) eps shift spacing low high
      (fun r j hj => recip r.val (driver.represented j) hj) cBound (fun r => rBound r.val) tBound

end HirschJournal.Driver.Data
