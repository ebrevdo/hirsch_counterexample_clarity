import HirschJournal.ProjectedCost
import HirschJournal.ClockCrossing

/-!
# The resource window of an installed driver (§3)

The observed horizontal coordinate determines the resource's reading time
exactly. A crossing in either direction therefore traverses the input slab.
The retained clients can depend on the point of the outer path.
-/

noncomputable section

open Set

namespace HirschJournal.Driver.Data

variable {allowance : ℕ}

open FixedPolygon

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client Jump : Type} [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable (driver : Data scheduler clock resource Color Client Jump)

/-- §3, resource passage. The scheduler supplies viable clients at each point.
The original physical resource supplies the lower bound on the cost. -/
theorem resource_crossing {n D : ℕ} {ep : Fin n → Episode} (hard : resource.Hard ep D allowance)
    (sep : Episode.Separated ep) (norm : ∀ r, (resource.rows r).totalWeight = 1)
    (color : Color) (t : Fin driver.q) {part : Passage} (path : driver.system.Path part allowance)
    (window : part.Crosses (fun z => ((driver.lists color).observed (path.point z)).horizontal)
      (windowPassage (ColorLists.resourceIndex t)))
    (clients : ∀ z ∈ part.interval, ∃ (U : Set Client) (_ : Fintype U),
      Viable resource.roots (driver.represented '' U) ∧
      Module.finrank ℝ (restrictedKernel driver.resRows U
        ((driver.lists color).resourcePacket.resourceReading driver.q (ColorLists.resourceIndex t)
          driver.ε (path.point z))) ≤ allowance) :
    n*D ≤ part.breakCount path.breaks := by
  let j := ColorLists.resourceIndex t
  let lists := driver.lists color
  let m z := lists.observed (path.point z)
  have time (z) : (lists.resourcePacket.resourceReading driver.q j driver.ε (path.point z)).1 =
      1/2 + 4*((m z).horizontal - (j:ℝ)) := by
    simp [Packet.resourceReading, Target.read_time, Target.sign, rawTime, m, ColorLists.observed]
  apply System.charge_represented_resource (outer := driver.system) (inner := resource)
    driver.represented lists.resourcePacket (ColorLists.resourceIndex_bounds t).1
    (ColorLists.resourceIndex_bounds t).2 driver.positive norm driver.resSmall hard sep path
    (fun r hr c => ⟨.inr (.inr ⟨color,t,.inr ⟨⟨r,hr⟩,c⟩⟩),rfl⟩) clients
  rw [time,time]
  have ends := window.2
  change ((m part.left).horizontal = (j:ℝ)-1/4 ∧ (m part.right).horizontal = (j:ℝ)+1/4) ∨
    ((m part.left).horizontal = (j:ℝ)+1/4 ∧ (m part.right).horizontal = (j:ℝ)-1/4) at ends
  rcases ends with ⟨left,right⟩ | ⟨right,left⟩
  · exact Or.inl ⟨by linarith,by linarith⟩
  · exact Or.inr ⟨by linarith,by linarith⟩

end HirschJournal.Driver.Data
