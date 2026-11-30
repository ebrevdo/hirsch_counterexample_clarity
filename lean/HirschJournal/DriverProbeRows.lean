import HirschJournal.ProbeEquations
import HirschJournal.RedBounds
import HirschJournal.ProjectedCost

/-!
# All tight outer equations in a selected resource window (§3)

Ordinary scheduler equations keep their original right-hand sides. Clock
floors vanish on a scheduler motion. Rows of foreign colors use only their
own red representatives. Tangent separation leaves just the chosen resource
tangent in the remaining color.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Driver.Data

open FixedPolygon FixedNormals

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client Jump : Type} [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable (driver : Data scheduler clock resource Color Client Jump)

def probePoint (U : Set (Coord scheduler clock Color)) (p : Point (Coord scheduler clock Color)) (x : keptCoords U) : ℝ :=
  p.2 (schedIn scheduler clock Color x.val)

/-- §3. The normal alternatives in the resource transfer lemma hold for
every tight supported row of the installed driver. -/
theorem all_probe_rows (U : Set (Coord scheduler clock Color)) [Fintype U] [Fintype (keptCoords U)]
    [Fintype (driver.keptLabels U)] (p : Point (Coord scheduler clock Color)) (feasible : Feasible driver.system.rows p)
    (color : Color) (t : Fin driver.q) (resNorm : ∀ r, (driver.resRows r).totalWeight = 1)
    (eligible : ∀ w : driver.WindowLabel color, (driver.row (.inr (.inr ⟨color,w⟩))).slack p = 0 →
      driver.tangentNumber w = ColorLists.resourceIndex t)
    (a : tightSupported driver.row U p) :
    let N := restrictedNormal driver.probeRow (keptCoords U)
    let out := ((driver.row a.val).normalOn U).comp (Coordinate.extend (Coordinate.retained (schedIn scheduler clock Color) U))
    let read := (driver.lists color).resourcePacket.resourceReading driver.q (ColorLists.resourceIndex t) driver.ε p
    (∃ weight : driver.keptLabels U → ℝ, out = ∑ r, weight r • N r ∧
      ∀ r, weight r ≠ 0 → (driver.group r.val = none ∧ N r (probePoint U p) = (driver.probeRow r.val).bound p.1) ∨
        (r.val ∈ driver.usedAt U p ∧ ∃ q, driver.group r.val = some q ∧ q.1 ≠ color)) ∨
    (∃ r : driver.ResLabel, (driver.resRows r).slack read = 0 ∧ ∃ chosen : Client → driver.keptLabels U,
      out = driver.ε⁻¹ • ∑ i, (driver.resRows r).coefficients i • N (chosen i) ∧
      ∀ i, 0 < (driver.resRows r).coefficients i → (chosen i).val ∈ driver.usedAt U p ∧
        driver.group (chosen i).val = some (color,i)) := by
  classical
  obtain ⟨a,supported,tight⟩ := a
  dsimp only
  let e := schedIn scheduler clock Color
  rcases a with r | ⟨c,b,i,arm⟩ | ⟨c,w⟩
  · have coeff (i) : (driver.row (.inl r)).coefficients (e i) = (scheduler.rows r).coefficients i := Coordinate.extend_at .. 
    have survives : (scheduler.rows r).SupportedOn (keptCoords U) :=
      fun i hi => supported (e i) ((coeff i).symm ▸ hi)
    let idx : driver.keptLabels U := ⟨.inl r,survives⟩
    refine Or.inl ⟨(fun v => if v = idx then 1 else 0),?_,?_⟩
    · have eq := Coordinate.normal_single e U (driver.row (.inl r)) (scheduler.rows r) coeff
      simp only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      exact eq
    · intro v nonzero
      have same : v = idx := by by_contra ne; simp [ne] at nonzero
      subst v
      left
      refine ⟨rfl,?_⟩
      have slope := restrictedNormal_apply driver.probeRow (keptCoords U) idx (p.2 ∘ e)
      have orig := (scheduler.rows r).slack_embed e p
      change ((scheduler.rows r).embed e).slack p = 0 at tight
      rw [orig] at tight
      exact slope.trans (sub_eq_zero.mp tight)
  · refine Or.inl ⟨0,?_,by simp⟩
    rw [Coordinate.retained_normal]
    have zero (x : keptCoords U) : (driver.row (.inr (.inl (c,b,i,arm)))).coefficients (e x.val) = 0 := by
      change (BlockingRow.zeroFloor (clockIn scheduler clock c b i)).coefficients (e x.val) = 0
      simp [BlockingRow.zeroFloor,clockIn,e,schedIn]
    simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero]
    exact Finset.sum_eq_zero (fun x _ => by rw [zero x,zero_smul])
  · by_cases same : c = color
    · subst c
      have number := eligible w tight
      obtain ⟨j,⟨b,k⟩|⟨r,choice⟩⟩ := w
      · change ColorLists.clockIndex j b = ColorLists.resourceIndex t at number
        cases b <;> simp [ColorLists.clockIndex,ColorLists.resourceIndex] at number <;> omega
      · change ColorLists.resourceIndex j = ColorLists.resourceIndex t at number
        have same : j = t := Fin.ext (by dsimp [ColorLists.resourceIndex] at number; omega)
        subst j
        right
        have feas := (driver.feasible_components feasible).2.2 color
        obtain ⟨start,stop⟩ := ColorLists.resourceIndex_bounds t
        have rowTight := (driver.lists color).resourcePacket.tight_reading .resource start stop driver.positive
          (driver.resRows r) (resNorm r) (driver.resSmall r.val) p (fun c => feas ⟨t,.inr ⟨r,c⟩⟩) tight
        exact ⟨r,rowTight,driver.selected_equation U p color t r choice supported tight⟩
    · obtain ⟨weight,eq,terms⟩ := driver.foreign_equation U p same w supported tight
      exact Or.inl ⟨weight,eq,fun r h => Or.inr (terms r h)⟩

end HirschJournal.Driver.Data
