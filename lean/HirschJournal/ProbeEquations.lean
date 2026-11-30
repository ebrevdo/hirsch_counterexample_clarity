import HirschJournal.NormalSums

/-!
# The equations in the temporary resource slice (§3)

The restriction of every tight polygon row has one of two forms. At a
different color it is a sum of used, retained red normals of that color.
In the selected resource window it is the input normal, with one retained
representative for each client of positive weight and the factor ε⁻¹.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Driver.Data

open FixedPolygon FixedNormals

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client Jump : Type} [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable (driver : Data scheduler clock resource Color Client Jump)

abbrev keptCoords (U : Set (Coord scheduler clock Color)) := (schedIn scheduler clock Color) ⁻¹' U

abbrev keptLabels (U : Set (Coord scheduler clock Color)) := SupportedRows driver.probeRow (keptCoords U)

theorem foreign_equation (U : Set (Coord scheduler clock Color)) [Fintype U] [Fintype (keptCoords U)]
    [Fintype (driver.keptLabels U)]
    (p : Point (Coord scheduler clock Color)) {c target : Color} (other : c ≠ target)
    (w : driver.WindowLabel c) (supported : (driver.row (.inr (.inr ⟨c,w⟩))).SupportedOn U)
    (active : (driver.row (.inr (.inr ⟨c,w⟩))).slack p = 0) :
    ∃ weight : driver.keptLabels U → ℝ,
      ((driver.row (.inr (.inr ⟨c,w⟩))).normalOn U).comp (Coordinate.extend (Coordinate.retained (schedIn scheduler clock Color) U)) =
        ∑ r, weight r • restrictedNormal driver.probeRow (keptCoords U) r ∧
      ∀ r, weight r ≠ 0 → r.val ∈ driver.usedAt U p ∧ ∃ q, driver.group r.val = some q ∧ q.1 ≠ target := by
  classical
  obtain ⟨a,nonneg,occurs,coeff⟩ := driver.window_weights c w
  let live := {k : Σ i, driver.Class i // 0 < a k}
  let embed : live ↪ driver.keptLabels U :=
    ⟨fun k => ⟨.inr (c,k.val),driver.supported_red supported ((occurs _).1 k.property)⟩,
      fun _ _ eq => Subtype.ext (congrArg Prod.snd (Sum.inr_injective (congrArg Subtype.val eq)))⟩
  let source (k : live) := a k.val
  refine ⟨Coordinate.extend embed source,?_,?_⟩
  · rw [Coordinate.extended_smul_sum]
    have all := Coordinate.normal_combination (schedIn scheduler clock Color) U _ a
      (fun k => driver.red k.1 k.2 c) coeff
    refine all.trans ?_
    symm
    exact Coordinate.positive_smul_sum a nonneg (fun k => (driver.red k.1 k.2 c).normalOn (keptCoords U))
  · intro r hr
    by_cases found : ∃ k, embed k = r
    · obtain ⟨k,rfl⟩ := found
      exact ⟨⟨c,k.val,rfl,w,supported,active,(occurs _).1 k.property⟩,⟨(c,k.val.1),rfl,other⟩⟩
    · exact (hr (Coordinate.extend_outside embed source found)).elim

/-- §3. Every positive coefficient of the selected input row has a real
supported red representative. Zero coefficients may use any retained row. -/
theorem selected_equation (U : Set (Coord scheduler clock Color)) [Fintype U] [Fintype (keptCoords U)]
    (p : Point (Coord scheduler clock Color)) (c : Color) (t : Fin driver.q) (r : driver.ResLabel)
    (choice : ExpansionRows.Choices (Target.resource.packetWeights driver.q (ColorLists.resourceIndex t) driver.ε
      (driver.resRows r)) (driver.lists c).resourcePacket.Entry)
    (supported : (driver.row (.inr (.inr ⟨c,t,.inr ⟨r,choice⟩⟩))).SupportedOn U)
    (active : (driver.row (.inr (.inr ⟨c,t,.inr ⟨r,choice⟩⟩))).slack p = 0) :
    ∃ chosen : Client → driver.keptLabels U,
      ((driver.row (.inr (.inr ⟨c,t,.inr ⟨r,choice⟩⟩))).normalOn U).comp (Coordinate.extend (Coordinate.retained (schedIn scheduler clock Color) U)) =
        driver.ε⁻¹ • ∑ i, (driver.resRows r).coefficients i • restrictedNormal driver.probeRow (keptCoords U) (chosen i) ∧
      ∀ i, 0 < (driver.resRows r).coefficients i → (chosen i).val ∈ driver.usedAt U p ∧
        driver.group (chosen i).val = some (c,i) := by
  classical
  let row := driver.resRows r
  let key (i : Client) : Σ i, driver.Class i := ⟨i,ExpansionRows.fill choice (.inl i)⟩
  let w : driver.WindowLabel c := ⟨t,.inr ⟨r,choice⟩⟩
  have used (i) (hi : 0 < row.coefficients i) : driver.UsesRed c w (key i) := ⟨i,hi,rfl⟩
  let pick (i) (hi : 0 < row.coefficients i) : driver.keptLabels U :=
    ⟨.inr (c,key i),driver.supported_red supported (used i hi)⟩
  obtain ⟨fallback,ok⟩ := row.exists_pos_coefficient
  let chosen i := if hi : 0 < row.coefficients i then pick i hi else pick fallback ok
  refine ⟨chosen,?_,?_⟩
  · have coeff (j) : (driver.row (.inr (.inr ⟨c,w⟩))).coefficients (schedIn scheduler clock Color j) =
        ∑ i, (driver.ε⁻¹ * row.coefficients i) * (driver.red i (key i).2 c).coefficients j := by
      refine (driver.resource_sched c (ColorLists.resourceIndex_bounds t).1 (ColorLists.resourceIndex_bounds t).2 row
        (driver.resSmall r.val) choice j).trans ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => (mul_assoc ..).symm)
    refine (Coordinate.normal_combination (schedIn scheduler clock Color) U _ _ _ coeff).trans ?_
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < row.coefficients i
    · simp only [chosen,dite_eq_left hi,mul_smul]
      rfl
    · have zero := le_antisymm (le_of_not_gt hi) (row.nonneg_coefficients i)
      change (driver.ε⁻¹*row.coefficients i) • _ = driver.ε⁻¹ • row.coefficients i • _
      simp [zero]
  · intro i hi
    change 0 < row.coefficients i at hi
    have same : chosen i = pick i hi := by simp only [chosen,dite_eq_left hi]
    rw [same]
    exact ⟨⟨c,key i,rfl,w,supported,active,used i hi⟩,rfl⟩

end HirschJournal.Driver.Data
