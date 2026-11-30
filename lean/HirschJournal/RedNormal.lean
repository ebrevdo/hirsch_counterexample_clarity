import HirschJournal.SchedulerCoefficients
import HirschJournal.ProbeRestriction

/-!
# Red normals of a tight supported polygon row (§3)

On the scheduler coordinates each row is a nonnegative combination of its
actual red representatives. A representative with positive weight is
therefore supported on the retained scheduler coordinates whenever the
polygon row is supported on the retained outer coordinates.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Driver.Data

open FixedPolygon

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client Jump : Type} [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable (driver : Data scheduler clock resource Color Client Jump)

/-- §3. Collect repeated occurrences of one representative into its coefficient.
Only the actual client and class of a positively weighted occurrence is used. -/
theorem window_weights (color : Color) (w : driver.WindowLabel color) :
    ∃ a : (Σ i, driver.Class i) → ℝ, (∀ k, 0 ≤ a k) ∧
      (∀ k, 0 < a k ↔ driver.UsesRed color w k) ∧
      ∀ i, (driver.row (.inr (.inr ⟨color,w⟩))).coefficients (schedIn scheduler clock Color i) =
        ∑ k, a k * (driver.red k.1 k.2 color).coefficients i := by
  classical
  let singleton (k : Σ i, driver.Class i) (a : ℝ) : (Σ i, driver.Class i) → ℝ := Pi.single k a
  have one (k : Σ i, driver.Class i) (a : ℝ) (positive : 0 < a) :
      (∀ l, 0 ≤ singleton k a l) ∧ (∀ l, 0 < singleton k a l ↔ k = l) ∧
      ∀ i, (∑ l, singleton k a l * (driver.red l.1 l.2 color).coefficients i) =
        a * (driver.red k.1 k.2 color).coefficients i := by
    refine ⟨fun l => ?_,fun l => ?_,fun i => ?_⟩
    · by_cases eq : l = k <;> simp [singleton,eq,positive.le]
    · by_cases eq : l = k
      · simp [singleton,eq,positive]
      · simp [singleton,eq,Ne.symm eq]
    · simp [singleton,Pi.single_apply,ite_mul]
  rcases w with ⟨t,⟨b,⟨r,choice⟩|cap⟩ | ⟨r,choice⟩⟩
  · let j := ColorLists.clockIndex t b
    obtain ⟨start,stop⟩ := ColorLists.clockIndex_bounds t b
    let k : Σ i, driver.Class i := ExpansionRows.fill choice (.inr 2)
    let v := (clockTarget b).packetWeights driver.q j driver.ε (clock.rows r) (.inr 2) * driver.ε⁻¹
    have pos : 0 < (clockTarget b).packetWeights driver.q j driver.ε (clock.rows r) (.inr 2) := by
      cases b
      · exact (Target.clockA.idleWeights_pos start stop (driver.clockSmall r)).2
      · exact (Target.clockC.idleWeights_pos start stop (driver.clockSmall r)).2
    obtain ⟨nonneg,used,eval⟩ := one k v (mul_pos pos (inv_pos.mpr driver.positive))
    exact ⟨singleton k v,nonneg,used,fun i => (driver.clock_sched color b start stop _ (driver.clockSmall r) choice i).trans (eval i).symm⟩
  · let j := ColorLists.clockIndex t b
    obtain ⟨start,stop⟩ := ColorLists.clockIndex_bounds t b
    have dp : 0 < capDenominator b driver.q j := by
      have slope := slope_bounds start stop
      cases b <;> simp [capDenominator] <;> linarith [slope.1,slope.2]
    let v := (capDenominator b driver.q j)⁻¹ * driver.ε⁻¹
    obtain ⟨nonneg,used,eval⟩ := one cap.2 v (mul_pos (inv_pos.mpr dp) (inv_pos.mpr driver.positive))
    exact ⟨singleton cap.2 v,nonneg,used,fun i => (driver.cap_sched color b start stop cap i).trans (eval i).symm⟩
  · let row := driver.resRows r
    let key (x : Client) : Σ i, driver.Class i := ⟨x,ExpansionRows.fill choice (.inl x)⟩
    let a (k : Σ i, driver.Class i) := ∑ x, if key x = k then driver.ε⁻¹ * row.coefficients x else 0
    have ge (x) : 0 ≤ driver.ε⁻¹ * row.coefficients x := mul_nonneg (inv_pos.mpr driver.positive).le (row.nonneg_coefficients x)
    have nonneg (x k) : 0 ≤ (if key x = k then driver.ε⁻¹ * row.coefficients x else 0) := by
      split <;> simp [ge]
    refine ⟨a,fun k => Finset.sum_nonneg (fun x _ => nonneg x k),fun k => ?_,fun i => ?_⟩
    · change 0 < ∑ x, _ ↔ ∃ i, 0 < row.coefficients i ∧ key i = k
      rw [Finset.sum_pos_iff_of_nonneg (fun x _ => nonneg x k)]
      simp only [Finset.mem_univ,true_and]
      apply exists_congr
      intro x
      by_cases eq : key x = k <;> simp [eq,inv_pos.mpr driver.positive]
    · refine (driver.resource_sched color (ColorLists.resourceIndex_bounds t).1 (ColorLists.resourceIndex_bounds t).2
        _ (driver.resSmall r.val) choice i).trans ?_
      rw [Finset.mul_sum]
      simp only [a,Finset.sum_mul,ite_mul,zero_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp [key,row,mul_assoc]
      exact Or.inl (Or.inl rfl)

/-- §3. Every used red row survives erasing coordinates outside the
transverse certifying set. This also applies to rows of the other colors. -/
theorem supported_red {U : Set (Coord scheduler clock Color)} {c : Color} {w : driver.WindowLabel c}
    {k : Σ i, driver.Class i} (supported : (driver.row (.inr (.inr ⟨c,w⟩))).SupportedOn U)
    (used : driver.UsesRed c w k) :
    (driver.red k.1 k.2 c).SupportedOn ((schedIn scheduler clock Color) ⁻¹' U) := by
  obtain ⟨a,nonneg,occurs,coeff⟩ := driver.window_weights c w
  intro i hi
  have lb := Finset.single_le_sum (f := fun l : Σ i, driver.Class i => a l * (driver.red l.1 l.2 c).coefficients i)
    (fun l _ => mul_nonneg (nonneg l) ((driver.red l.1 l.2 c).nonneg_coefficients i)) (Finset.mem_univ k)
  apply supported
  rw [coeff]
  exact (mul_pos ((occurs k).2 used) hi).trans_le lb

end HirschJournal.Driver.Data
