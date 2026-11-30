import HirschJournal.Pins

/-!
# Appendix A.1–A.4. Arbitrarily fixed and ignored site coordinates

Fix a permission and all ranks belonging to a site without changing the
law of any other draw. Probabilities of events concern their actual
original screen rules, evaluated at the fixed outcomes. Pin events used
in cut weights or in thinning concern only the coordinates still drawn.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.AppendixA2.Pins

variable {ι : Type} [Fintype ι] {State : ι → Type} [∀ i, Fintype (State i)] (pin : Pins ι State)

/-- Replace the ignored coordinates by predetermined values. -/
def replace (coords : Finset ι) (fixed : Draw State) (x : Draw State) (i : ι) : State i :=
  if i ∈ coords then fixed i else x i

/-- The finite product for the fixed-values experiment. Its pin predicates
at ignored coordinates are vacuous; outside those coordinates the pin
predicates and their odds are identical to the original experiment. -/
def fixedLaw (coords : Finset ι) (fixed : Draw State) : Pins ι State where
  atom i x := if i ∈ coords then if x = fixed i then 1 else 0 else pin.atom i x
  nonnegative i x := by
    by_cases hi : i ∈ coords
    · by_cases hx : x = fixed i <;> simp [hi,hx]
    · simpa [hi] using pin.nonnegative i x
  unit i := by
    by_cases hi : i ∈ coords
    · simp [hi]
    · simpa [hi] using pin.unit i
  succeeds i x := i ∈ coords ∨ pin.succeeds i x
  positive i := by
    by_cases hi : i ∈ coords
    · simp [hi]
    · simpa [hi] using pin.positive i

omit [Fintype ι] in
@[simp] theorem fixedLaw_odds_outside {coords : Finset ι} (fixed : Draw State) {i : ι}
    (outside : i ∉ coords) : (pin.fixedLaw coords fixed).odds i = pin.odds i := by
  simp [odds,fixedLaw,outside]

omit [Fintype ι] in
@[simp] theorem fixedLaw_weight_outside {coords S : Finset ι} (fixed : Draw State) (outside : Disjoint S coords) :
    (pin.fixedLaw coords fixed).weight S = pin.weight S := by
  unfold weight
  exact Finset.prod_congr rfl (fun i hi => pin.fixedLaw_odds_outside fixed (Finset.disjoint_left.mp outside hi))

/-- The law of the actually observed draw with deterministic ignored
coordinates is exactly the original independent product after replacing
those coordinates. No positivity assumption on the fixed atom is needed. -/
theorem fixedLaw_prob (coords : Finset ι) (fixed : Draw State) (E : Draw State → Prop) :
    (pin.fixedLaw coords fixed).prob E = pin.prob (fun x => E (replace coords fixed x)) := by
  let observe : (i : ι) → State i → State i := fun i x => if i ∈ coords then fixed i else x
  rw [show (fun x => E (replace coords fixed x)) = (fun x => E (fun i => observe i (x i))) from rfl]
  have left := (pin.fixedLaw coords fixed).prob_observed (fun i => (id : State i → State i)) E
  change (pin.fixedLaw coords fixed).prob E = _ at left
  rw [left,pin.prob_observed observe E]
  apply Finset.sum_congr rfl
  intro y _
  by_cases yes : E y
  · rw [ite_eq_left yes,ite_eq_left yes,
      (pin.fixedLaw coords fixed).prob_cylinder (fun i b => id b = y i),
      pin.prob_cylinder (fun i b => observe i b = y i)]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ coords
    · by_cases he : fixed i = y i
      · simp [observe,fixedLaw,hi,he,pin.unit]
      · simp [observe,fixedLaw,hi,he,show y i ≠ fixed i from Ne.symm he]
    · simp [observe,fixedLaw,hi]
  · simp [yes]

/-- An event ignoring the fixed coordinates keeps exactly the original
probability under the fixed-values law, uniformly in the fixed values. -/
theorem fixedLaw_prob_away (coords : Finset ι) (fixed : Draw State) (E : Draw State → Prop)
    (away : ∀ x y : Draw State, (∀ i ∉ coords, x i = y i) → (E x ↔ E y)) :
    (pin.fixedLaw coords fixed).prob E = pin.prob E := by
  rw [pin.fixedLaw_prob]
  have same : (fun x => E (replace coords fixed x)) = E := by
    funext x
    exact propext (away _ _ fun i hi => by simp [replace,hi])
  rw [same]

@[simp] theorem fixedLaw_empty_prob (fixed : Draw State) (E : Draw State → Prop) :
    (pin.fixedLaw ∅ fixed).prob E = pin.prob E := by
  apply pin.fixedLaw_prob_away
  intro x y agree
  rw [show x = y from funext (fun i => agree i (Finset.notMem_empty i))]

private theorem averaged_mass (coords : Finset ι) (y : Draw State) :
    pin.mean (fun fixed => (pin.fixedLaw coords fixed).mass y) = pin.mass y := by
  let factor : (i : ι) → State i → ℝ := fun i b =>
    pin.atom i b * (if i ∈ coords then (if y i = b then 1 else 0) else pin.atom i (y i))
  calc
    _ = ∑ fixed : Draw State, ∏ i, factor i (fixed i) := by
      unfold mean mass
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.prod_mul_distrib]
      rfl
    _ = ∏ i, ∑ b, factor i b := (Fintype.prod_sum factor).symm
    _ = _ := by
      unfold mass
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ coords
      · simp [factor,hi,mul_ite]
      · simp [factor,hi,← Finset.sum_mul,pin.unit]

/-- Averaging over fixed values recovers the original probability, even
when the event reads the fixed coordinates through its screens. -/
theorem averaged_fixed_prob (coords : Finset ι) (E : Draw State → Prop) :
    pin.mean (fun fixed => (pin.fixedLaw coords fixed).prob E) = pin.prob E := by
  simp only [prob,mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [← mul_assoc,← Finset.sum_mul]
  change pin.mean (fun fixed => (pin.fixedLaw coords fixed).mass y) * ind E y = _
  rw [pin.averaged_mass]

/-- Appendix A.4. A uniform bound after fixing one site's whole draw
also bounds conditioning on any subset of the pins at that site. -/
theorem given_le_of_fixed {coords P : Finset ι} (inside : P ⊆ coords)
    (E : Draw State → Prop) (bound : ℝ)
    (uniform : ∀ fixed, (pin.fixedLaw coords fixed).prob E ≤ bound) : pin.given E P ≤ bound := by
  let cond := pin.conditioned P
  have same (fixed : Draw State) : (cond.fixedLaw coords fixed).prob E = (pin.fixedLaw coords fixed).prob E := by
    have atoms (i : ι) (x : State i) : (cond.fixedLaw coords fixed).atom i x = (pin.fixedLaw coords fixed).atom i x := by
      by_cases hi : i ∈ coords
      · simp [fixedLaw,hi]
      · have hP : i ∉ P := fun h => hi (inside h)
        simp [fixedLaw,hi,cond,conditioned,hP]
    simp only [prob,mean,mass,atoms]
  rw [← pin.conditioned_prob]
  change cond.prob E ≤ bound
  rw [← cond.averaged_fixed_prob coords E,← cond.mean_const bound]
  exact cond.mean_mono (fun fixed => (same fixed).trans_le (uniform fixed))

end HirschJournal.AppendixA2.Pins
