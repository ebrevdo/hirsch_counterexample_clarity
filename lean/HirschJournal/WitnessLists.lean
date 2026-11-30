import HirschJournal.Pins

/-!
# Appendix A.5. Bounded lists of live witnesses

The decisions are made from the law before the draws. Each retained
entry increases the covered event by more than the prescribed threshold.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.AppendixA5.WitnessLists

open HirschJournal.AppendixA2

variable {ι : Type} [Fintype ι] {State : ι → Type} [∀ i, Fintype (State i)]
  {V : Type} (law : Pins ι State) (live : V → Pins.Draw State → Prop)

/-- The event that the list contains a live witness. -/
def supplies (kept : List V) (x : Pins.Draw State) : Prop := ∃ v ∈ kept, live v x

/-- The event that the new term supplies a witness missed so far. -/
def gain (kept : List V) (v : V) (x : Pins.Draw State) : Prop := live v x ∧ ¬supplies live kept x

/-- Retain an entry precisely when its uncovered probability exceeds `ε`. -/
def add (ε : ℝ) (kept : List V) (v : V) : List V :=
  if ε < law.prob (gain live kept v) then v :: kept else kept

/-- Scan the successive terms of a leg using the witness list already built. -/
def scan (ε : ℝ) : List V → List V → List V
  | [], kept => kept
  | v :: tail, kept => scan ε tail (add law live ε kept v)

private theorem supplies_cons (kept : List V) (v : V) :
    law.prob (supplies live (v :: kept)) = law.prob (supplies live kept) + law.prob (gain live kept v) := by
  simp only [Pins.prob, Pins.mean, ← Finset.sum_add_distrib, ← mul_add]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hv : live v x <;> by_cases hs : supplies live kept x
  · have yes : ∃ w ∈ kept, live w x := hs
    simp [Pins.ind, supplies, gain, hv, yes]
  · have no : ¬∃ w ∈ kept, live w x := hs
    simp [Pins.ind, supplies, gain, hv, no]
  · have yes : ∃ w ∈ kept, live w x := hs
    simp [Pins.ind, supplies, gain, hv, yes]
  · have no : ¬∃ w ∈ kept, live w x := hs
    simp [Pins.ind, supplies, gain, hv, no]

private theorem kept_add {ε : ℝ} (kept : List V) (v : V) : kept ⊆ add law live ε kept v := by
  unfold add
  split
  · exact fun w hw => List.mem_cons_of_mem _ hw
  · exact fun _ h => h

private theorem kept_scan (ε : ℝ) (todo kept : List V) : kept ⊆ scan law live ε todo kept := by
  induction todo generalizing kept with
  | nil => exact fun _ h => h
  | cons v todo ih => exact fun u hu => ih _ (kept_add law live kept v hu)

private theorem add_weight (ε : ℝ) (kept : List V) (v : V)
    (prior : ε * kept.length ≤ law.prob (supplies live kept)) :
    ε * (add law live ε kept v).length ≤ law.prob (supplies live (add law live ε kept v)) := by
  unfold add
  split
  · rename_i hv
    rw [supplies_cons, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact add_le_add prior hv.le
  · exact prior

private theorem scan_weight (ε : ℝ) (todo kept : List V)
    (prior : ε * kept.length ≤ law.prob (supplies live kept)) :
    ε * (scan law live ε todo kept).length ≤ law.prob (supplies live (scan law live ε todo kept)) := by
  induction todo generalizing kept with
  | nil => exact prior
  | cons v todo ih => exact ih _ (add_weight law live ε kept v prior)

/-- The witness list formed from the empty list has size at most `1/ε`, in
multiplicative form. This bound is uniform in the number of terms scanned. -/
theorem scan_bound (ε : ℝ) (todo : List V) : ε * (scan law live ε todo []).length ≤ 1 := by
  have initial : ε * (([] : List V).length : ℝ) ≤ law.prob (supplies live []) := by
    simp only [List.length_nil, Nat.cast_zero, mul_zero]
    exact law.prob_nonnegative _
  apply (scan_weight law live ε todo [] initial).trans
  unfold Pins.prob
  rw [← law.mean_const 1]
  apply law.mean_mono
  intro x
  by_cases h : supplies live (scan law live ε todo []) x <;> simp [Pins.ind,h]

private theorem omitted_add {ε : ℝ} (en : 0 ≤ ε) (kept : List V) (v : V) :
    law.prob (gain live (add law live ε kept v) v) ≤ ε := by
  unfold add
  split
  · have impossible (x : Pins.Draw State) : ¬gain live (v :: kept) v x :=
      fun h => h.2 ⟨v,List.mem_cons_self ..,h.1⟩
    simp [Pins.prob,Pins.mean,Pins.ind,impossible,en]
  · exact le_of_not_gt ‹¬ε < law.prob (gain live kept v)›

private theorem gain_decreases {a b : List V} (h : a ⊆ b) (v : V) : law.prob (gain live b v) ≤ law.prob (gain live a v) :=
  law.prob_mono fun _ hx => ⟨hx.1,fun ⟨k,hk,hl⟩ => hx.2 ⟨k,h hk,hl⟩⟩

/-- Appendix A.5. Any term inspected on the leg has chance at most `ε`
to survive while the final witness list has no survivor. -/
theorem scan_omission {ε : ℝ} (en : 0 ≤ ε) (todo kept : List V) (v : V) (hv : v ∈ todo) :
    law.prob (gain live (scan law live ε todo kept) v) ≤ ε := by
  induction todo generalizing kept with
  | nil => simp at hv
  | cons w tail ih =>
    rcases List.mem_cons.mp hv with eq | htail
    · subst w
      exact (gain_decreases law live (kept_scan law live ε tail (add law live ε kept v)) v).trans
        (omitted_add law live en kept v)
    · exact ih _ htail

end HirschJournal.AppendixA5.WitnessLists
