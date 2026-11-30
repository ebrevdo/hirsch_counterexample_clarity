import HirschJournal.TermWitnesses

/-!
# Descendant-first compilation of witnesses (Appendix A.5)

The structural survival rule at a term can consult the already installed
directional slots of its strict descendants. We first compute its survival
event from those slots, then decide whether to retain the term on either
leg. This order defines one rule on all finite terms.
-/

noncomputable section
open Classical

namespace HirschJournal.NativeStates.TermLegs

open HirschJournal.AppendixA2
open HirschJournal.AppendixA5.WitnessLists

variable {n : ℕ} (micro : ℕ → Prop) [DecidablePred micro]
  {ι : Type} [Fintype ι] {State : ι → Type} [∀ i, Fintype (State i)]
  (law : Pins ι State) (ε : ℝ)

/-- Survival over the shared sample space and the two deterministic
decisions about adding this term to its witness lists. -/
structure WitnessData (Ω : Type) where
  survives : Ω → Prop
  keep : Bool → Bool

/-- Calculate the structural event before making either of the two new
retention decisions. Only strict descendants are visible to its rule. -/
def compileWitnesses
    (predict : Node n → (Bool → Node n → Bool) → Pins.Draw State → Prop)
    (a : Node n) : WitnessData (Pins.Draw State) :=
  let earlier (b : Node n) : WitnessData (Pins.Draw State) :=
    if _h : mass b.term < mass a.term then compileWitnesses predict b else ⟨fun _ => False,fun _ => false⟩
  let event := predict a (fun d b => (earlier b).keep d)
  let seen := fun b => if b = a then event else (earlier b).survives
  ⟨event, fun d => retained micro law seen ε d a⟩
termination_by mass a.term

private theorem greedy_subset (live : Node n → Pins.Draw State → Prop)
    (leg : List (Node n)) : greedy law live ε leg ⊆ leg := by
  induction leg with
  | nil => exact fun _ h => h
  | cons v leg ih =>
    rw [greedy_cons]
    unfold add
    split
    · exact List.cons_subset_cons _ ih
    · exact fun _ h => List.mem_cons_of_mem _ (ih h)

omit [Fintype ι] [∀ i, Fintype (State i)] in
private theorem gain_ext (live other : Node n → Pins.Draw State → Prop) (v : Node n)
    (kept : List (Node n)) (root : live v = other v) (eq : ∀ b ∈ kept, live b = other b) :
    gain live kept v = gain other kept v := by
  funext x; apply propext
  have keys : supplies live kept x ↔ supplies other kept x := by
    constructor
    · rintro ⟨b,hb,h⟩; exact ⟨b,hb,eq b hb ▸ h⟩
    · rintro ⟨b,hb,h⟩; exact ⟨b,hb,(eq b hb).symm ▸ h⟩
  simp only [gain,root,keys]

private theorem greedy_ext (live other : Node n → Pins.Draw State → Prop) (leg : List (Node n))
    (eq : ∀ b ∈ leg, live b = other b) : greedy law live ε leg = greedy law other ε leg := by
  induction leg with
  | nil => rfl
  | cons a leg ih =>
    have prior := ih (fun b hb => eq b (List.mem_cons_of_mem _ hb))
    have same := gain_ext live other a (greedy law other ε leg) (eq a List.mem_cons_self)
      (fun b hb => eq b (List.mem_cons_of_mem _ (greedy_subset law ε other leg hb)))
    simp only [greedy_cons,add,prior,same]

private theorem tail_strict (a : Node n) (d : Bool) {b : Node n}
    (member : b ∈ (straight micro d a.term).visited.tail) : mass b.term < mass a.term := by
  obtain ⟨i,t⟩ := a
  cases t with
  | leaf _ => by_cases hm : micro i <;> simp [straight,hm] at member
  | @fork j h l r =>
    by_cases hm : micro (j+1)
    · cases d
      · simp [straight,hm] at member
        have small := pool_below l (visited_mem_pool micro false l member)
        change mass b.term ≤ mass l at small
        simp [mass]; omega
      · simp [straight,hm] at member
        have small := pool_below r (visited_mem_pool micro true r member)
        change mass b.term ≤ mass r at small
        simp [mass]; omega
    · simp [straight,hm] at member

/-- The decisions produced by well-founded recursion are exactly the
greedy decisions for the single resulting family of survival events. -/
theorem compiled_keep
    (predict : Node n → (Bool → Node n → Bool) → Pins.Draw State → Prop)
    (a : Node n) (d : Bool) :
    (compileWitnesses micro law ε predict a).keep d =
      retained micro law (fun b => (compileWitnesses micro law ε predict b).survives) ε d a := by
  let data := compileWitnesses micro law ε predict
  let earlier := fun b : Node n => if mass b.term < mass a.term then data b
    else (⟨fun _ => False,fun _ => false⟩ : WitnessData (Pins.Draw State))
  let ev := predict a (fun d b => (earlier b).keep d)
  let seen := fun b => if b = a then ev else (earlier b).survives
  have root : seen a = (data a).survives := by
    conv_rhs => unfold data; rw [compileWitnesses]
    simp [seen,earlier,data,ev]
  have tail (b) (hb : b ∈ (straight micro d a.term).visited.tail) : seen b = (data b).survives := by
    have less := tail_strict micro a d hb
    have ne : b ≠ a := fun e => (e ▸ less).false
    simp [seen,ne,earlier,less]
  have head : (data a).keep d = retained micro law seen ε d a := by
    conv_lhs => unfold data; rw [compileWitnesses]
    rfl
  rw [head]
  unfold retained
  rw [greedy_ext law ε seen (fun b => (data b).survives) _ tail]
  rw [gain_ext seen (fun b => (data b).survives) a _ root (fun b hb => tail b (greedy_subset law ε _ _ hb))]

end HirschJournal.NativeStates.TermLegs
