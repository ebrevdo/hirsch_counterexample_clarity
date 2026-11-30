import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Appendix A.5. Residues and stable finite-depth names

A residue counts iterations of a periodic slot word on the acyclic
input. The modular recurrence rules out short cycles after quotienting.
At most one name-depth step per extra image class can be unstable.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace HirschJournal.FiniteNames

variable {V Slot : Type}

/-- Follow a periodic word until an entry is absent or is a self entry. -/
def periodicLength (rank : V → ℕ) (step : V → Slot → Option V)
    (down : ∀ x a y, step x a = some y → y ≠ x → rank y < rank x)
    (word : List Slot) (x : V) : ℕ :=
  match word with
  | [] => 0
  | a :: tail =>
    match hs : step x a with
    | none => 0
    | some y => if hy : y = x then 0 else 1 + periodicLength rank step down (tail ++ [a]) y
termination_by rank x
decreasing_by exact down x a y hs hy

/-- Appendix A.5. Taking residues of the periodic lengths gives the stated
one-step recurrence across a strict slot move. -/
theorem residue_step (n : ℕ) (rank : V → ℕ) (step : V → Slot → Option V)
    (down : ∀ x a y, step x a = some y → y ≠ x → rank y < rank x)
    (a : Slot) (tail : List Slot) (x y : V) (he : step x a = some y) (ne : y ≠ x) :
    (periodicLength rank step down (a :: tail) x : ZMod (n+1)) =
      1 + (periodicLength rank step down (tail ++ [a]) y : ZMod (n+1)) := by
  rw [periodicLength]
  split
  · rename_i none
    rw [he] at none
    contradiction
  · rename_i v hv
    have ev : v = y := Option.some.inj (hv.symm.trans he)
    subst v
    simp [ne]

/-- Appendix A.5. A cycle of positive length at most `n` is impossible
when every edge satisfies the rotated one-step residue recurrence. -/
theorem no_short_residue_cycle {n k : ℕ} [NeZero k] (length : k ≤ n)
    (ρ : Fin k → ZMod (n+1)) (cycle : ∀ i, ρ i = 1 + ρ (i+1)) : False := by
  have hrotate : (∑ i : Fin k, ρ (i+1)) = ∑ i : Fin k, ρ i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin k)) ρ
  have sum : (∑ i : Fin k, ρ i) = ∑ i : Fin k, (1 + ρ (i+1)) := by
    exact Finset.sum_congr rfl (fun i _ => cycle i)
  rw [Finset.sum_add_distrib,hrotate,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at sum
  have zero : (k : ZMod (n+1)) = 0 := by
    have e : (k : ZMod (n+1)) + (∑ i : Fin k, ρ i) = 0 + (∑ i : Fin k, ρ i) := by simpa using sum.symm
    exact add_right_cancel e
  have divides := (ZMod.natCast_eq_zero_iff k (n+1)).mp zero
  exact (Nat.not_succ_le_self n) ((Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne k)) divides).trans length)

section Classes

variable {X A B : Type} [Fintype X]

private def quotientMap (old : X → A) (next : X → B) :
    ↥(Finset.univ.image next) → ↥(Finset.univ.image old) := fun c => by
  have hx : ∃ x, next x = c.val := by
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp c.prop
    exact ⟨x,he⟩
  exact ⟨old hx.choose,Finset.mem_image.mpr ⟨hx.choose,Finset.mem_univ _,rfl⟩⟩

private theorem quotient_fibre (old : X → A) (next : X → B)
    (refines : ∀ x y, next x = next y → old x = old y) (x : X) :
    (quotientMap old next ⟨next x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩).val = old x := by
  unfold quotientMap
  apply refines
  exact (show ∃ y, next y = next x from ⟨x,rfl⟩).choose_spec

private theorem quotient_surjective (old : X → A) (next : X → B)
    (refines : ∀ x y, next x = next y → old x = old y) : Function.Surjective (quotientMap old next) := by
  intro c
  obtain ⟨x,_,eq⟩ := Finset.mem_image.mp c.prop
  exact ⟨⟨next x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩,
    Subtype.ext ((quotient_fibre old next refines x).trans eq)⟩

theorem classes_monotone (old : X → A) (next : X → B)
    (refines : ∀ x y, next x = next y → old x = old y) :
    (Finset.univ.image old).card ≤ (Finset.univ.image next).card := by
  simpa only [Fintype.card_coe] using Fintype.card_le_of_surjective _ (quotient_surjective old next refines)

/-- A collision resolved at the next depth strictly increases the number of
classes on the fixed finite set of inspected occurrences. -/
theorem classes_strict (old : X → A) (next : X → B)
    (refines : ∀ x y, next x = next y → old x = old y) {x y : X}
    (same : old x = old y) (different : next x ≠ next y) :
    (Finset.univ.image old).card < (Finset.univ.image next).card := by
  let f := quotientMap old next
  have onto := quotient_surjective old next refines
  have sec : Function.RightInverse (fun c => (onto c).choose) f := fun c => (onto c).choose_spec
  have misses : ¬ Function.Surjective (fun c => (onto c).choose) := by
    intro hsurj
    let gx : ↥(Finset.univ.image next) := ⟨next x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
    let gy : ↥(Finset.univ.image next) := ⟨next y,Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩⟩
    obtain ⟨rx,hx⟩ := hsurj gx
    obtain ⟨ry,hy⟩ := hsurj gy
    have equality : f gx = f gy := Subtype.ext ((quotient_fibre old next refines x).trans
      (same.trans (quotient_fibre old next refines y).symm))
    rw [← hx,← hy,sec rx,sec ry] at equality
    have equal : gx = gy := hx.symm.trans (equality ▸ hy)
    exact different (congrArg Subtype.val equal)
  simpa only [Fintype.card_coe] using Fintype.card_lt_of_injective_not_surjective _ sec.injective misses

end Classes

private theorem count_increases (counts : ℕ → ℕ) (mono : Monotone counts) (first length : ℕ) :
    ((Finset.range length).filter (fun i => counts (first+i) < counts (first+i+1))).card ≤
      counts (first+length) - counts first := by
  induction length with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one,Finset.filter_insert]
    by_cases h : counts (first+n) < counts (first+n+1)
    · rw [ite_eq_left h,Finset.card_insert_of_notMem]
      · rw [← Nat.add_assoc first n 1]
        have lo : counts first ≤ counts (first+n) := mono (Nat.le_add_right ..)
        omega
      · simp
    · rw [ite_eq_right h]
      exact ih.trans (Nat.sub_le_sub_right (mono (Nat.le_succ _)) _)

/-- Appendix A.5. At most `n−1` depths can split the name classes of a
nonempty set of at most `n` occurrences. The argument applies to depth
counts depending on an arbitrary finite name type at each depth. -/
theorem at_most_strict_depths {X : Type} [Fintype X] [Nonempty X]
    {Name : ℕ → Type} (name : (j : ℕ) → X → Name j)
    (refines : ∀ j x y, name (j+1) x = name (j+1) y → name j x = name j y)
    (first length : ℕ) :
    ((Finset.range length).filter (fun i => ∃ x y, name (first+i) x = name (first+i) y ∧
      name (first+i+1) x ≠ name (first+i+1) y)).card ≤ Fintype.card X - 1 := by
  let c := fun j => (Finset.univ.image (name j)).card
  have mono : Monotone c := monotone_nat_of_le_succ fun j => classes_monotone _ _ (refines j)
  have incl : (Finset.range length).filter (fun i => ∃ x y, name (first+i) x = name (first+i) y ∧
      name (first+i+1) x ≠ name (first+i+1) y) ⊆
        (Finset.range length).filter (fun i => c (first+i) < c (first+i+1)) := by
    intro i hi
    obtain ⟨hmem,x,y,hxy,hne⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hmem,classes_strict _ _ (refines (first+i)) hxy hne⟩
  have cap : c (first+length) ≤ Fintype.card X := by
    exact Finset.card_image_le.trans_eq Finset.card_univ
  have pos : 1 ≤ c first := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact Finset.card_pos.mpr ⟨name first x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
  exact (Finset.card_le_card incl).trans ((count_increases c mono first length).trans ((Nat.sub_le_sub_right cap _).trans (Nat.sub_le_sub_left pos _)))


/-- The depth-zero record keeps absent and self slots distinct. A deeper
record keeps the child name on a genuine slot. -/
def Name (Label Slot : Type) : ℕ → Type
  | 0 => Label × (Slot → Option Bool)
  | d + 1 => Label × (Slot → Option (Option (Name Label Slot d)))

instance [Fintype Label] [Fintype Slot] (d : ℕ) : Fintype (Name Label Slot d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype (Label × (Slot → Option Bool)))
  | succ d ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Label × (Slot → Option (Option (Name Label Slot d)))))

variable {Label : Type}

/-- The finite description at any depth, using the fixed local labels and
stopping at self entries. -/
def describe (label : V → Label) (step : V → Slot → Option V) :
    (d : ℕ) → V → Name Label Slot d
  | 0, x => (label x, fun a => (step x a).map (fun y => decide (y = x)))
  | d+1, x => (label x, fun a => (step x a).map (fun y => if y = x then none else some (describe label step d y)))

/-- Forget the last level of a finite name. -/
def truncate (d : ℕ) : Name Label Slot (d+1) → Name Label Slot d :=
  match d with
  | 0 => fun x => (x.1, fun a => (x.2 a).map (fun n => decide (n = none)))
  | j+1 => fun x => (x.1, fun a => (x.2 a).map (Option.map (truncate j)))

@[simp] theorem truncate_describe (label : V → Label) (step : V → Slot → Option V) (d : ℕ) (x : V) :
    truncate d (describe label step (d+1) x) = describe label step d x := by
  induction d generalizing x with
  | zero =>
    unfold truncate describe
    congr 1
    funext a
    cases he : step x a with
    | none => simp [he]
    | some y => by_cases h : y = x <;> simp [he,h]
  | succ d ih =>
    unfold truncate describe
    congr 1
    funext a
    cases he : step x a with
    | none => simp [he]
    | some y => by_cases h : y = x <;> simp [he,h, ih]

/-- Increasing the naming depth can split occurrence classes. -/
theorem name_refinement (label : V → Label) (step : V → Slot → Option V)
    (d : ℕ) (x y : V) (equal : describe label step (d+1) x = describe label step (d+1) y) :
    describe label step d x = describe label step d y := by
  simpa only [truncate_describe] using congrArg (truncate d) equal

/-- Appendix A.5. Equal next-depth names agree on the target name of any
strict exposed slot. On a stable depth this applies to all representatives
of one name in the unfolded neighborhood. -/
theorem slot_consistency (label : V → Label) (step : V → Slot → Option V)
    (d : ℕ) {x y u : V} (a : Slot)
    (equal : describe label step (d+1) x = describe label step (d+1) y)
    (he : step x a = some u) (strict : u ≠ x) :
    ∃ v, step y a = some v ∧ v ≠ y ∧ describe label step d u = describe label step d v := by
  have h : ((step x a).map (fun v => if v = x then none else some (describe label step d v))) =
      ((step y a).map (fun v => if v = y then none else some (describe label step d v))) :=
    congrFun (congrArg Prod.snd equal) a
  rw [he] at h
  cases ht : step y a with
  | none => simp [ht] at h
  | some v =>
    by_cases eq : v = y
    · simp [ht,eq,strict] at h
    · exact ⟨v,rfl,eq,by simpa [ht,eq,strict] using h⟩

/-- Equal names record the same self slots, including at depth zero. -/
theorem same_self_slot (label : V → Label) (step : V → Slot → Option V)
    (d : ℕ) {x y : V} (a : Slot) (same : describe label step d x = describe label step d y) :
    step x a = some x ↔ step y a = some y := by
  have implication : ∀ u v : V, describe label step d u = describe label step d v →
      step u a = some u → step v a = some v := by
    intro u v eq self
    cases d with
    | zero =>
      have h := congrFun (congrArg Prod.snd eq) a
      change (step u a).map (fun w => decide (w = u)) = _ at h
      rw [self] at h
      cases he : step v a with
      | none => simp [describe,he] at h
      | some w =>
        have h' : w = v := by simpa [describe,he,eq_comm] using h
        simp [h']
    | succ d =>
      have h := congrFun (congrArg Prod.snd eq) a
      change (step u a).map (fun w => if w = u then none else some (describe label step d w)) = _ at h
      rw [self] at h
      cases he : step v a with
      | none => simp [describe,he] at h
      | some w =>
        by_cases h' : w = v
        · simp [h']
        · simp [describe,he,h'] at h
  exact ⟨implication x y same,implication y x same.symm⟩

end HirschJournal.FiniteNames
