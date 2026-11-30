import HirschJournal.BoardInclusion
import HirschJournal.BoardCompletion
import HirschJournal.NamedDraws

/-!
# Names are independent of the enclosing term (Appendix A.5)

The numerical rank is used to terminate a periodic slot run. Its value
does not enter the name. Therefore a descendant has exactly the same
periodic residues and finite descriptions in every term containing it.
-/

noncomputable section
open Classical

namespace HirschJournal.FiniteNames

variable {V W S A B : Type}

private theorem run_at_missing (r : V → ℕ) (step : V → S → Option V)
    (down : ∀ x a y, step x a = some y → y ≠ x → r y < r x)
    {u : V} {s : S} (tail : List S) (h : step u s = none) :
    periodicLength r step down (s::tail) u = 0 := by
  rw [periodicLength]
  split
  · rfl
  · rename_i v hv; rw [h] at hv; contradiction

private theorem run_at_slot (r : V → ℕ) (step : V → S → Option V)
    (down : ∀ x a y, step x a = some y → y ≠ x → r y < r x)
    {u v : V} {s : S} (tail : List S) (h : step u s = some v) :
    periodicLength r step down (s::tail) u =
      if v = u then 0 else 1 + periodicLength r step down (tail++[s]) v := by
  rw [periodicLength]
  split
  · rename_i hv; rw [h] at hv; contradiction
  · rename_i y hy; obtain rfl := Option.some.inj (hy.symm.trans h); rfl

/-- Periodic runs are unchanged by any inclusion preserving the slots,
irrespective of the two ranks chosen for well-founded recursion. -/
theorem periodic_inclusion (emb : V ↪ W) (step : V → S → Option V) (next : W → S → Option W)
    (slots : ∀ u a, next (emb u) a = (step u a).map emb) (r : V → ℕ) (t : W → ℕ)
    (down : ∀ u a v, step u a = some v → v ≠ u → r v < r u)
    (descent : ∀ u a v, next u a = some v → v ≠ u → t v < t u)
    (word : List S) (u : V) :
    periodicLength t next descent word (emb u) = periodicLength r step down word u := by
  cases word with
  | nil => rw [periodicLength,periodicLength]
  | cons s rest =>
    cases he : step u s with
    | none =>
      have large : next (emb u) s = none := by rw [slots,he]; rfl
      rw [run_at_missing _ _ _ _ he,run_at_missing _ _ _ _ large]
    | some v =>
      have large : next (emb u) s = some (emb v) := by rw [slots,he]; rfl
      rw [run_at_slot _ _ _ _ he,run_at_slot _ _ _ _ large,emb.injective.eq_iff]
      by_cases hv : v = u
      · simp [hv]
      · simp only [hv,ite_false]
        exact congrArg (1 + ·) (periodic_inclusion emb step next slots r t down descent (rest++[s]) v)
termination_by r u
decreasing_by exact down _ _ _ he hv

/-- Apply an arbitrary relabeling to the labels in every level of a name. -/
def mapLabel (f : A → B) : (d : ℕ) → Name A S d → Name B S d
  | 0,x => (f x.1,x.2)
  | d+1,x => (f x.1,fun s => (x.2 s).map (Option.map (mapLabel f d)))

theorem describe_inclusion (emb : V ↪ W) (step : V → S → Option V) (next : W → S → Option W)
    (slots : ∀ u a, next (emb u) a = (step u a).map emb) (l : V → A) (large : W → A)
    (labels : ∀ u, large (emb u) = l u) (d : ℕ) (u : V) :
    describe large next d (emb u) = describe l step d u := by
  induction d generalizing u with
  | zero =>
    apply Prod.ext (labels u)
    funext s; simp only [describe,slots]; cases step u s <;> simp [emb.injective.eq_iff]
  | succ d ih =>
    apply Prod.ext (labels u)
    funext s; simp only [describe,slots]; cases step u s <;> simp [emb.injective.eq_iff,ih]

theorem mapLabel_describe (f : A → B) (label : V → A) (step : V → S → Option V)
    (d : ℕ) (u : V) : mapLabel f d (describe label step d u) = describe (f ∘ label) step d u := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    refine Prod.ext ?_ ?_
    · rfl
    funext s
    cases move : step u s with
    | none => simp [mapLabel,describe,move]
    | some v => by_cases hv : v = u <;> simp [mapLabel,describe,move,hv,ih]

end HirschJournal.FiniteNames

namespace HirschJournal.Marking.Board

open HirschJournal.FiniteNames

variable {V W : Type} [Fintype V] [Fintype W] {slots : ℕ} {G : Board V slots} {H : Board W slots}

omit [Fintype V] [Fintype W] in
theorem Inclusion.testSlot (I : Inclusion G H) (v : V) (s : TestSlot slots) :
    H.testSlot (I.emb v) s = (G.testSlot v s).map I.emb := by
  rcases s with d | ⟨d,k⟩
  · exact I.basic v d
  · exact I.slot v d k

theorem Inclusion.boardLabel (I : Inclusion G H) (cap : ℕ) (u : V) :
    H.boardLabel cap (I.emb u) = G.boardLabel cap u := by
  apply Prod.ext (I.layer u)
  funext word
  change (periodicLength H.descend H.testSlot H.descend_step word.val (I.emb u) : ZMod (cap+1)) =
    (periodicLength G.descend G.testSlot G.descend_step word.val u : ZMod (cap+1))
  rw [periodic_inclusion I.emb _ _ I.testSlot _ _ G.descend_step H.descend_step]

/-- The finite table of possible names stores the key's layer in
`Fin (3*sites)`. The cycle labels themselves are unchanged. -/
def boundedLabel (G : Board V slots) (sites cap : ℕ) (bound : ∀ v, G.layer v < 3*sites) (v : V) :
    LocalData sites (TestSlot slots) cap := (⟨G.layer v,bound v⟩,(G.boardLabel cap v).2)

theorem boundedLabel_recovers (sites cap : ℕ) (bound : ∀ v, G.layer v < 3*sites) (d : ℕ) (v : V) :
    mapLabel (fun x : LocalData sites (TestSlot slots) cap => (x.1.val,x.2)) d
      (describe (G.boundedLabel sites cap bound) G.testSlot d v) =
      describe (G.boardLabel cap) G.testSlot d v := by
  rw [mapLabel_describe]; rfl

end HirschJournal.Marking.Board
