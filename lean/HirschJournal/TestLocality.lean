import HirschJournal.BoardCompletion
import HirschJournal.TermEscape

/-!
# The finite neighborhood read by a path test (Appendix A.4–A.5)

Place two candidate completions on the same set of vertex names. If they
agree on all move slots in a neighborhood, every sufficiently short test
reads the same vertices and charges the same keys. A flagged move inspects
one additional slot for its witness.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking.Board

variable {V : Type} {slots : ℕ} (G H : Board V slots)

/-- Reachable in at most `r` slots of either table. The common neighborhood
makes the comparison of the two completions symmetric. -/
inductive Near : ℕ → V → V → Prop
  | here (r : ℕ) (u : V) : Near r u u
  | step {r : ℕ} {u v z : V} {s : TestSlot slots}
      (edge : G.testSlot u s = some v ∨ H.testSlot u s = some v)
      (tail : Near r v z) : Near (r+1) u z

theorem Near.widen {r s : ℕ} {u z : V} (path : G.Near H r u z) (bound : r ≤ s) : G.Near H s u z := by
  induction path generalizing s with
  | here => exact .here _ _
  | step e _ ih =>
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    exact .step e (ih (by omega))

theorem Near.symm {r : ℕ} {u z : V} (path : G.Near H r u z) : H.Near G r u z := by
  induction path with
  | here => exact .here _ _
  | step e _ ih => exact .step e.symm ih

theorem Near.trans {r s : ℕ} {u v z : V} (front : G.Near H r u v) (back : G.Near H s v z) :
    G.Near H (r+s) u z := by
  induction front with
  | here => exact back.widen G H (by omega)
  | @step r x y z a e tail ih =>
    exact (by simpa [Nat.succ_add] using Near.step e (ih back))

/-- Data read at each visited vertex: its layer, its slots and the
current liveness decision. -/
structure SameAt (live other : V → Prop) (u : V) : Prop where
  layer : G.layer u = H.layer u
  slot : ∀ s, G.testSlot u s = H.testSlot u s
  alive : live u ↔ other u

abbrev SameThrough (live other : V → Prop) (r : ℕ) (u : V) : Prop :=
  ∀ v, G.Near H r u v → G.SameAt H live other v

namespace SameThrough

variable {G H} {live other : V → Prop} {r s : ℕ} {u v : V}

theorem atRoot (h : G.SameThrough H live other r u) : G.SameAt H live other u := h _ (.here _ _)

theorem restrict (h : G.SameThrough H live other r u) (size : s ≤ r) : G.SameThrough H live other s u :=
  fun z p => h z (Near.widen G H p size)

theorem tail (h : G.SameThrough H live other (r+1) u) {a : TestSlot slots}
    (move : G.testSlot u a = some v) : G.SameThrough H live other r v :=
  fun z path => h z (.step (Or.inl move) path)

theorem symm (h : G.SameThrough H live other r u) : H.SameThrough G other live r u := by
  intro z p
  have eq := h z (Near.symm H G p)
  exact ⟨eq.layer.symm,fun a => (eq.slot a).symm,eq.alive.symm⟩

theorem flags (h : G.SameThrough H live other (r+1) u) (d : Bool) : G.flagged live u d ↔ H.flagged other u d := by
  constructor
  · rintro ⟨k,v,hk,alive⟩
    have eq : G.candidate u d k = H.candidate u d k := h.atRoot.slot (.inr (d,k))
    exact ⟨k,v,eq ▸ hk,((tail h (a := .inr (d,k)) hk).atRoot.alive).1 alive⟩
  · rintro ⟨k,v,hk,alive⟩
    have eq : G.candidate u d k = H.candidate u d k := h.atRoot.slot (.inr (d,k))
    exact ⟨k,v,eq.symm ▸ hk,((tail h.symm (a := .inr (d,k)) hk).atRoot.alive).1 alive⟩

theorem step_charge {m : Step V} (h : G.SameThrough H live other (r+1) m.source) :
    G.charge live m = H.charge other m := by
  unfold Board.charge
  rw [h.flags m.direction]
  split
  · exact h.atRoot.slot (.inl m.direction)
  · rfl

end SameThrough

theorem valid_has_slot {m : Step V} (ok : G.valid m) : ∃ a, G.testSlot m.source a = some m.destination := by
  rcases ok with hb|⟨_,k,hk⟩
  · exact ⟨.inl m.direction,hb⟩
  · exact ⟨.inr (m.direction,k),hk⟩

theorem valid_transfer {m : Step V} {live other} (same : G.SameAt H live other m.source)
    (valid : G.valid m) : H.valid m := by
  rcases valid with hb|⟨ne,k,hk⟩
  · exact Or.inl ((same.slot (.inl m.direction)).symm.trans hb)
  · exact Or.inr ⟨ne,k,(same.slot (.inr (m.direction,k))).symm.trans hk⟩

theorem Walk.near {area : Set ℕ} {u v : V} {ms} (walk : G.Walk area u ms v) :
    G.Near H ms.length u v := by
  induction walk with
  | stop => exact .here _ _
  | next _ valid _ ih =>
    obtain ⟨a,h⟩ := G.valid_has_slot valid
    exact .step (Or.inl h) ih

theorem Walk.same_trace {area : Set ℕ} {u v : V} {ms} {live other}
    (walk : G.Walk area u ms v) (same : G.SameThrough H live other ms.length u) :
    H.Walk area u ms v ∧ G.charges live ms = H.charges other ms ∧ ∀ s, G.cost s ms = H.cost s ms := by
  induction walk with
  | stop => exact ⟨.stop _,rfl,fun _ => rfl⟩
  | @next m rest last inside valid _ ih =>
    obtain ⟨a,h⟩ := G.valid_has_slot valid
    obtain ⟨part,charges,cost⟩ := ih (same.tail h)
    have root := same.atRoot
    have site : G.site m.source = H.site m.source := congrArg (· / 3) root.layer
    refine ⟨.next (site ▸ inside) (G.valid_transfer H root valid) part,?_,?_⟩
    · simp only [Board.charges,List.filterMap_cons] at charges ⊢
      rw [same.step_charge,charges]
    · intro s
      have eq := cost s
      by_cases h : G.site m.source = s
      · simpa [Board.cost,h,site.symm.trans h] using congrArg Nat.succ eq
      · have n : H.site m.source ≠ s := site ▸ h
        simpa [Board.cost,h,n] using eq

theorem Spine.same_trace {area : Set ℕ} {u v : V} {d ms} {live other}
    (path : G.Spine area d u ms v) (same : G.SameThrough H live other ms.length u) : H.Spine area d u ms v := by
  induction path with
  | stop => exact .stop _
  | @next m rest last inside dir basic _ ih =>
    have root := same.atRoot
    have site : G.site m.source = H.site m.source := congrArg (· / 3) root.layer
    exact .next (site ▸ inside) dir ((root.slot (.inl d)).symm.trans basic)
      (ih (same.tail (a := .inl d) basic))

end HirschJournal.Marking.Board
