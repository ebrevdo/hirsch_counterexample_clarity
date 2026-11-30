import HirschJournal.BoardCompletion
import HirschJournal.TermEscape
import Mathlib.Data.List.Sort

/-!
# Ordering heavy cuts by redirected slot words (Appendix A.4)

A west test can charge a key without moving to it. Redirect the last slot
of its prefix to the basic step that reached the charged key. The resulting
word ends at that key, and its length is bounded by the original test.
-/

noncomputable section
open Classical
open HirschJournal.FiniteNames
open scoped BigOperators

namespace HirschJournal.Marking.Board

variable {V : Type} {slots : ℕ} (G : Board V slots)

/-- A fixed order on the two directions followed by their candidate slots. -/
def slotNumber : TestSlot slots → ℕ
  | .inl false => 0
  | .inl true => 1
  | .inr (false,k) => 2+2*k.val
  | .inr (true,k) => 3+2*k.val

theorem slotNumber_injective : Function.Injective (@slotNumber slots) := by
  intro a b
  rcases a with (d|⟨d,k⟩) <;> rcases b with (f|⟨f,j⟩) <;>
    cases d <;> cases f <;> simp [slotNumber] <;> intros <;> omega

def slotDirection : TestSlot slots → Bool
  | .inl d => d
  | .inr (d,_) => d

/-- The codes of a test prefix before its last, redirected slot. -/
inductive Spells : List (Step V) → List (TestSlot slots) → Prop
  | nil : Spells [] []
  | cons {m : Step V} {s : TestSlot slots} {ms ss}
      (slot : strictSlot G.testSlot m.source s = some m.destination)
      (direction : slotDirection s = m.direction)
      (tail : Spells ms ss) : Spells (m::ms) (s::ss)

theorem Spells.length {ms ws} (h : G.Spells ms ws) : ws.length = ms.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

theorem Walk.spelling {area : Set ℕ} {u v : V} {ms : List (Step V)} (walk : G.Walk area u ms v) :
    ∃ ws, G.Spells ms ws := by
  induction walk with
  | stop => exact ⟨[],.nil⟩
  | @next m _ _ _ valid _ ih =>
    obtain ⟨ws,rest⟩ := ih
    rcases valid with basic|⟨ne,k,hk⟩
    · exact ⟨_,.cons ((strictSlot_some G.testSlot).2
        ⟨show G.testSlot m.source (.inl m.direction) = _ from basic,
          fun eq => (G.basic_rank basic).ne (congrArg G.rank eq.symm)⟩) rfl rest⟩
    · exact ⟨_,.cons ((strictSlot_some G.testSlot).2
        ⟨show G.testSlot m.source (.inr (m.direction,k)) = _ from hk,ne⟩) rfl rest⟩

theorem Spells.endpoint {area : Set ℕ} {u v : V} {ms ws} (h : G.Spells ms ws)
    (walk : G.Walk area u ms v) : follow G.testSlot ws u = some v := by
  induction h generalizing u with
  | nil => cases walk; rfl
  | cons head _ _ ih =>
    cases walk with
    | next _ _ tail => simp only [follow,head,Option.bind_some]; exact ih tail

/-- A test reads the prefix, hits a charged move, and changes its last
slot to that move's basic slot. The remainder certifies the test budget. -/
def Redirects (area : Set ℕ) (live : V → Prop) (b : ℕ) (x g : V) (word : List (TestSlot slots)) : Prop :=
  ∃ pre m rest raw, G.WestTest area b x (pre ++ m :: rest) ∧ G.Spells pre raw ∧
    G.charge live m = some g ∧ word = raw ++ [.inl m.direction]

theorem redirects_endpoint {area : Set ℕ} {live : V → Prop} {b : ℕ} {x g : V} {ws}
    (h : G.Redirects area live b x g ws) : follow G.testSlot ws x = some g := by
  obtain ⟨pre,m,rest,raw,test,spells,ch,rfl⟩ := h
  obtain ⟨_,walk,_⟩ := test.walk
  obtain ⟨p,hpre,hpost⟩ := walk.split
  cases hpost with
  | next _ _ _ =>
    have ba := G.charge_basic ch
    have slot := (strictSlot_some G.testSlot).2
      ⟨show G.testSlot m.source (.inl m.direction) = some g from ba,
        fun e => (G.basic_rank ba).ne (congrArg G.rank e.symm)⟩
    simp [follow_append,Spells.endpoint G spells hpre,follow,slot]

theorem redirects_length {area : Set ℕ} {live : V → Prop} {b : ℕ} {x g : V} {ws}
    (h : G.Redirects area live b x g ws) (sites : Finset ℕ) (allSites : ∀ v, G.site v ∈ sites) :
    ws.length ≤ sites.card*(b+3) := by
  obtain ⟨pre,m,rest,raw,test,spells,_,rfl⟩ := h
  have budget : (pre++m::rest).length ≤ sites.card*(b+3) := by
    rw [← NativeStates.TermLegs.Representation.count_moves G sites allSites]
    calc
      _ ≤ ∑ _s ∈ sites,(b+3) := Finset.sum_le_sum (fun s _ => test.cost s)
      _ = _ := by simp
  simp only [List.length_append,List.length_cons,List.length_nil,zero_add,spells.length] at *
  omega

theorem redirects_of_charge {area : Set ℕ} {live : V → Prop} {b : ℕ} {x g : V} {ms}
    (test : G.WestTest area b x ms) (charge : g ∈ G.charges live ms) :
    ∃ ws, G.Redirects area live b x g ws := by
  obtain ⟨m,hm,ch⟩ := List.mem_filterMap.mp charge
  obtain ⟨pre,rest,rfl⟩ := List.mem_iff_append.mp hm
  obtain ⟨_,walk,_⟩ := test.walk
  obtain ⟨_,hpre,_⟩ := walk.split
  obtain ⟨raw,spells⟩ := hpre.spelling
  exact ⟨_,pre,m,rest,raw,test,spells,ch,rfl⟩

end HirschJournal.Marking.Board
