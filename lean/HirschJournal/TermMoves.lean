import HirschJournal.TermLegs
import HirschJournal.FinalKeys

/-!
# Moves of the compressed term (Appendix A.5)

The two basic moves at a blank enter its ordinary children. At a micro term
the basic move goes straight to its directional key. A candidate move ends
at a retained term on that same leg. These descriptions are independent of
the structural and rank draws.
-/

noncomputable section

namespace HirschJournal.NativeStates.TermLegs

open HirschJournal.Marking

variable {n : ℕ} (micro : ℕ → Prop) [DecidablePred micro]

/-- Ordinary children of a blank in their physical directions. -/
def child (v : Node n) (d : Bool) : Option (Tip n) :=
  match v with
  | ⟨_,.leaf _⟩ => none
  | ⟨_,.fork _ l r⟩ => some (if d then .real ⟨_,r⟩ else .real ⟨_,l⟩)

/-- Basic moves use exactly the physical leg at an interior. -/
def basicTip (v : Tip n) (d : Bool) : Option (Tip n) :=
  match v with
  | .shore _ _ => none
  | .real u => if micro u.layer then some (straight micro d u.term).key else child u d

/-- A finite board represents the moves of a term if its basic moves and
candidate slots have the displayed physical endpoints. Candidate slots may
be padded with empty entries. -/
structure Representation {V : Type} {slots : ℕ} (G : Board V slots)
    (keep : Bool → Node n → Bool) where
  display : V → Tip n
  faithful : Function.Injective display
  basic : ∀ u d, (G.basic u d).map display = basicTip micro (display u) d
  candidates : ∀ u d v, (∃ k, G.candidate u d k = some v) ↔
    ∃ a b : Node n, display u = .real a ∧ display v = .real b ∧ b ∈ witnesses micro keep d a

/-- Every witness on a physical leg occurs in the board, including retained
self entries which can set a flag without adding a move. -/
def CoversWitnesses {V : Type} {slots : ℕ} {G : Board V slots}
    {keep : Bool → Node n → Bool} (R : Representation micro G keep) : Prop :=
  ∀ u d a, R.display u = .real a → ∀ b ∈ witnesses micro keep d a,
    ∃ v, R.display v = .real b

namespace Representation

variable {micro} {V : Type} {slots : ℕ} {G : Board V slots} {keep : Bool → Node n → Bool}
  (R : Representation micro G keep)

/-- A draw flags a physical term if one of its actual retained witnesses is live. -/
def HasWitness (live : V → Prop) (a : Node n) (d : Bool) : Prop :=
  ∃ b ∈ witnesses micro keep d a, ∃ v, R.display v = .real b ∧ live v

/-- Use the final escape test on the actual board for both directions,
including at depths where distinct local descriptions have been identified. -/
def Marked (live : V → Prop) (openKeys : Finset V) (a : Node n) : Prop :=
  micro a.layer ∧ ∀ d, R.HasWitness live a d ∧
    ∃ g ∈ openKeys, R.display g = (straight micro d a.term).key

/-- A mark anywhere on a represented move forces that move to charge its
directional key. This includes marks on the part of the leg beyond a jump,
so it applies in particular to every term actually traversed. -/
theorem inherited_charge {live : V → Prop} {openKeys : Finset V} {m : Step V}
    {a v : Node n} (source : R.display m.source = .real a) (inside : micro a.layer)
    (visited : v ∈ (straight micro m.direction a.term).visited)
    (marked : R.Marked live openKeys v) :
    ∃ key ∈ openKeys, G.charge live m = some key ∧
      R.display key = (straight micro m.direction v.term).key := by
  obtain ⟨⟨b,hb,w,hw,alive⟩,key,hkey,display⟩ := marked.2 m.direction
  have inherited := witnesses_inherit micro keep m.direction a.term visited hb
  obtain ⟨k,hk⟩ := (R.candidates m.source m.direction w).2 ⟨a,b,source,hw,inherited⟩
  have flag : G.flagged live m.source m.direction := ⟨k,w,hk,alive⟩
  have basic := R.basic m.source m.direction
  rw [source,basicTip,ite_eq_left inside,← (key_and_suffix micro m.direction a.term v visited).1,
    ← display] at basic
  cases hb : G.basic m.source m.direction with
  | none => simp [hb] at basic
  | some g =>
    have eq : g = key := R.faithful (by simpa [hb] using basic)
    subst g
    exact ⟨key,hkey,by simp [Board.charge,flag,hb],display⟩

/-- A marked term can be assigned its original site from either directional
key. This is a property of the three-layer contraction of a physical site. -/
def KeysAtSite (home : Node n → ℕ) : Prop :=
  ∀ a : Node n, micro a.layer → ∀ d g, R.display g = (straight micro d a.term).key →
    G.site g = home a

theorem visited_micro (d : Bool) {j : ℕ} (t : Term n j) {v : Node n}
    (visited : v ∈ (straight micro d t).visited) : micro v.layer := by
  induction t with
  | leaf j =>
    by_cases h : micro j
    · simp only [straight,h,ite_true,List.mem_singleton] at visited
      subst v; exact h
    · simp [straight,h] at visited
  | @fork j inside l r ihl ihr =>
    by_cases h : micro (j+1)
    · cases d <;> simp only [straight,h,ite_true,Bool.false_eq_true,ite_false,List.mem_cons] at visited
      · rcases visited with rfl|hv
        · exact h
        · exact ihl hv
      · rcases visited with rfl|hv
        · exact h
        · exact ihr hv
    · simp [straight,h] at visited

/-- Unfold one legal board move into one string of identical physical
directions, checking every marked physical term against the charge. -/
theorem expand_move {live : V → Prop} {keys : Finset V} {m : Step V} (ok : G.valid m)
    {home : Node n → ℕ} (located : R.KeysAtSite home) (site : ℕ)
    (paid : ∀ g ∈ keys, G.charge live m = some g → G.site g = site)
    {tail : List Bool}
    (next : Continuation (fun v => R.Marked live keys v → home v = site) (R.display m.destination) tail) :
    ∃ k, Continuation (fun v => R.Marked live keys v → home v = site) (R.display m.source)
      (List.replicate k m.direction ++ tail) := by
  let valid := fun v => R.Marked live keys v → home v = site
  have clear {a : Node n} (source : R.display m.source = .real a) (hm : micro a.layer) :
      ∀ v ∈ (straight micro m.direction a.term).visited, valid v := by
    intro v hv mark
    obtain ⟨g,hg,ch,look⟩ := R.inherited_charge source hm hv mark
    exact (located v mark.1 m.direction g look).symm.trans (paid g hg ch)
  rcases ok with hb|⟨_,i,hc⟩
  · have moves := R.basic m.source m.direction
    rw [hb,Option.map_some] at moves
    cases src : R.display m.source with
    | shore j d => simp [src,basicTip] at moves
    | real a =>
      rw [src,basicTip] at moves
      by_cases hm : micro a.layer
      · rw [ite_eq_left hm,Option.some.injEq] at moves
        rw [moves] at next
        exact expand_leg micro valid m.direction a.term tail (clear src hm) next
      · rw [ite_eq_right hm] at moves
        have root : valid a := fun h => False.elim (hm h.1)
        obtain ⟨j,t⟩ := a
        cases t with
        | leaf j => simp [child] at moves
        | @fork j h l r =>
          cases hd : m.direction with
          | false =>
            have eq : R.display m.destination = .real ⟨j,l⟩ := by simpa [child,hd] using moves
            rw [eq] at next
            exact ⟨1,by simpa [hd,Continuation] using Path.west root next⟩
          | true =>
            have eq : R.display m.destination = .real ⟨j+2,r⟩ := by simpa [child,hd] using moves
            rw [eq] at next
            exact ⟨1,by simpa [hd,Continuation] using Path.east root next⟩
  · obtain ⟨a,b,src,dst,member⟩ := (R.candidates ..).1 ⟨i,hc⟩
    have visited := (List.mem_filter.mp member).1
    have hm : micro a.layer := by
      by_contra h
      obtain ⟨j,t⟩ := a
      cases t <;> simp_all [straight]
    rw [src]
    rw [dst] at next
    exact expand_jump micro valid m.direction a.term visited tail (clear src hm) next

end Representation

end HirschJournal.NativeStates.TermLegs
