import HirschJournal.HistoryNeighborhood

/-!
# Interpreting the finite table seen from a root (Appendix A.5)

An interpretation matches every observed successor and absent slot. A
bounded query has the same answer in any two matching tables. This also
defines the query on a bad depth: use a matching table if one exists and
the fixed default otherwise.
-/

noncomputable section
open Classical
open HirschJournal.FiniteNames

namespace HirschJournal.Marking.Board

variable {V W : Type} {slots : ℕ} {level : W → ℕ}

/-- What a table on the finite names must reproduce from this root. The
physical board may have distinct vertices carrying the same finite name. -/
def Realizes (G : Board V slots) (name : V → W) (root : V) (room : ℕ) (table : AtLayer level slots) : Prop :=
  ∀ v, G.Near G room root v → ∀ s, table.board.testSlot (name v) s = (G.testSlot v s).map name

variable (G : Board V slots) (name : V → W) {root : V}

theorem Realizes.shrink {r R : ℕ} {t : AtLayer level slots} (real : G.Realizes name root R t) (bound : r ≤ R) :
    G.Realizes name root r t := fun v p => real v (Near.widen G G p bound)

theorem Realizes.from_near {r s R : ℕ} {v : V} {t : AtLayer level slots}
    (real : G.Realizes name root R t) (front : G.Near G r root v) (room : r+s ≤ R) :
    G.Realizes name v s t := fun z p => real z (Near.widen G G (Near.trans G G front p) room)

theorem realizations_agree {r : ℕ} {A B : AtLayer level slots}
    (left : G.Realizes name root r A) (right : G.Realizes name root r B) :
    A.board.SameThrough B.board (fun _ => True) (fun _ => True) r (name root) := by
  intro w reached
  have lift {k : ℕ} {v : V} {z : W} (path : A.board.Near B.board k (name v) z)
      (l : G.Realizes name v k A) (m : G.Realizes name v k B) :
      ∃ p : V, name p = z ∧ G.Near G k v p := by
    induction k generalizing v z with
    | zero =>
      cases path with
      | here => exact ⟨v,rfl,.here _ _⟩
    | succ k ih =>
      cases path with
      | here => exact ⟨v,rfl,.here _ _⟩
      | @step _ _ next last s edge tail =>
        have raw : (G.testSlot v s).map name = some next := by
          rcases edge with a | b
          · exact (l _ (.here _ _) s).symm.trans a
          · exact (m _ (.here _ _) s).symm.trans b
        obtain ⟨q,hq,qn⟩ := Option.map_eq_some_iff.mp raw
        subst next
        have atQ : G.Near G 1 v q := .step (Or.inl hq) (.here _ _)
        obtain ⟨p,eq,hp⟩ := ih tail (Realizes.from_near G name l atQ (by omega))
          (Realizes.from_near G name m atQ (by omega))
        exact ⟨p,eq,.step (Or.inl hq) hp⟩
  obtain ⟨p,eq,seen⟩ := lift reached left right
  subst w
  exact ⟨rfl,fun s => (left p seen s).trans (right p seen s).symm,Iff.rfl⟩

/-- Interpret a bounded predicate on the named slots. Failure of local
consistency receives the fixed value false. -/
def readTable {r : ℕ} (root : V) (query : AtLayer level slots → W → Prop) : Prop :=
  if found : ∃ A : AtLayer level slots, G.Realizes name root r A then query found.choose (name root) else False

theorem readTable_agrees {r : ℕ} (query : AtLayer level slots → W → Prop)
    (locality : ∀ (A B : AtLayer level slots) (w : W),
      A.board.SameThrough B.board (fun _ => True) (fun _ => True) r w → (query A w ↔ query B w))
    (T : AtLayer level slots) (real : G.Realizes name root r T) :
    G.readTable (r:=r) name root query ↔ query T (name root) := by
  have found : ∃ A : AtLayer level slots, G.Realizes name root r A := ⟨T,real⟩
  rw [readTable,dite_eq_left found]
  exact locality _ _ _ (G.realizations_agree name found.choose_spec real)

end HirschJournal.Marking.Board
