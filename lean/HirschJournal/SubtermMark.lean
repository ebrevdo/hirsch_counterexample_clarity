import HirschJournal.BoardInclusion
import HirschJournal.PhysicalEscape

/-!
# A marking evaluated on the subterm itself (Appendix A.5)

The structural draws assign liveness and the preceding opening decision to
each actual tip. The final test is performed on the full descendant board of
the term being marked. Its escape survives when that board is included in
the board of an ancestor.
-/

noncomputable section
open Classical

namespace HirschJournal.NativeStates.TermLegs

open HirschJournal.Marking

variable {n j i slots : ℕ} {micro : ℕ → Prop} [DecidablePred micro]

/-- Include every vertex of a subterm's board in its ancestor's board. -/
def includeTip {t : Term n i} {top : Term n j} (inside : pool t ⊆ pool top) :
    Vertices t ↪ Vertices top where
  toFun u := ⟨u.val,inside u.property⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun u : Vertices top => u.val) h)

/-- The inclusion preserves all move slots, including self and missing slots. -/
def includeBoard (P : Panel micro) {t : Term n i} {top : Term n j} (small : P.Fits t) (large : P.Fits top)
    (keep : Bool → Node n → Bool) (inside : pool t ⊆ pool top) :
    Board.Inclusion (actualBoard P t small keep slots) (actualBoard P top large keep slots) where
  emb := includeTip inside
  layer _ := rfl
  basic u d := by
    apply Option.map_injective (f := Subtype.val) Subtype.val_injective
    rw [actual_basic,Option.map_map]
    exact (actual_basic P t small keep u d).symm
  slot u d k := by
    apply Option.map_injective (f := Subtype.val) Subtype.val_injective
    rw [actual_slot,Option.map_map]
    exact (actual_slot P t small keep u d k).symm

variable (P : Panel micro) (keep : Bool → Node n → Bool)

/-- The same named decisions supply all descendant boards at every root. -/
structure NamedDecisions (n : ℕ) where
  live : Tip n → Prop
  old : Tip n → Prop
  direction : Bool

def previous (draw : NamedDecisions n) (t : Term n j) : Finset (Vertices t) :=
  Finset.univ.filter fun u => draw.old u.val

def finalAt (t : Term n j) (fit : P.Fits t) (draw : NamedDecisions n) (E : ℕ) : Finset (Vertices t) :=
  (actualBoard P t fit keep slots).finalOpen Set.univ (fun u => draw.live u.val) (previous draw t) draw.direction E

/-- A site-independent slot budget. The numerical greedy bound supplies it
simultaneously on every leg of every term. -/
def ListBudget (micro : ℕ → Prop) [DecidablePred micro] (keep : Bool → Node n → Bool) (slots : ℕ) : Prop :=
  ∀ v : Tip n, ∀ d, (entries (micro := micro) keep d v).length ≤ slots

variable (budget : ListBudget micro keep slots)

def onBoard (t : Term n j) (fit : P.Fits t) (draw : NamedDecisions n) (E : ℕ) (v : Node n) : Prop :=
  (actualRepresentation P t fit keep (fun u d => budget u.val d)).Marked (fun u => draw.live u.val)
    (finalAt (slots := slots) P keep t fit draw E) v

/-- The root is evaluated using only its own term. -/
def termMark (draw : NamedDecisions n) (E : ℕ) (v : Node n) : Prop :=
  ∃ fit : P.Fits v.term, onBoard P keep budget v.term fit draw E v

theorem onBoard_mono {t : Term n i} {top : Term n j} {fit : P.Fits t} {bound : P.Fits top}
    (inside : pool t ⊆ pool top) {draw : NamedDecisions n} {E : ℕ} {v : Node n}
    (marked : onBoard P keep budget t fit draw E v) : onBoard P keep budget top bound draw E v := by
  let I := includeBoard (slots := slots) P fit bound keep inside
  refine ⟨marked.1,fun d => ?_⟩
  obtain ⟨⟨w,mem,z,hz,alive⟩,k,hk,key⟩ := marked.2 d
  refine ⟨⟨w,mem,I.emb z,hz,alive⟩,I.emb k,?_,key⟩
  exact I.finalOpen_mem (fun u => by simp only [previous,Finset.mem_filter,Finset.mem_univ,true_and]; rfl) hk

theorem mark_in_ancestor {top : Term n j} {fit : P.Fits top} {v : Node n} (member : Tip.real v ∈ pool top)
    {draw : NamedDecisions n} {E : ℕ} (marked : termMark P keep budget draw E v) :
    onBoard P keep budget top fit draw E v := by
  obtain ⟨small,root⟩ := marked
  exact onBoard_mono P keep budget (inside_subtree top member) root

/-- Weaken validity using only the genuine subterms of a path's root. -/
theorem path_on_subterms {t : Term n j} {dirs} {Q R : (s : ℕ) → Term n s → Prop}
    (path : Path Q t dirs) (imp : ∀ a : Node n, Tip.real a ∈ pool t → Q a.layer a.term → R a.layer a.term) :
    Path R t dirs := by
  induction path with
  | leaf j ok => exact .leaf _ (imp _ (root_mem_pool _) ok)
  | west ok _ ih =>
    exact .west (imp _ (root_mem_pool _) ok) (ih (fun v hv => imp v (Finset.mem_insert_of_mem (Finset.mem_union_left _ hv))))
  | east ok _ ih =>
    exact .east (imp _ (root_mem_pool _) ok) (ih (fun v hv => imp v (Finset.mem_insert_of_mem (Finset.mem_union_right _ hv))))

/-- The exact escape field with a single marking rule for all roots and
all subterms, including the endpoints of cropped paths. -/
theorem Boundaries.mark_escape {L : ℕ} {w : Block n L} (B : Boundaries w)
    (keep : Bool → Node n → Bool) (bound : ListBudget (Boundaries.micro w) keep slots)
    (draw : NamedDecisions n) (E : ℕ) {j : ℕ} (root : Term n j) (inside : w.contains j) (blank : w.blank j) :
    ∃ bad : Option (Fin L), bad ≠ some (w.child j) ∧ ∃ dirs, turns dirs ≤ L*(E+3)+1 ∧
      Path (fun i p => termMark B.panel keep bound draw E ⟨i,p⟩ → bad = some (w.child i)) (root.cut w.lower w.upper) dirs := by
  let tree := root.cut w.lower w.upper
  let fit := B.cut_fits root inside
  obtain ⟨bad,away,word,turn,path⟩ := B.escape_on_term root inside blank keep
    (fun u d => bound u.val d) (fun u => draw.live u.val) (previous draw tree) draw.direction E
  refine ⟨bad,away,word,turn,path_on_subterms path ?_⟩
  intro a ha ok mark
  exact ok (mark_in_ancestor B.panel keep bound (fit := fit) ha mark)

end HirschJournal.NativeStates.TermLegs
