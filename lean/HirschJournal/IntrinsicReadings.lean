import HirschJournal.GoodInterpretation
import HirschJournal.SubtermMark

/-!
# Reading a key in its own subtree (Appendix A.5)

A genuine key is read in the board of its own subterm. A temporary shore
has no outgoing slots, so its complete rooted board has one vertex.
Embedding either board in a larger term preserves every finite name.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking.Board

variable {V W U : Type} {slots sites cap : ℕ} {G : Board V slots} {H : Board W slots}

/-- First enumerate the finite names, then the two possible temporary leaves. -/
instance tableFintype (sites slots cap : ℕ) : Fintype (Table sites slots cap) := by
  letI : Fintype (HirschJournal.FiniteNames.KeyName sites (TestSlot slots) cap) := inferInstance
  exact instFintypeSum _ _

/-- All finite descriptions attached to a vertex survive an inclusion. -/
theorem Inclusion.tag [Fintype V] [Fintype W] (I : Inclusion G H)
    (small : ∀ u, G.layer u < 3*sites) (large : ∀ v, H.layer v < 3*sites) (d : Fin (4*cap)) (u : V) :
    H.tag cap large d (I.emb u) = G.tag cap small d u := by
  have labels (z : V) : H.boundedLabel sites cap large (I.emb z) = G.boundedLabel sites cap small z := by
    apply Prod.ext (Fin.ext (I.layer z))
    change (H.boardLabel cap (I.emb z)).2 = (G.boardLabel cap z).2
    rw [I.boardLabel]
  unfold Board.tag
  rw [HirschJournal.FiniteNames.describe_inclusion I.emb _ _ I.testSlot _ _ labels]

theorem Inclusion.near (I : Inclusion G H) {r : ℕ} {u v : V} (near : G.Near G r u v) :
    H.Near H r (I.emb u) (I.emb v) := by
  induction near with
  | here => exact .here _ _
  | @step _ a b _ s e _ ih =>
    exact .step (s:=s) (Or.inl (by rw [I.testSlot,e.elim id id]; rfl)) ih

/-- A table realizing the larger board also realizes the complete rooted
observations in any included subgraph. -/
theorem Inclusion.realizes (I : Inclusion G H) {level : U → ℕ} {g : V → U} {f : W → U}
    (tags : ∀ v, f (I.emb v) = g v) {r : ℕ} {v : V} {T : AtLayer level slots}
    (observed : H.Realizes f (I.emb v) r T) : G.Realizes g v r T := by
  intro z near s
  rw [← tags,observed _ (I.near near),I.testSlot,Option.map_map]
  exact congrArg (fun k => (G.testSlot z s).map k) (funext tags)

/-- A virtual shore is an isolated vertex at its physical layer. -/
def singleton (slots level : ℕ) : Board Unit slots where
  layer _ := level
  rank _ := 0
  basic _ _ := none
  candidate _ _ _ := none
  east := by simp
  west := by simp
  basic_rank := by simp
  candidate_shape := by simp
  candidate_rank := by simp
  both_or_neither := by simp

end HirschJournal.Marking.Board

namespace HirschJournal.NativeStates.TermLegs

open HirschJournal.Marking

variable {n i j slots : ℕ} {micro : ℕ → Prop} [DecidablePred micro]

/-- Different witness tables give the same rooted slots when all the
retention decisions on the smaller term agree. -/
def includeAgreed (P : Panel micro) {t : Term n i} {top : Term n j} (small : P.Fits t) (large : P.Fits top)
    (k₁ k₂ : Bool → Node n → Bool) (inside : pool t ⊆ pool top)
    (agree : ∀ d a, Tip.real a ∈ pool t → k₂ d a = k₁ d a) :
    Board.Inclusion (actualBoard P t small k₁ slots) (actualBoard P top large k₂ slots) where
  emb := includeTip inside
  layer _ := rfl
  basic u d := by
    apply Option.map_injective (f := Subtype.val) Subtype.val_injective
    rw [actual_basic,Option.map_map]
    exact (actual_basic P t small k₁ u d).symm
  slot u d idx := by
    apply Option.map_injective (f := Subtype.val) Subtype.val_injective
    rw [actual_slot,Option.map_map]
    change ((entries k₂ d u.val)[idx.val]?).map Tip.real = ((actualBoard P t small k₁ slots).candidate u d idx).map Subtype.val
    rw [actual_slot]
    suffices e : entries (micro:=micro) k₂ d u.val = entries (micro:=micro) k₁ d u.val by rw [e]
    cases src : u.val with
    | shore j f => rfl
    | real a =>
      apply List.filter_congr
      intro b mem
      exact agree d b (inside_subtree t (src ▸ u.property) (visited_mem_pool micro d a.term mem))

/-- Embed the singleton shore in any term in which it occurs. -/
def includeShore (P : Panel micro) {top : Term n j} (large : P.Fits top)
    (keep : Bool → Node n → Bool) (a : ℕ) (d : Bool) (inside : Tip.shore a d ∈ pool top) :
    Board.Inclusion (Board.singleton slots (P.levelTip (.shore a d : Tip n))) (actualBoard P top large keep slots) where
  emb := ⟨fun _ => ⟨.shore a d,inside⟩,fun _ _ _ => Subsingleton.elim _ _⟩
  layer _ := rfl
  basic u f := by
    apply Option.map_injective (f := Subtype.val) Subtype.val_injective
    rw [actual_basic]; rfl
  slot u f k := by
    apply Option.map_injective (f := Subtype.val) Subtype.val_injective
    rw [actual_slot]; rfl

end HirschJournal.NativeStates.TermLegs
