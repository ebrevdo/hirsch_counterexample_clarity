import HirschJournal.TermPredictions

/-!
# Agreement of physical survival with the completed experiment (Appendix A.5)

At every merger a middle vertex and its selected shore key are in the same
site. The new retention test is therefore the query read at that shore.
Along the physical tree the key is either a strict descendant or a
temporary leaf. All witness data used there were available before the
current vertex was processed.
-/

noncomputable section
open Classical

namespace HirschJournal.NativeStates.TermLegs

open HirschJournal.Marking Board
open HirschJournal.AppendixA2

variable {n L slots cap h : ℕ} {w : Block n L} (B : Boundaries w) (S : GateSettings h)

theorem Boundaries.survival_succ (x : Structural L slots cap h) (a : Node n)
    (keep : Bool → Node n → Bool) (i : ℕ) (hi : i+1<h) :
    B.survivalThrough S x a keep (i+1) hi ↔
      B.survivalThrough S x a keep i (by omega) ∧
        B.readTip keep x.depth (S.room (sites:=L) (i+1))
          (fun T u => S.keyQuery table_bound x.bits T i hi u)
          (straight (Boundaries.micro w) (!(GateSettings.direction x.bits i (by omega))) a.term).key := by
  constructor
  · rintro ⟨mid,all⟩
    exact ⟨⟨mid,fun k hk => all k (by omega)⟩,all i (by omega)⟩
  · rintro ⟨⟨mid,before⟩,now⟩
    refine ⟨mid,fun k hk => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with earlier|rfl
    · exact before k earlier
    · exact now

/-- All partial-table queries at this node agree with the actual board.
A table realizing its observed slots therefore computes its survival. -/
theorem Boundaries.survival_agrees (x : Structural L slots cap h) {j : ℕ} (top : Term n j)
    (fit : B.panel.Fits top) (full earlier : Bool → Node n → Bool) (a : Node n) (v : Vertices top)
    (src : v.val = Tip.real a)
    (previous : ∀ dir b, mass b.term < mass a.term → full dir b = earlier dir b)
    (i : ℕ) (hi : i<h) (T : AtLayer (@tableLayer L slots cap) slots)
    (observed : (actualBoard B.panel top fit full slots).Realizes
      ((actualBoard B.panel top fit full slots).tag cap (actual_layers B top fit full) x.depth) v (1+S.room (sites:=L) i) T) :
    B.survivalThrough S x a earlier i hi ↔
      (S.frame table_bound x.bits T i hi).live ((actualBoard B.panel top fit full slots).tag cap
        (actual_layers B top fit full) x.depth v) := by
  let G := actualBoard B.panel top fit full slots
  let layers := actual_layers (slots:=slots) B top fit full
  let name := G.tag cap layers x.depth
  have layer (u : Vertices top) : T.board.layer (name u) = G.layer u := tag_layer G layers x.depth u
  have inside := fit _ (src ▸ v.property)
  have mid : Boundaries.micro w a.layer ↔ T.board.interior (name v) := by
    unfold Board.interior
    rw [layer]
    change _ ↔ B.panel.levelTip v.val % 3 = 1
    rw [src]; exact B.level_interior inside
  induction i with
  | zero =>
    change (Boundaries.micro w a.layer ∧ _) ↔ T.board.interior (name v)
    exact ⟨fun e => mid.mp e.1,fun e => ⟨mid.mpr e,fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩⟩
  | succ i ih =>
    let ok : i<h := by omega
    have prior := ih ok (Realizes.shrink G name observed (by have := GateSettings_room_mono (L:=L) S i (i+1) (by omega); omega))
    rw [B.survival_succ]
    by_cases isMicro : Boundaries.micro w a.layer
    · let dir := !(GateSettings.direction x.bits i ok)
      let key := (straight (Boundaries.micro w) dir a.term).key
      have raw : basicTip (Boundaries.micro w) (.real a) dir = some key := by simp [basicTip,isMicro,key]
      obtain ⟨member,smaller⟩ := basic_descends _ a dir raw
      let z : Vertices top := ⟨key,inside_subtree top (src ▸ v.property) member⟩
      have physical : G.basic v dir = some z := by
        apply Option.map_injective (f:=Subtype.val) Subtype.val_injective
        rw [actual_basic,src]; exact raw
      have near : G.Near G 1 v z := .step (s:=.inl dir) (Or.inl physical) (.here _ _)
      have named : T.board.basic (name v) dir = some (name z) := by
        have e := observed _ (.here _ _) (.inl dir)
        change T.board.basic (name v) dir = (G.basic v dir).map name at e
        rw [e,physical]; rfl
      have own : T.board.site (name v) = T.board.site (name z) := by
        have shape := mid.mp isMicro
        change T.board.layer (name v) % 3 = 1 at shape
        change T.board.layer (name v) / 3 = T.board.layer (name z) / 3
        cases dd : dir with
        | false => have e := T.board.west (dd ▸ named); omega
        | true => have e := T.board.east (dd ▸ named); omega
      have keys := B.readTip_agrees earlier x.depth (fun T u => S.keyQuery table_bound x.bits T i hi u)
        (fun A C u => S.keyQuery_local table_bound x.bits A C i hi u) fit full z
        (fun b eq d c mem => previous d c (by
          have strict : mass b.term < mass a.term := by change z.val.mass < _ at smaller; simpa only [eq,Tip.mass] using smaller
          exact lt_of_le_of_lt (pool_below b.term mem) strict)) T
        (Realizes.from_near G name observed near le_rfl)
      exact (and_congr prior keys).trans (S.live_succ table_bound x.bits T i hi (name v) (name z) named own).symm
    · have dead : ¬ (S.frame table_bound x.bits T i ok).live (name v) := fun l => isMicro (prior.mpr l).1
      constructor
      · exact fun z => (isMicro z.1.1).elim
      · intro live
        apply False.elim
        apply dead
        exact T.board.advance_live_subset table_bound _ _ _ _ _ _ _ _ _ _ _ _ _ live

end HirschJournal.NativeStates.TermLegs
