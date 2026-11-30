import HirschJournal.FinalKeys

/-!
# Final tests under inclusion of a descendant graph (Appendix A.5)

When the slots at every old vertex are unchanged, an escaping test stays
valid inside a larger term. Its charges are the same old keys. This lets
one assign a mark to the subterm itself, independently of the ambient term
in whose path it is later encountered.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking.Board

variable {V W : Type} {slots : ℕ} (G : Board V slots) (H : Board W slots)

/-- The old board contains every successor of every one of its vertices. -/
structure Inclusion where
  emb : V ↪ W
  layer : ∀ u, H.layer (emb u) = G.layer u
  basic : ∀ u d, H.basic (emb u) d = (G.basic u d).map emb
  slot : ∀ u d k, H.candidate (emb u) d k = (G.candidate u d k).map emb

namespace Inclusion

variable {G H} (I : Inclusion G H)

def step (m : Step V) : Step W := ⟨I.emb m.source,m.direction,I.emb m.destination⟩

theorem flag {live : W → Prop} {u d} :
    H.flagged live (I.emb u) d ↔ G.flagged (live ∘ I.emb) u d := by
  constructor
  · rintro ⟨k,w,hw,hl⟩
    rw [I.slot] at hw
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hw
    exact ⟨k,v,hv,hl⟩
  · rintro ⟨k,v,hv,hl⟩
    exact ⟨k,I.emb v,by rw [I.slot,hv]; rfl,hl⟩

theorem charge (live : W → Prop) (m : Step V) :
    H.charge live (I.step m) = (G.charge (live ∘ I.emb) m).map I.emb := by
  unfold Board.charge step
  rw [I.flag,I.basic]
  split <;> rfl

theorem charges (live : W → Prop) (ms : List (Step V)) :
    H.charges live (ms.map I.step) = (G.charges (live ∘ I.emb) ms).map I.emb := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [Board.charges,List.map_cons,List.filterMap_cons,I.charge] at ih ⊢
    cases h : G.charge (live ∘ I.emb) m <;> simp [ih]

theorem cost (s : ℕ) (ms : List (Step V)) : H.cost s (ms.map I.step) = G.cost s ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    by_cases same : G.site m.source = s <;> simp_all [Board.cost,step,site,I.layer]

theorem valid {m : Step V} (ok : G.valid m) : H.valid (I.step m) := by
  rcases ok with e|⟨ne,k,h⟩
  · exact Or.inl (by simp [step,I.basic,e])
  · exact Or.inr ⟨fun eq => ne (I.emb.injective eq),k,by simp [step,I.slot,h]⟩

theorem walk {area : Set ℕ} {u v : V} {ms} (path : G.Walk area u ms v) :
    H.Walk area (I.emb u) (ms.map I.step) (I.emb v) := by
  induction path with
  | stop => exact .stop _
  | next inside ok _ ih =>
    exact .next (m := I.step _) (by simpa [step,site,I.layer] using inside) (I.valid ok) ih

theorem spine {area : Set ℕ} {u v : V} {d ms} (path : G.Spine area d u ms v) :
    H.Spine area d (I.emb u) (ms.map I.step) (I.emb v) := by
  induction path with
  | stop => exact .stop _
  | next inside dir basic _ ih =>
    exact .next (m := I.step _) (by simpa [step,site,I.layer] using inside) dir
      (by simp [step,I.basic,basic]) ih

theorem directional {area : Set ℕ} {u : V} {d b ms} (test : G.DirectionalTest area d b u ms) :
    H.DirectionalTest area d b (I.emb u) (ms.map I.step) := by
  obtain ⟨v,z,pre,paid,rfl,sp,walk,terminal,budget⟩ := test
  refine ⟨I.emb v,I.emb z,pre.map I.step,paid.map I.step,List.map_append, I.spine sp,I.walk walk,?_,?_⟩
  · simpa [Ends,site,leaf,shore,I.layer,I.basic] using terminal
  · simpa only [I.cost] using budget

/-- A key that passes its actual final test still passes when that
descendant graph is included in a larger term with the same raw draws. -/
theorem finalOpen_mem {live : W → Prop} {small : Finset V} {large : Finset W}
    (old : ∀ v, v ∈ small ↔ I.emb v ∈ large) {area : Set ℕ} {d b} {u : V}
    (opened : u ∈ G.finalOpen area (live ∘ I.emb) small d b) :
    I.emb u ∈ H.finalOpen area live large d b := by
  have parts := Finset.mem_filter.mp opened
  refine Finset.mem_filter.mpr ⟨(old u).1 parts.1,fun covered => parts.2 ?_⟩
  intro path test
  obtain ⟨w,charged,hit⟩ := covered _ (I.directional test)
  rw [I.charges] at charged
  obtain ⟨v,found,rfl⟩ := List.mem_map.mp charged
  obtain ⟨raw,siteDiff⟩ := Finset.mem_filter.mp hit
  exact ⟨v,found,Finset.mem_filter.mpr ⟨(old v).2 raw,by simpa [site,I.layer] using siteDiff⟩⟩

end Inclusion
end HirschJournal.Marking.Board
