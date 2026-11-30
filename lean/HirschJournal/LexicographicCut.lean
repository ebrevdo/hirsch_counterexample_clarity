import HirschJournal.RedirectedWords
import HirschJournal.TerminalSwitch

/-!
# A heavy-cut choice determined by the inspected slots (Appendix A.4)

For each chargeable key record its first redirected word, using the fixed
slot order. The sorted list of these words identifies the cut. Minimizing
this list gives the same choice under any identification preserving the
tested words and their endpoints.
-/

noncomputable section
open Classical
open HirschJournal.FiniteNames

namespace HirschJournal.Marking.Board

variable {V : Type} [Fintype V] {slots : ℕ} (G : Board V slots)

/-- An exhaustive bound on all redirected words. Every test charges at
most `b+3` moves for each site. -/
def wordBound (b : ℕ) := (Finset.univ.image G.site).card*(b+3)

def wordCodes (area : Set ℕ) (live : V → Prop) (b : ℕ) (x g : V) : Finset (List ℕ) :=
  (((roomWords (Slot := TestSlot slots) (G.wordBound b)).filter
    (G.Redirects area live b x g)).image (List.map slotNumber))

theorem mem_wordCodes {area : Set ℕ} {live : V → Prop} {b : ℕ} {x g : V} {code : List ℕ} :
    code ∈ G.wordCodes area live b x g ↔
      ∃ ws, G.Redirects area live b x g ws ∧ ws.map slotNumber = code := by
  constructor
  · intro h
    obtain ⟨ws,hw,e⟩ := Finset.mem_image.mp h
    exact ⟨ws,(Finset.mem_filter.mp hw).2,e⟩
  · rintro ⟨ws,h,e⟩
    refine Finset.mem_image.mpr ⟨ws,Finset.mem_filter.mpr ⟨mem_roomWords.mpr ?_,h⟩,e⟩
    exact G.redirects_length h _ (fun u => Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩)

def keyWord (area : Set ℕ) (live : V → Prop) (b : ℕ) (x g : V) : List ℕ :=
  let codes := G.wordCodes area live b x g
  if h : codes.Nonempty then codes.min' h else []

theorem keyWord_mem {area : Set ℕ} {live : V → Prop} {b : ℕ} {x g : V}
    (hit : ∃ ms, G.WestTest area b x ms ∧ g ∈ G.charges live ms) :
    G.keyWord area live b x g ∈ G.wordCodes area live b x g := by
  obtain ⟨ms,t,c⟩ := hit
  obtain ⟨ws,h⟩ := G.redirects_of_charge t c
  have existsCode : (G.wordCodes area live b x g).Nonempty := ⟨_,G.mem_wordCodes.mpr ⟨ws,h,rfl⟩⟩
  simpa [keyWord,existsCode] using (G.wordCodes area live b x g).min'_mem existsCode

theorem key_of_code {area : Set ℕ} {live : V → Prop} {b : ℕ} {x g k : V}
    {code : List ℕ} (first : code ∈ G.wordCodes area live b x g)
    (second : code ∈ G.wordCodes area live b x k) : g = k := by
  obtain ⟨w,hw,ew⟩ := G.mem_wordCodes.mp first
  obtain ⟨v,hv,ev⟩ := G.mem_wordCodes.mp second
  have eq := (List.map_injective_iff.mpr (@slotNumber_injective slots)) (ew.trans ev.symm)
  subst v
  exact Option.some.inj ((G.redirects_endpoint hw).symm.trans (G.redirects_endpoint hv))

/-- Compare cuts by sorting the first word of each member. -/
def cutSignature (area : Set ℕ) (live : V → Prop) (b : ℕ) (u : V) (S : Finset V) : List (List ℕ) :=
  (S.image (G.keyWord area live b ((G.terminal area u).getD u))).sort (· ≤ ·)

theorem signature_distinguishes {area : Set ℕ} {live : V → Prop} {b longer K : ℕ} {u : V}
    (A B : G.Chosen area live b longer K u)
    (same : G.cutSignature area live b u A.keys = G.cutSignature area live b u B.keys) :
    A.keys = B.keys := by
  obtain ⟨x,ex,fromA⟩ := A.fromTerminal
  obtain ⟨y,ey,fromB⟩ := B.fromTerminal
  have eq : y = x := Option.some.inj (ey.symm.trans ex)
  subst y
  have eqImages := congrArg List.toFinset same
  simp only [cutSignature,ex,Option.getD_some,Finset.sort_toFinset] at eqImages
  have subset {P Q : Finset V} (hi : P.image (G.keyWord area live b x) = Q.image (G.keyWord area live b x))
      (p : ∀ g ∈ P, ∃ ms, G.WestTest area b x ms ∧ g ∈ G.charges live ms)
      (q : ∀ g ∈ Q, ∃ ms, G.WestTest area b x ms ∧ g ∈ G.charges live ms) : P ⊆ Q := by
    intro g hg
    have member := Finset.mem_image_of_mem (G.keyWord area live b x) hg
    rw [hi] at member
    obtain ⟨k,hk,hw⟩ := Finset.mem_image.mp member
    have eq : k = g := G.key_of_code (G.keyWord_mem (q k hk)) (hw ▸ G.keyWord_mem (p g hg))
    exact eq ▸ hk
  exact Finset.Subset.antisymm (subset eqImages fromA fromB) (subset eqImages.symm fromB fromA)

/-- A selector for the rank-independent heavy plan. Any apparent choice
between minimizing certificates has the same keys by the preceding lemma. -/
private def minimizingCut (G : Board V slots) (area : Set ℕ) (live : V → Prop) (b longer K : ℕ)
    (u : V) (family : Finset (Finset V))
    (existsCut : ∃ A : G.Chosen area live b longer K u, A.keys ∈ family) :
    {A : G.Chosen area live b longer K u // A.keys ∈ family ∧
      ∀ B : G.Chosen area live b longer K u, B.keys ∈ family →
        G.cutSignature area live b u A.keys ≤ G.cutSignature area live b u B.keys} := by
  let admissible := family.filter (fun S => ∃ A : G.Chosen area live b longer K u, A.keys = S)
  have inhabited : admissible.Nonempty := by
    obtain ⟨D,h⟩ := existsCut
    exact ⟨_,Finset.mem_filter.mpr ⟨h,D,rfl⟩⟩
  let smallest := admissible.exists_min_image (G.cutSignature area live b u) inhabited
  have mem := Finset.mem_filter.mp smallest.choose_spec.1
  refine ⟨mem.2.choose,mem.2.choose_spec.symm ▸ mem.1,?_⟩
  intro B hB
  rw [mem.2.choose_spec]
  exact smallest.choose_spec.2 B.keys (Finset.mem_filter.mpr ⟨hB,B,rfl⟩)

/-- The heavy plan breaks ties using only the sorted redirected words. -/
def lexCutSelector (G : Board V slots) (area : Set ℕ) (live : V → Prop) (b longer K : ℕ)
    (u : V) (family : Finset (Finset V))
    (existsCut : ∃ A : G.Chosen area live b longer K u, A.keys ∈ family) :
    {A : G.Chosen area live b longer K u // A.keys ∈ family} :=
  let answer := minimizingCut G area live b longer K u family existsCut
  ⟨answer.val,answer.property.1⟩

theorem lexCut_le {area : Set ℕ} {live : V → Prop} {b longer K : ℕ} {u : V}
    {family : Finset (Finset V)} (existsCut : ∃ A : G.Chosen area live b longer K u, A.keys ∈ family)
    (B : G.Chosen area live b longer K u) (hb : B.keys ∈ family) :
    G.cutSignature area live b u (lexCutSelector G area live b longer K u family existsCut).val.keys ≤
      G.cutSignature area live b u B.keys :=
  (minimizingCut G area live b longer K u family existsCut).property.2 B hb

end HirschJournal.Marking.Board
