import HirschJournal.TermLayers

/-!
# The finite board of an actual cropped term (Appendix A.5)

Basic moves are read from the actual tree and jump slots index the actual
retained lists. The rank uses subtree size. Thus walks in this board are
defined before taking any quotient by local names.
-/

noncomputable section
open Classical

namespace HirschJournal.NativeStates.TermLegs

open HirschJournal.Marking

variable {n j slots : ℕ} {micro : ℕ → Prop} [DecidablePred micro]

/-- Vertices of the compressed descendant graph of this term. -/
abbrev Vertices (t : Term n j) := {u // u ∈ pool t}

private def locate (t : Term n j) (v : Tip n) : Option (Vertices t) :=
  if h : v ∈ pool t then some ⟨v,h⟩ else none

private theorem located {t : Term n j} {v : Tip n} {w : Vertices t} :
    locate t v = some w ↔ v = w.val := by
  by_cases h : v ∈ pool t
  · simp [locate,h,Subtype.ext_iff]
  · have ne : v ≠ w.val := fun eq => h (eq ▸ w.property)
    simp [locate,h,ne]

private def edge (t : Term n j) (u : Vertices t) (d : Bool) :=
  (basicTip micro u.val d).bind (locate t)

private theorem edge_exact {t : Term n j} (u v : Vertices t) (d : Bool) :
    edge (micro := micro) t u d = some v ↔ basicTip micro u.val d = some v.val := by
  simp only [edge,Option.bind_eq_some_iff,located]
  constructor
  · rintro ⟨_,eq,rfl⟩; exact eq
  · intro h; exact ⟨_,h,rfl⟩

private theorem edge_map {t : Term n j} (u : Vertices t) (d : Bool) :
    (edge (micro := micro) t u d).map Subtype.val = basicTip micro u.val d := by
  cases e : basicTip micro u.val d with
  | none => simp [edge,e]
  | some v =>
    have mem : v ∈ pool t := by
      obtain ⟨tip,member⟩ := u
      cases tip with
      | shore j d => simp [basicTip] at e
      | real a => exact inside_subtree t member (basic_descends micro a d e).1
    simp [edge,e,locate,mem]

/-- Witness slot lists are empty at shores. -/
def entries (keep : Bool → Node n → Bool) (d : Bool) : Tip n → List (Node n)
  | .real a => witnesses micro keep d a
  | .shore _ _ => []

private def slot (t : Term n j) (keep : Bool → Node n → Bool)
    (u : Vertices t) (d : Bool) (k : Fin slots) :=
  ((entries (micro := micro) keep d u.val)[k.val]?).bind (fun a => locate t (.real a))

private theorem slot_exact {t : Term n j} {keep : Bool → Node n → Bool}
    {u v : Vertices t} {d : Bool} {k : Fin slots}
    (h : slot (micro := micro) t keep u d k = some v) :
    ∃ a b, u.val = Tip.real a ∧ v.val = Tip.real b ∧ b ∈ witnesses micro keep d a := by
  obtain ⟨b,hb,atv⟩ := Option.bind_eq_some_iff.mp h
  have member := List.mem_of_getElem? hb
  cases eq : u.val with
  | shore i f => simp [eq,entries] at member
  | real a => exact ⟨a,b,rfl,(located.mp atv).symm,by simpa [eq,entries] using member⟩

/-- Install all retained entries in a fixed number of slots. -/
def actualBoard (P : Panel micro) (t : Term n j) (fit : P.Fits t)
    (keep : Bool → Node n → Bool) (slots : ℕ) : Board (Vertices t) slots where
  layer u := P.levelTip u.val
  rank u := mass t - u.val.mass
  basic := edge (micro := micro) t
  candidate := slot (micro := micro) t keep
  east := by
    intro u v he
    have h := (edge_exact u v true).1 he
    cases eq : u.val with
    | shore j d => simp [eq,basicTip] at h
    | real a =>
      rw [eq] at h
      exact P.basic_layer (Panel.Fits.sub P fit (eq ▸ u.property)) true h
  west := by
    intro u v he
    have h := (edge_exact u v false).1 he
    cases eq : u.val with
    | shore j d => simp [eq,basicTip] at h
    | real a =>
      rw [eq] at h
      exact P.basic_layer (Panel.Fits.sub P fit (eq ▸ u.property)) false h
  basic_rank := by
    intro u d v he
    have h := (edge_exact u v d).1 he
    cases eq : u.val with
    | shore j f => simp [eq,basicTip] at h
    | real a =>
      rw [eq] at h
      have smaller := (basic_descends micro a d h).2
      have bounded := pool_below t u.property
      rw [eq] at bounded
      change mass a.term ≤ mass t at bounded
      change mass t - mass a.term < mass t - v.val.mass
      omega
  candidate_shape := by
    intro u d k v he
    obtain ⟨a,b,ha,hb,hbmem⟩ := slot_exact he
    have visited := (List.mem_filter.mp hbmem).1
    have ma : micro a.layer := by
      by_contra hm
      obtain ⟨i,t⟩ := a; cases t <;> simp_all [straight]
    have mb := Representation.visited_micro d a.term visited
    have fits := Panel.Fits.sub P fit (ha ▸ u.property)
    refine ⟨?_,?_,?_⟩
    · simpa [ha,Panel.levelTip] using (P.interior a.layer fits.root.1 fits.root.2).1 ma
    · simpa [ha,hb,Panel.levelTip] using (P.leg_layers d a.term fits).1 b visited
    · apply Option.map_injective Subtype.val_injective
      rw [edge_map,edge_map,ha,hb]
      simp [basicTip,ma,mb,(key_and_suffix micro d a.term b visited).1]
  candidate_rank := by
    intro u d k v he neq
    obtain ⟨a,b,ha,hb,hbmem⟩ := slot_exact he
    have ne : b ≠ a := fun h => neq (Subtype.ext (hb.trans ((congrArg Tip.real h).trans ha.symm)))
    have smaller := visited_descends micro d (List.mem_filter.mp hbmem).1 ne
    have bounded := pool_below t u.property
    rw [ha] at bounded ⊢
    rw [hb]
    change mass a.term ≤ mass t at bounded
    change mass t - mass a.term < mass t - mass b.term
    omega
  both_or_neither := by
    intro u
    have left := edge_map (micro := micro) u true
    have right := edge_map (micro := micro) u false
    have same (v : Tip n) : (basicTip micro v true).isSome ↔ (basicTip micro v false).isSome := by
      cases v with
      | shore j d => simp [basicTip]
      | real a =>
        by_cases hm : micro a.layer
        · simp [basicTip,hm]
        · obtain ⟨i,t⟩ := a; cases t <;> simp_all [basicTip,child]
    simpa [← left,← right] using same u.val

theorem actual_basic (P : Panel micro) (t : Term n j) (fit : P.Fits t)
    (keep : Bool → Node n → Bool) (u : Vertices t) (d : Bool) :
    ((actualBoard P t fit keep slots).basic u d).map Subtype.val = basicTip micro u.val d :=
  edge_map u d

theorem actual_slot (P : Panel micro) (t : Term n j) (fit : P.Fits t)
    (keep : Bool → Node n → Bool) (u : Vertices t) (d : Bool) (k : Fin slots) :
    ((actualBoard P t fit keep slots).candidate u d k).map Subtype.val =
      ((entries (micro := micro) keep d u.val)[k.val]?).map Tip.real := by
  change (slot t keep u d k).map Subtype.val = _
  unfold slot
  cases h : (entries (micro := micro) keep d u.val)[k.val]? with
  | none => rfl
  | some b =>
    have member := List.mem_of_getElem? h
    have inside : Tip.real b ∈ pool t := by
      cases src : u.val with
      | shore j f => simp [src,entries] at member
      | real a =>
        have w : b ∈ witnesses micro keep d a := by simpa [src,entries] using member
        exact inside_subtree t (src ▸ u.property) (visited_mem_pool micro d a.term (List.mem_filter.mp w).1)
    simp [locate,inside]

/-- The contracted graph realizes exactly its prescribed basic and candidate
moves whenever the common slot budget accommodates the witness lists. -/
def actualRepresentation (P : Panel micro) (t : Term n j) (fit : P.Fits t)
    (keep : Bool → Node n → Bool)
    (bound : ∀ u : Vertices t, ∀ d, (entries (micro := micro) keep d u.val).length ≤ slots) :
    Representation micro (actualBoard P t fit keep slots) keep where
  display := Subtype.val
  faithful := Subtype.val_injective
  basic := edge_map
  candidates := by
    intro u d v
    constructor
    · rintro ⟨k,hk⟩; exact slot_exact hk
    · rintro ⟨a,b,ha,hb,member⟩
      have mem : b ∈ entries (micro := micro) keep d u.val := by simpa [ha,entries] using member
      obtain ⟨i,hi,elem⟩ := List.mem_iff_getElem.mp mem
      let k : Fin slots := ⟨i,hi.trans_le (bound u d)⟩
      refine ⟨k,?_⟩
      change ((entries (micro := micro) keep d u.val)[i]?).bind _ = _
      rw [List.getElem?_eq_getElem hi,elem,Option.bind_some]
      exact located.mpr hb.symm

end HirschJournal.NativeStates.TermLegs
