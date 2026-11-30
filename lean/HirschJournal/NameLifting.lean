import HirschJournal.FiniteNames
import Mathlib.Data.List.OfFn

/-!
# Appendix A.5. Identifying the occurrences of the two root tests

The inspected occurrences are the complete bounded unfolding of strict slots.
A quotient slot is given by an exposed occurrence, and stable depth names
make it agree with every occurrence at which the slot can be inspected.
-/

noncomputable section
open Classical

namespace HirschJournal.FiniteNames

variable {V Slot Label : Type}

/-- Absent and self entries both stop an actual word. -/
def strictSlot (step : V → Slot → Option V) (u : V) (a : Slot) : Option V :=
  (step u a).filter (fun v => decide (v ≠ u))

@[simp] theorem strictSlot_some (step : V → Slot → Option V) {u v : V} {a : Slot} :
    strictSlot step u a = some v ↔ step u a = some v ∧ v ≠ u := by
  unfold strictSlot
  cases h : step u a with
  | none => simp
  | some w => by_cases he : w = u <;> simp_all

/-- The actual descendant reached by a tested slot word, when it exists. -/
def follow (step : V → Slot → Option V) : List Slot → V → Option V
  | [], u => some u
  | a::w, u => (strictSlot step u a).bind (follow step w)

@[simp] theorem follow_append (step : V → Slot → Option V) (before after : List Slot) (u : V) :
    follow step (before ++ after) u = (follow step before u).bind (follow step after) := by
  induction before generalizing u with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.cons_append,follow]
    cases he : strictSlot step u a with
    | none => rfl
    | some v => exact ih v

variable [Fintype Slot]

/-- All slot words of length at most the inspection radius. -/
def roomWords : ℕ → Finset (List Slot)
  | 0 => {[]}
  | r+1 => insert [] ((Finset.univ.product (roomWords r)).image (fun p => p.1 :: p.2))

@[simp] theorem mem_roomWords {w : List Slot} {r : ℕ} : w ∈ roomWords r ↔ w.length ≤ r := by
  induction r generalizing w with
  | zero => simp [roomWords]
  | succ r ih =>
    cases w with
    | nil => simp [roomWords]
    | cons a w => simp [roomWords,ih]

/-- Exactly the occurrences seen before any draws, keeping distinct words
which reach the same actual vertex. -/
def inspected (step : V → Slot → Option V) (root : V) (radius : ℕ) : Finset (List Slot) :=
  roomWords radius |>.filter (fun w => (follow step w root).isSome)

abbrev Occurrence (step : V → Slot → Option V) (root : V) (radius : ℕ) :=
  ↥(inspected step root radius)

variable {step : V → Slot → Option V} {root : V} {radius : ℕ}

/-- The vertex specified by the actual slot word of the occurrence. -/
def Occurrence.vertex (p : Occurrence step root radius) : V :=
  (follow step p.val root).get (Finset.mem_filter.mp p.prop).2

@[simp] theorem Occurrence.follow_vertex (p : Occurrence step root radius) :
    follow step p.val root = some p.vertex :=
  (Option.some_get (Finset.mem_filter.mp p.prop).2).symm

theorem Occurrence.within (p : Occurrence step root radius) : p.val.length ≤ radius :=
  mem_roomWords.mp (Finset.mem_filter.mp p.prop).1

/-- The root is present even at inspection radius zero. -/
def rootOccurrence : Occurrence step root radius :=
  ⟨[],Finset.mem_filter.mpr ⟨mem_roomWords.mpr (Nat.zero_le _),rfl⟩⟩

@[simp] theorem root_vertex : (rootOccurrence (step:=step) (root:=root) (radius:=radius)).vertex = root := rfl

/-- A strict slot from an occurrence that has room for another step exposes
the exact resulting vertex at the extended word. -/
theorem Occurrence.expose {p : Occurrence step root radius} {a : Slot} {v : V}
    (room : p.val.length < radius) (strict : strictSlot step p.vertex a = some v) :
    ∃ q : Occurrence step root radius, q.val = p.val ++ [a] ∧ q.vertex = v := by
  have seen : follow step (p.val ++ [a]) root = some v := by
    simp [follow_append,p.follow_vertex,follow,strict]
  have bound : (p.val ++ [a]).length ≤ radius := by simp; omega
  let q : Occurrence step root radius := ⟨p.val ++ [a],Finset.mem_filter.mpr
    ⟨mem_roomWords.mpr bound,by simp [seen]⟩⟩
  exact ⟨q,rfl,Option.some.inj (q.follow_vertex.symm.trans seen)⟩

/-- An exposed edge keeps its witness occurrence. -/
def Exposed (p : Occurrence step root radius) (a : Slot) (q : Occurrence step root radius) : Prop :=
  q.val = p.val ++ [a] ∧ strictSlot step p.vertex a = some q.vertex

def nameAt (label : V → Label) (d : ℕ) (p : Occurrence step root radius) : Name Label Slot d :=
  describe label step d p.vertex

/-- The good-depth condition on the fixed occurrence set. -/
def GoodDepth (label : V → Label) (d : ℕ) : Prop :=
  ∀ p q : Occurrence step root radius, nameAt label d p = nameAt label d q →
    nameAt label (d+1) p = nameAt label (d+1) q

/-- A quotient edge exists exactly when it is recorded at an occurrence. -/
def NamedEdge (label : V → Label) (d : ℕ) (c : Name Label Slot d) (a : Slot) (e : Name Label Slot d) : Prop :=
  ∃ p q : Occurrence step root radius,
    Exposed p a q ∧ nameAt label d p = c ∧ nameAt label d q = e

/-- Appendix A.5. The exposed graph agrees with an actual slot at any
representative whose inspection has room for that slot. -/
theorem namedEdge_iff (label : V → Label) (d : ℕ) (good : GoodDepth (step:=step) (root:=root) (radius:=radius) label d)
    {p : Occurrence step root radius} (room : p.val.length < radius) (a : Slot) (e : Name Label Slot d) :
    NamedEdge (step:=step) (root:=root) (radius:=radius) label d (nameAt label d p) a e ↔
      ∃ q : Occurrence step root radius, Exposed p a q ∧ nameAt label d q = e := by
  constructor
  · rintro ⟨x,y,⟨_,xy⟩,same,target⟩
    obtain ⟨actual,strict⟩ := (strictSlot_some step).mp xy
    obtain ⟨v,hv,ne,eq⟩ := slot_consistency label step d a (good x p same) actual strict
    have hv' := (strictSlot_some step).mpr ⟨hv,ne⟩
    obtain ⟨q,hq,hvertex⟩ := p.expose room hv'
    exact ⟨q,⟨hq,hvertex ▸ hv'⟩,(congrArg (describe label step d) hvertex).trans (eq.symm.trans target)⟩
  · rintro ⟨q,hq,he⟩
    exact ⟨p,q,hq,rfl,he⟩

/-- When a representative exposes a strict slot, the name reached in that
slot is unique throughout the whole class. -/
theorem namedEdge_functional (label : V → Label) (d : ℕ)
    (good : GoodDepth (step:=step) (root:=root) (radius:=radius) label d) {c e f : Name Label Slot d} {a : Slot}
    (he : NamedEdge (step:=step) (root:=root) (radius:=radius) label d c a e)
    (hf : NamedEdge (step:=step) (root:=root) (radius:=radius) label d c a f) : e = f := by
  obtain ⟨p,q,edge,hp,hq⟩ := he
  have room : p.val.length < radius := by have h := q.within; rw [edge.1] at h; simp at h; omega
  obtain ⟨r,hr,hName⟩ := (namedEdge_iff label d good room a f).mp (hp.symm ▸ hf)
  have same : q.vertex = r.vertex := Option.some.inj (edge.2.symm.trans hr.2)
  exact hq.symm.trans ((congrArg (describe label step d) same).trans hName)

/-- A walk records both its slots and the target name of every step. The
same type of trace can be read in the occurrence graph or its quotient. -/
inductive Trace {X C : Type} (edge : X → Slot → X → Prop) (name : X → C) :
    X → List (Slot × C) → Prop
  | stop (u) : Trace edge name u []
  | next {u v a c rest} : edge u a v → name v = c → Trace edge name v rest →
      Trace edge name u ((a,c)::rest)

/-- Appendix A.5. Exact preservation of tested named traces in both
directions, up to the chosen inspection radius. -/
theorem tested_trace_iff (label : V → Label) (d : ℕ)
    (good : GoodDepth (step:=step) (root:=root) (radius:=radius) label d)
    (p : Occurrence step root radius) (trace : List (Slot × Name Label Slot d))
    (room : p.val.length + trace.length ≤ radius) :
    Trace (NamedEdge (step:=step) (root:=root) (radius:=radius) label d) id (nameAt label d p) trace ↔
      Trace Exposed (nameAt label d) p trace := by
  induction trace generalizing p with
  | nil => exact ⟨fun _ => .stop _,fun _ => .stop _⟩
  | cons pair rest ih =>
    obtain ⟨a,c⟩ := pair
    have room' : p.val.length < radius := by simp at room; omega
    constructor
    · intro h
      cases h with
      | next edge eq tail =>
        change _ = c at eq
        subst c
        obtain ⟨q,hq,he⟩ := (namedEdge_iff label d good room' _ _).mp edge
        have hr : q.val.length + rest.length ≤ radius := by
          rw [hq.1,List.length_append]
          simp at room ⊢
          omega
        exact .next hq he ((ih q hr).mp (he.symm ▸ tail))
    · intro h
      cases h with
      | @next _ q _ _ _ edge eq tail =>
        have hr : q.val.length + rest.length ≤ radius := by
          rw [edge.1,List.length_append]
          simp at room ⊢
          omega
        exact .next ⟨p,q,edge,rfl,rfl⟩ eq ((ih q hr).mpr tail)

/-- Append finite cycle residues to the ordinary local vertex data. -/
def cycleLabel (label : V → Label) (n : ℕ) (rank : V → ℕ)
    (step : V → Slot → Option V)
    (down : ∀ x a y, step x a = some y → y ≠ x → rank y < rank x)
    (v : V) : Label × (↥(roomWords (Slot:=Slot) n) → ZMod (n+1)) :=
  (label v,fun w => periodicLength rank step down w.val v)

def firstField {A : Type} (d : ℕ) : Name A Slot d → A :=
  match d with
  | 0 => Prod.fst
  | _+1 => Prod.fst

omit [Fintype Slot] in
@[simp] theorem firstField_name {A : Type} (label : V → A) (d : ℕ) (v : V) :
    firstField d (describe label step d v) = label v := by
  cases d <;> rfl

private def cycleWord {k : ℕ} (a : Fin (k+1) → Slot) (i : Fin (k+1)) : List Slot :=
  List.ofFn (fun j => a (i+j))

omit [Fintype Slot] in
private theorem cycleWord_rotate {k : ℕ} (a : Fin (k+1) → Slot) (i : Fin (k+1)) :
    ∃ tail, cycleWord a i = a i :: tail ∧ cycleWord a (i+1) = tail ++ [a i] := by
  let tail := List.ofFn (fun j : Fin k => a (i+j.succ))
  refine ⟨tail, ?_, ?_⟩
  · simp only [cycleWord,List.ofFn_succ,add_zero,tail]
  · have final : (Fin.last k : Fin (k+1)) + 1 = 0 := by
      refine Fin.ext ?_
      rw [Fin.val_add,Fin.val_last,Fin.val_one']
      simp
    have shift (j : Fin k) : i + 1 + j.castSucc = i + j.succ := by
      rw [add_assoc,add_comm 1 j.castSucc,Fin.coeSucc_eq_succ]
    have final' : i + 1 + Fin.last k = i := by rw [add_assoc,add_comm 1,final,add_zero]
    simp only [cycleWord,List.ofFn_succ',shift,final',tail,List.concat_eq_append]

/-- Appendix A.5. The quotient of the actual inspected slots has no cycle
of positive length at most the residue bound. This applies even at depths
that do split an occurrence class at the next step. -/
theorem named_cycle_impossible (label : V → Label) (n : ℕ) (rank : V → ℕ)
    (down : ∀ x a y, step x a = some y → y ≠ x → rank y < rank x) (d k : ℕ)
    (length : k+1 ≤ n) (a : Fin (k+1) → Slot)
    (vertices : Fin (k+1) → Name (Label × (↥(roomWords (Slot:=Slot) n) → ZMod (n+1))) Slot d)
    (edges : ∀ i, NamedEdge (step:=step) (root:=root) (radius:=radius) (cycleLabel label n rank step down) d
      (vertices i) (a i) (vertices (i+1))) : False := by
  let word (i : Fin (k+1)) : ↥(roomWords (Slot:=Slot) n) :=
    ⟨cycleWord a i,mem_roomWords.mpr (by simpa [cycleWord] using length)⟩
  apply no_short_residue_cycle length (fun i => (firstField d (vertices i)).2 (word i))
  intro i
  obtain ⟨p,q,⟨_,pq⟩,source,target⟩ := edges i
  rw [← source,← target]
  unfold nameAt
  rw [firstField_name,firstField_name]
  obtain ⟨tail,first,last⟩ := cycleWord_rotate a i
  obtain ⟨move,strict⟩ := (strictSlot_some step).mp pq
  change (periodicLength rank step down (cycleWord a i) p.vertex : ZMod (n+1)) =
    1 + (periodicLength rank step down (cycleWord a (i+1)) q.vertex : ZMod (n+1))
  rw [first,last]
  exact residue_step n rank step down (a i) tail p.vertex q.vertex move strict

/-- Appendix A.5. There is no simple cycle when the residue bound is at
least the number of inspected occurrences. -/
theorem named_simple_cycle_impossible (label : V → Label) (n : ℕ) (rank : V → ℕ)
    (down : ∀ x a y, step x a = some y → y ≠ x → rank y < rank x) (d k : ℕ)
    (count : (inspected step root radius).card ≤ n) (a : Fin (k+1) → Slot)
    (vertices : Fin (k+1) → Name (Label × (↥(roomWords (Slot:=Slot) n) → ZMod (n+1))) Slot d)
    (distinct : Function.Injective vertices)
    (edges : ∀ i, NamedEdge (step:=step) (root:=root) (radius:=radius) (cycleLabel label n rank step down) d
      (vertices i) (a i) (vertices (i+1))) : False := by
  have occurs (i : Fin (k+1)) : ∃ p : Occurrence step root radius,
      nameAt (cycleLabel label n rank step down) d p = vertices i := by
    obtain ⟨p,_,_,hp,_⟩ := edges i
    exact ⟨p,hp⟩
  have injective : Function.Injective (fun i => (occurs i).choose) := by
    intro i j same
    change (occurs i).choose = (occurs j).choose at same
    apply distinct
    rw [← (occurs i).choose_spec,← (occurs j).choose_spec,same]
  have cap := Fintype.card_le_of_injective _ injective
  rw [Fintype.card_fin,Fintype.card_coe] at cap
  exact named_cycle_impossible label n rank down d k (cap.trans count) a vertices edges

/-- The radius and slot set alone bound the full inspection. -/
theorem inspection_cap : (inspected step root radius).card ≤ (roomWords (Slot:=Slot) radius).card :=
  Finset.card_filter_le _ _

/-- Appendix A.5. At least three quarters of the `4*n` independently
chosen available depths are good for the fixed occurrence set. -/
theorem good_depth_count (label : V → Label) (n : ℕ) (cap : (inspected step root radius).card ≤ n) :
    3*n ≤ ((Finset.range (4*n)).filter (fun i => GoodDepth (step:=step) (root:=root) (radius:=radius) label (1+i))).card := by
  let good := fun i => GoodDepth (step:=step) (root:=root) (radius:=radius) label (1+i)
  have unstable := @at_most_strict_depths (Occurrence step root radius) inferInstance
    ⟨rootOccurrence⟩ (Name Label Slot) (fun d => nameAt label d)
    (fun d p q h => name_refinement label step d p.vertex q.vertex h) 1 (4*n)
  have not_good : ∀ i, ¬good i ↔ ∃ p q : Occurrence step root radius,
      nameAt label (1+i) p = nameAt label (1+i) q ∧
        nameAt label (1+i+1) p ≠ nameAt label (1+i+1) q := by
    intro i
    simp only [good,GoodDepth,not_forall,exists_prop]
  have bad : ((Finset.range (4*n)).filter (fun i => ¬good i)).card ≤ n := by
    simp only [not_good]
    rw [Fintype.card_coe] at unstable
    exact unstable.trans ((Nat.sub_le _ _).trans cap)
  have total := Finset.card_filter_add_card_filter_not (s:=Finset.range (4*n)) good
  rw [Finset.card_range] at total
  change 3*n ≤ ((Finset.range (4*n)).filter good).card
  omega

end HirschJournal.FiniteNames
