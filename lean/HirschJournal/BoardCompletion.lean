import HirschJournal.NameOrder
import HirschJournal.MarkingPaths

/-!
# Appendix A.5. Completing the finite named test board

Keep a witnessed basic slot. Fill unexposed shore keys at an interior
with fresh leaves. Retain a strict candidate only when the endpoints have
the required common directional key. Self candidates remain available as
witnesses without introducing a directed edge.
-/

noncomputable section
open Classical
open HirschJournal.FiniteNames

namespace HirschJournal.Marking.Board

variable {V : Type} {slots : ℕ}

/-- Two basic directions and the ordered candidates for each direction. -/
abbrev TestSlot (slots : ℕ) := Bool ⊕ (Bool × Fin slots)

def testSlot (G : Board V slots) (u : V) : TestSlot slots → Option V
  | .inl d => G.basic u d
  | .inr (d,j) => G.candidate u d j

private theorem testSlot_down (G : Board V slots) (u : V) (a : TestSlot slots) (v : V)
    (eq : G.testSlot u a = some v) (strict : v ≠ u) : G.rank u < G.rank v := by
  rcases a with d | ⟨d,j⟩
  · exact G.basic_rank eq
  · exact G.candidate_rank eq strict

variable [Fintype V] (G : Board V slots) (root : V) (radius n depth : ℕ)

abbrev BoardLabel := ℕ × (↥(roomWords (Slot:=TestSlot slots) n) → ZMod (n+1))

def descend (u : V) : ℕ := (Finset.univ : Finset V).sup G.rank - G.rank u

theorem descend_step (x : V) (a : TestSlot slots) (y : V)
    (he : G.testSlot x a = some y) (hn : y ≠ x) : G.descend y < G.descend x := by
  have up := G.testSlot_down x a y he hn
  have cap := Finset.le_sup (f:=G.rank) (Finset.mem_univ y)
  unfold descend
  omega

/-- Layer and periodic residues are both part of the local label. -/
def boardLabel : V → BoardLabel (slots:=slots) n :=
  cycleLabel G.layer n G.descend G.testSlot G.descend_step

abbrev Inspected := Occurrence G.testSlot root radius

def quotientNames : Finset (Name (BoardLabel (slots:=slots) n) (TestSlot slots) depth) :=
  Finset.univ.image (nameAt (G.boardLabel n) depth : G.Inspected root radius → _)

abbrev NamedVertex := ↥(G.quotientNames root radius n depth)

def projectName (p : G.Inspected root radius) : G.NamedVertex root radius n depth :=
  ⟨nameAt (G.boardLabel n) depth p,Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩⟩

abbrev Stable := GoodDepth (step:=G.testSlot) (root:=root) (radius:=radius) (G.boardLabel n) depth

def namedLayer (u : G.NamedVertex root radius n depth) : ℕ :=
  (firstField depth u.val).1

@[simp] theorem projectedLayer (p : G.Inspected root radius) :
    G.namedLayer root radius n depth (G.projectName root radius n depth p) = G.layer p.vertex := by
  unfold namedLayer projectName nameAt
  rw [firstField_name]
  rfl

def exposedEdge (u : G.NamedVertex root radius n depth) (a : TestSlot slots)
    (v : G.NamedVertex root radius n depth) : Prop :=
  NamedEdge (step:=G.testSlot) (root:=root) (radius:=radius) (G.boardLabel n) depth u.val a v.val

/-- The exposed strict slot map on quotient names at a stable depth. -/
def exposedSlot (u : G.NamedVertex root radius n depth) (a : TestSlot slots) :
    Option (G.NamedVertex root radius n depth) :=
  if h : ∃ v, G.exposedEdge root radius n depth u a v then some h.choose else none

private theorem exposedSlot_some (stable : G.Stable root radius n depth)
    {u v : G.NamedVertex root radius n depth} {a : TestSlot slots} :
    G.exposedSlot root radius n depth u a = some v ↔ G.exposedEdge root radius n depth u a v := by
  unfold exposedSlot
  split
  · rename_i h
    constructor
    · intro e
      have eq := Option.some.inj e
      exact eq ▸ h.choose_spec
    · intro e
      exact congrArg some (Subtype.ext (namedEdge_functional (G.boardLabel n) depth stable h.choose_spec e))
  · rename_i h
    constructor
    · intro e
      cases e
    · exact fun e => False.elim (h ⟨v,e⟩)

private theorem exposedAt (p : G.Inspected root radius) (room : p.val.length < radius)
    {a : TestSlot slots} {v : V} (he : G.testSlot p.vertex a = some v) (strict : v ≠ p.vertex) :
    ∃ q : G.Inspected root radius, q.vertex = v ∧ G.exposedEdge root radius n depth
      (G.projectName root radius n depth p) a (G.projectName root radius n depth q) := by
  have move := (strictSlot_some G.testSlot).mpr ⟨he,strict⟩
  obtain ⟨q,hq,qv⟩ := p.expose room move
  exact ⟨q,qv,⟨p,q,⟨hq,qv ▸ move⟩,rfl,rfl⟩⟩

private theorem exposedRepresentatives {u v : G.NamedVertex root radius n depth} {a : TestSlot slots}
    (h : G.exposedEdge root radius n depth u a v) :
    ∃ p q : G.Inspected root radius, G.projectName root radius n depth p = u ∧
      G.projectName root radius n depth q = v ∧ p.val.length < radius ∧
        G.testSlot p.vertex a = some q.vertex ∧ q.vertex ≠ p.vertex := by
  obtain ⟨p,q,⟨word,edge⟩,hu,hv⟩ := h
  have room := q.within
  rw [word] at room
  simp at room
  exact ⟨p,q,Subtype.ext hu,Subtype.ext hv,by omega,(strictSlot_some _).mp edge⟩

private def relation (u v : G.NamedVertex root radius n depth) : Prop :=
  ∃ a, G.exposedEdge root radius n depth u a v

private theorem increasing (count : (inspected G.testSlot root radius).card ≤ n)
    {u v : G.NamedVertex root radius n depth} {a : TestSlot slots}
    (edge : G.exposedEdge root radius n depth u a v) :
    forwardOrder (G.relation root radius n depth) u < forwardOrder (G.relation root radius n depth) v := by
  apply forwardOrder_lt (edge:=G.relation root radius n depth) _ ⟨a,edge⟩
  intro k v distinct moves
  choose slot step using moves
  exact named_simple_cycle_impossible G.layer n G.descend G.descend_step depth k count slot
    (fun i => (v i).val) (Subtype.val_injective.comp distinct) step

/-- A strict exposed edge cannot become a self slot after identification. -/
theorem exposed_distinct (count : (inspected G.testSlot root radius).card ≤ n)
    {u v : G.NamedVertex root radius n depth} {a : TestSlot slots}
    (edge : G.exposedEdge root radius n depth u a v) : v ≠ u := by
  intro eq
  have increase := G.increasing root radius n depth count edge
  rw [eq] at increase
  exact increase.false

/-- New leaves are indexed by their source interior and direction. -/
abbrev CompletedVertex := G.NamedVertex root radius n depth ⊕ (G.NamedVertex root radius n depth × Bool)

def completedLayer : G.CompletedVertex root radius n depth → ℕ
  | .inl u => G.namedLayer root radius n depth u
  | .inr (u,d) =>
    let layer := G.namedLayer root radius n depth u
    if layer % 3 = 1 then (if d then layer+1 else layer-1) else layer

def completedRank : G.CompletedVertex root radius n depth → ℕ
  | .inl u => forwardOrder (G.relation root radius n depth) u
  | .inr _ => Fintype.card (G.NamedVertex root radius n depth)

/-- Exposed basic moves are kept. At an interior without an exposed basic
move, its missing shore key is a fresh leaf. -/
def completedBasic (u : G.CompletedVertex root radius n depth) (d : Bool) :
    Option (G.CompletedVertex root radius n depth) :=
  match u with
  | .inr _ => none
  | .inl v => match G.exposedSlot root radius n depth v (.inl d) with
    | some w => some (.inl w)
    | none => if G.namedLayer root radius n depth v % 3 = 1 then some (.inr (v,d)) else none

private theorem basic_exposed {u v : G.NamedVertex root radius n depth} {d : Bool}
    (slot : G.exposedSlot root radius n depth u (.inl d) = some v) :
    G.completedBasic root radius n depth (.inl u) d = some (.inl v) := by simp [completedBasic,slot]

/-- A candidate is self exactly when a representative records a self slot. -/
def selfCandidate (v : G.NamedVertex root radius n depth) (d : Bool) (k : Fin slots) : Prop :=
  ∃ p : G.Inspected root radius, G.projectName root radius n depth p = v ∧ G.candidate p.vertex d k = some p.vertex

/-- Drop unexposed jumps and exposed jumps whose required common key is
missing. The self case is kept without introducing a strict edge. -/
def completedCandidate (u : G.CompletedVertex root radius n depth) (d : Bool) (k : Fin slots) :
    Option (G.CompletedVertex root radius n depth) :=
  match u with
  | .inr _ => none
  | .inl v => if G.selfCandidate root radius n depth v d k then some (.inl v) else
    (G.exposedSlot root radius n depth v (.inr (d,k))).bind fun w =>
      if G.completedBasic root radius n depth (.inl v) d = G.completedBasic root radius n depth (.inl w) d
        then some (.inl w) else none

private theorem basic_cases {u v : G.CompletedVertex root radius n depth} {d : Bool}
    (h : G.completedBasic root radius n depth u d = some v) :
    ∃ x : G.NamedVertex root radius n depth, u = .inl x ∧
      ((∃ y, G.exposedSlot root radius n depth x (.inl d) = some y ∧ v = .inl y) ∨
        (G.namedLayer root radius n depth x % 3 = 1 ∧ v = .inr (x,d))) := by
  cases u with
  | inr p => simp [completedBasic] at h
  | inl x =>
    refine ⟨x,rfl,?_⟩
    simp only [completedBasic] at h
    cases he : G.exposedSlot root radius n depth x (.inl d) with
    | some y => exact Or.inl ⟨y,rfl,by simpa [he] using h.symm⟩
    | none =>
      rw [he] at h
      by_cases hi : G.namedLayer root radius n depth x % 3 = 1
      · exact Or.inr ⟨hi,by simpa [hi] using h.symm⟩
      · simp [hi] at h

private theorem candidate_cases {u v : G.CompletedVertex root radius n depth} {d : Bool} {k : Fin slots}
    (h : G.completedCandidate root radius n depth u d k = some v) :
    ∃ x : G.NamedVertex root radius n depth, u = .inl x ∧
      ((G.selfCandidate root radius n depth x d k ∧ v = .inl x) ∨
        (∃ y, G.exposedSlot root radius n depth x (.inr (d,k)) = some y ∧ v = .inl y ∧
          G.completedBasic root radius n depth (.inl x) d = G.completedBasic root radius n depth (.inl y) d)) := by
  cases u with
  | inr p => simp [completedCandidate] at h
  | inl x =>
    refine ⟨x,rfl,?_⟩
    simp only [completedCandidate] at h
    by_cases hs : G.selfCandidate root radius n depth x d k
    · exact Or.inl ⟨hs,by simpa [hs] using h.symm⟩
    rw [ite_eq_right hs] at h
    cases he : G.exposedSlot root radius n depth x (.inr (d,k)) with
    | none => simp [he] at h
    | some y =>
      by_cases key : G.completedBasic root radius n depth (.inl x) d = G.completedBasic root radius n depth (.inl y) d
      · exact Or.inr ⟨y,rfl,by simpa [he,key] using h.symm,key⟩
      · simp [he,key] at h

private theorem basic_exists_both (stable : G.Stable root radius n depth)
    (u : G.NamedVertex root radius n depth) (d : Bool)
    (present : (G.exposedSlot root radius n depth u (.inl d)).isSome) :
    (G.exposedSlot root radius n depth u (.inl (!d))).isSome := by
  cases he : G.exposedSlot root radius n depth u (.inl d) with
  | none => simp [he] at present
  | some v =>
    have edge := (G.exposedSlot_some root radius n depth stable).mp he
    obtain ⟨p,q,hp,_,room,old,_⟩ := G.exposedRepresentatives root radius n depth edge
    change G.basic p.vertex d = some q.vertex at old
    have other : (G.basic p.vertex (!d)).isSome := by
      cases d with
      | false => exact (G.both_or_neither p.vertex).mpr (by simp [old])
      | true => exact (G.both_or_neither p.vertex).mp (by simp [old])
    cases ho : G.basic p.vertex (!d) with
    | none => simp [ho] at other
    | some w =>
      have strict : w ≠ p.vertex := by
        intro eq
        simpa [eq] using G.basic_rank ho
      obtain ⟨r,_,move⟩ := G.exposedAt root radius n depth p room (a:=.inl (!d)) ho strict
      rw [hp] at move
      rw [(G.exposedSlot_some root radius n depth stable).mpr move]
      rfl

private theorem completedBasic_present (u : G.NamedVertex root radius n depth) (d : Bool) :
    (G.completedBasic root radius n depth (.inl u) d).isSome ↔
      (G.exposedSlot root radius n depth u (.inl d)).isSome ∨ G.namedLayer root radius n depth u % 3 = 1 := by
  cases he : G.exposedSlot root radius n depth u (.inl d) with
  | none => by_cases hs : G.namedLayer root radius n depth u % 3 = 1 <;> simp [completedBasic,he,hs]
  | some v => simp [completedBasic,he]

/-- Appendix A.5. The completed quotient satisfies the board axioms. Its
additional fresh endpoints are leaves and its retained strict edges are
acyclic. -/
def complete (stable : G.Stable root radius n depth) (count : (inspected G.testSlot root radius).card ≤ n) :
    Board (G.CompletedVertex root radius n depth) slots where
  layer := G.completedLayer root radius n depth
  rank := G.completedRank root radius n depth
  basic := G.completedBasic root radius n depth
  candidate := G.completedCandidate root radius n depth
  east := by
    intro u v he
    obtain ⟨x,rfl,exposed | ⟨shore,rfl⟩⟩ := G.basic_cases root radius n depth he
    · obtain ⟨y,slot,rfl⟩ := exposed
      obtain ⟨p,q,rfl,rfl,_,move,_⟩ := G.exposedRepresentatives root radius n depth
        ((G.exposedSlot_some root radius n depth stable).mp slot)
      simpa [completedLayer] using G.east move
    · simp [completedLayer,shore]
  west := by
    intro u v he
    obtain ⟨x,rfl,exposed | ⟨shore,rfl⟩⟩ := G.basic_cases root radius n depth he
    · obtain ⟨y,slot,rfl⟩ := exposed
      obtain ⟨p,q,rfl,rfl,_,move,_⟩ := G.exposedRepresentatives root radius n depth
        ((G.exposedSlot_some root radius n depth stable).mp slot)
      simpa [completedLayer] using G.west move
    · simp only [completedLayer,shore,ite_true,Bool.false_eq_true,ite_false]
      omega
  basic_rank := by
    intro u d v he
    obtain ⟨x,rfl,exposed | ⟨_,rfl⟩⟩ := G.basic_cases root radius n depth he
    · obtain ⟨y,slot,rfl⟩ := exposed
      exact G.increasing root radius n depth count ((G.exposedSlot_some root radius n depth stable).mp slot)
    · exact forwardOrder_bound _ x
  candidate_shape := by
    intro u d k v he
    obtain ⟨x,rfl,⟨self,rfl⟩ | exposed⟩ := G.candidate_cases root radius n depth he
    · obtain ⟨p,rfl,old⟩ := self
      refine ⟨?_,rfl,rfl⟩
      simpa [completedLayer] using (G.candidate_shape old).1
    · obtain ⟨y,slot,rfl,keys⟩ := exposed
      obtain ⟨p,q,rfl,rfl,_,move,_⟩ := G.exposedRepresentatives root radius n depth
        ((G.exposedSlot_some root radius n depth stable).mp slot)
      obtain ⟨inside,layer,_⟩ := G.candidate_shape move
      exact ⟨by simpa [completedLayer] using inside,by simpa [completedLayer] using layer,keys.symm⟩
  candidate_rank := by
    intro u d k v he ne
    obtain ⟨x,rfl,⟨_,rfl⟩ | exposed⟩ := G.candidate_cases root radius n depth he
    · exact False.elim (ne rfl)
    · obtain ⟨y,slot,rfl,_⟩ := exposed
      exact G.increasing root radius n depth count ((G.exposedSlot_some root radius n depth stable).mp slot)
  both_or_neither := by
    intro u
    cases u with
    | inr p => simp [completedBasic]
    | inl x =>
      rw [G.completedBasic_present root radius n depth x true,G.completedBasic_present root radius n depth x false]
      exact or_congr ⟨G.basic_exists_both root radius n depth stable x true,
        G.basic_exists_both root radius n depth stable x false⟩ Iff.rfl

/-- Actual occurrences of the same term give the same named vertex. -/
theorem projectName_eq_of_vertex_eq {p q : G.Inspected root radius} (eq : p.vertex = q.vertex) :
    G.projectName root radius n depth p = G.projectName root radius n depth q := by
  apply Subtype.ext
  exact congrArg (describe (G.boardLabel n) G.testSlot depth) eq

/-- Every inspected basic move retains the exact named target. -/
theorem completed_basic_at (stable : G.Stable root radius n depth)
    (p : G.Inspected root radius) (room : p.val.length < radius) {d : Bool} {v : V}
    (actual : G.basic p.vertex d = some v) :
    ∃ q : G.Inspected root radius, q.vertex = v ∧
      G.completedBasic root radius n depth (.inl (G.projectName root radius n depth p)) d =
        some (.inl (G.projectName root radius n depth q)) := by
  have strict : v ≠ p.vertex := by
    intro eq
    simpa [eq] using G.basic_rank actual
  obtain ⟨q,hq,edge⟩ := G.exposedAt root radius n depth p room (a:=.inl d) actual strict
  exact ⟨q,hq,G.basic_exposed root radius n depth ((G.exposedSlot_some root radius n depth stable).mpr edge)⟩

/-- Appendix A.5. An inspected jump is kept when the directional basic
slots at both endpoints were inspected. The equality of their actual
keys gives the equality of the named keys checked by completion. -/
theorem completed_jump_at (stable : G.Stable root radius n depth)
    (p q : G.Inspected root radius) (roomP : p.val.length < radius) (roomQ : q.val.length < radius)
    {d : Bool} {k : Fin slots} {g : V}
    (jump : Exposed p (.inr (d,k)) q) (actualKey : G.basic p.vertex d = some g) :
    G.completedCandidate root radius n depth (.inl (G.projectName root radius n depth p)) d k =
      some (.inl (G.projectName root radius n depth q)) := by
  obtain ⟨actual,strict⟩ := (strictSlot_some G.testSlot).mp jump.2
  change G.candidate p.vertex d k = some q.vertex at actual
  have notSelf : ¬ G.selfCandidate root radius n depth (G.projectName root radius n depth p) d k := by
    rintro ⟨r,equal,self⟩
    have eq := congrArg Subtype.val equal
    have same := (same_self_slot (G.boardLabel n) G.testSlot depth (.inr (d,k)) eq).mp self
    change G.candidate p.vertex d k = some p.vertex at same
    exact strict (Option.some.inj (actual.symm.trans same))
  have raw : G.exposedEdge root radius n depth (G.projectName root radius n depth p) (.inr (d,k))
      (G.projectName root radius n depth q) := ⟨p,q,jump,rfl,rfl⟩
  have oldShare := (G.candidate_shape actual).2.2.trans actualKey
  obtain ⟨a,ha,keyP⟩ := G.completed_basic_at root radius n depth stable p roomP actualKey
  obtain ⟨b,hb,keyQ⟩ := G.completed_basic_at root radius n depth stable q roomQ oldShare
  have share := G.projectName_eq_of_vertex_eq root radius n depth (ha.trans hb.symm)
  have key : G.completedBasic root radius n depth (.inl (G.projectName root radius n depth p)) d =
      G.completedBasic root radius n depth (.inl (G.projectName root radius n depth q)) d := by
    rw [keyP,keyQ,share]
  simp [completedCandidate,notSelf,(G.exposedSlot_some root radius n depth stable).mpr raw,key]

/-- A self candidate is preserved even when no strict edge is exposed. -/
theorem completed_self_at (p : G.Inspected root radius) {d : Bool} {k : Fin slots}
    (self : G.candidate p.vertex d k = some p.vertex) :
    G.completedCandidate root radius n depth (.inl (G.projectName root radius n depth p)) d k =
      some (.inl (G.projectName root radius n depth p)) := by
  have present : G.selfCandidate root radius n depth (G.projectName root radius n depth p) d k := ⟨p,rfl,self⟩
  simp [completedCandidate,present]

end HirschJournal.Marking.Board
