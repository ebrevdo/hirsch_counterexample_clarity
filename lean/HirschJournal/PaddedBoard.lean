import HirschJournal.PhysicalNames

/-!
# Putting named completions on one finite vertex set (Appendix A.5)

Every possible finite name has a place in one table. The temporary boundary
leaves have their own entries, so they can receive independent draws. An
unused table entry is isolated. All completions use the same layer function
on the table, including entries they leave unused.
-/

noncomputable section
open Classical
open HirschJournal.FiniteNames

namespace HirschJournal.Marking.Board

variable {V W : Type} {slots : ℕ} (G : Board V slots)

/-- The inverse lookup is defined only at occupied entries. -/
private def lookup (e : V ↪ W) (y : W) : Option V :=
  if h : ∃ x, e x = y then some h.choose else none

private theorem lookup_at (e : V ↪ W) (x : V) : lookup e (e x) = some x := by
  simp [lookup]

private theorem lookup_sound {e : V ↪ W} {y : W} {x : V} (h : lookup e y = some x) : e x = y := by
  unfold lookup at h
  split at h
  · rename_i existsX; exact Option.some.inj h ▸ existsX.choose_spec
  · cases h

/-- Install a board at its chosen entries in a common finite table. -/
def padded (e : V ↪ W) (layer : W → ℕ) (placed : ∀ x, layer (e x) = G.layer x) : Board W slots where
  layer := layer
  rank y := ((lookup e y).map G.rank).getD 0
  basic y d := (lookup e y).bind (fun x => (G.basic x d).map e)
  candidate y d k := (lookup e y).bind (fun x => (G.candidate x d k).map e)
  east := by
    rintro u v h; obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [← lookup_sound hx,placed,placed]; exact G.east hz
  west := by
    rintro u v h; obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [← lookup_sound hx,placed,placed]; exact G.west hz
  basic_rank := by
    rintro u d v h; obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
    simpa [hx,lookup_at] using G.basic_rank hz
  candidate_shape := by
    rintro u d k v h; obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨mid,same,key⟩ := G.candidate_shape hz
    simp [← lookup_sound hx,placed,lookup_at,mid,same,key]
  candidate_rank := by
    rintro u d k v h ne; obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
    have nz : z ≠ x := fun eq => ne ((congrArg e eq).trans (lookup_sound hx))
    simpa [hx,lookup_at] using G.candidate_rank hz nz
  both_or_neither := by
    intro u; cases h : lookup e u with
    | none => simp
    | some v => simpa using G.both_or_neither v

theorem padded_basic (e : V ↪ W) (layer : W → ℕ) (placed : ∀ x, layer (e x) = G.layer x) (v d) :
    (G.padded e layer placed).basic (e v) d = (G.basic v d).map e := by simp [padded,lookup_at]

theorem padded_slot (e : V ↪ W) (layer : W → ℕ) (placed : ∀ x, layer (e x) = G.layer x) (v d k) :
    (G.padded e layer placed).candidate (e v) d k = (G.candidate v d k).map e := by simp [padded,lookup_at]

/-- There is room for an ordinary key name and the independent auxiliary
entries of its two prospective boundary leaves. -/
abbrev Table (sites slots cap : ℕ) :=
  KeyName sites (TestSlot slots) cap ⊕ (KeyName sites (TestSlot slots) cap × Bool)

/-- The name's first field records the layer directly. -/
def tableLayer {sites slots cap : ℕ} (v : Table sites slots cap) : ℕ :=
  let localLevel (name : KeyName sites (TestSlot slots) cap) :=
    (firstField (name.1.val+1) name.2).1.val
  match v with
  | .inl name => localLevel name
  | .inr (name,d) =>
    let j := localLevel name
    if j%3 = 1 then (if d then j+1 else j-1) else j

theorem table_bound {sites slots cap : ℕ} (v : Table sites slots cap) : tableLayer v < 3*sites := by
  rcases v with name | ⟨name,d⟩
  · exact (firstField (name.1.val+1) name.2).1.isLt
  · have raw := (firstField (name.1.val+1) name.2).1.isLt
    cases d <;> simp only [tableLayer,Bool.false_eq_true,ite_false,ite_true] <;> split <;> omega

variable [Fintype V] (root : V) (radius cap : ℕ) {sites : ℕ} (layers : ∀ v, G.layer v < 3*sites)
  (d : Fin (4*cap))

/-- Distinct ordinary entries and fresh leaves of the completed board
have distinct positions in the table of all names. -/
def tableEmbedding : G.CompletedVertex root radius cap (d.val+1) ↪ Table sites slots cap :=
  let e := G.rankName root radius cap layers d
  e.sumMap (e.prodMap (Function.Embedding.refl Bool))

theorem tableEmbedding_layer (v : G.CompletedVertex root radius cap (d.val+1)) :
    tableLayer (G.tableEmbedding root radius cap layers d v) = G.completedLayer root radius cap (d.val+1) v := by
  have rootLevel (u : G.NamedVertex root radius cap (d.val+1)) :
      ((firstField (d.val+1) (G.tableName root radius cap layers (d.val+1) u)).1.val) =
        G.namedLayer root radius cap (d.val+1) u := by
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp u.property
    have eq : G.projectName root radius cap (d.val+1) p = u := Subtype.ext hp
    rw [←eq,tableName_project,firstField_name,projectedLayer]; rfl
  rcases v with u | ⟨u,b⟩
  · exact rootLevel u
  · exact congrArg (fun j : ℕ => if j%3 = 1 then (if b then j+1 else j-1) else j) (rootLevel u)

/-- A single common vertex type, layer function, and product sample for
all local completions at the chosen depth. -/
def tableBoard (good : G.Stable root radius cap (d.val+1)) (count : (inspected G.testSlot root radius).card ≤ cap) :
    Board (Table sites slots cap) slots :=
  (G.complete root radius cap (d.val+1) good count).padded (G.tableEmbedding root radius cap layers d)
    tableLayer (G.tableEmbedding_layer root radius cap layers d)

end HirschJournal.Marking.Board
