import HirschJournal.InitialFloor
import HirschJournal.Join
import HirschJournal.PhysicalEpisodes
import HirschJournal.Slab

/-!
# Transverse systems and qualifying crossings (§2)

Rows are labeled, each has a nonnegative normal, and every transverse
coordinate has its own floor. Joining the physical input adds its coordinates
and rows once. Projection preserves the manuscript's restricted certificates.
-/

noncomputable section

open Set AffineMap
open scoped BigOperators

namespace HirschJournal

/-- §2. The data of a system of rows and its coordinate requests.
The row index keeps identical inequalities distinguishable. -/
structure System (Γ : Type) (height : ℕ) where
  Coord : Type
  Row : Type
  [coords : Fintype Coord]
  [labels : Fintype Row]
  rows : Row → BlockingRow Coord
  roots : List (Request Coord Γ height)
  floors : ∀ i, ∃ r, ∃ w : ℝ, 0 < w ∧ (rows r).normal = w • LinearMap.proj i

attribute [instance] System.coords System.labels

namespace System

variable {Γ : Type} {h : ℕ}

abbrev qualifiesAt (s : System Γ h) (J : ℕ) := QualifiesAt J s.roots s.rows

abbrev qualifies (s : System Γ h) := s.qualifiesAt 2

private def inLeft (I J : Type) : I ↪ I ⊕ J := ⟨Sum.inl, Sum.inl_injective⟩
private def inRight (I J : Type) : J ↪ I ⊕ J := ⟨Sum.inr, Sum.inr_injective⟩

theorem embed_floor {I J : Type} [Fintype I] [Fintype J] {r : BlockingRow I}
    (e : I ↪ J) {i : I} {w : ℝ} (floor : r.normal = w • LinearMap.proj i) :
    (r.embed e).normal = w • LinearMap.proj (e i) := by
  ext x
  change (r.embed e).normal x = w * x (e i)
  have same : (r.embed e).normal x = r.normal (x ∘ e) := by
    simp only [BlockingRow.embed, BlockingRow.normal, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Function.comp_apply]
    simpa only [mul_comm] using Coordinate.sum_extend e x r.coefficients
  rw [same, floor]
  rfl

/-- §§2, 3 and 6. Join two systems on disjoint transverse coordinates and
the same time variable, concatenating their lists of root requests. -/
def join (driver physical : System Γ h) : System Γ h where
  Coord := driver.Coord ⊕ physical.Coord
  Row := driver.Row ⊕ physical.Row
  rows := Sum.elim (fun r => (driver.rows r).embed (inLeft _ _))
    (fun r => (physical.rows r).embed (inRight _ _))
  roots := driver.roots.map (Request.rename (inLeft _ _)) ++ physical.roots.map (Request.rename (inRight _ _))
  floors idx := by
    cases idx with
    | inl i =>
      obtain ⟨r, w, hw, he⟩ := driver.floors i
      exact ⟨Sum.inl r, w, hw, embed_floor (inLeft _ _) he⟩
    | inr i =>
      obtain ⟨r, w, hw, he⟩ := physical.floors i
      exact ⟨Sum.inr r, w, hw, embed_floor (inRight _ _) he⟩

/-- §6. Both rows and coordinates have additive counts in the physical join. -/
theorem join_counts (driver physical : System Γ h) :
    Fintype.card (driver.join physical).Row = Fintype.card driver.Row + Fintype.card physical.Row ∧
    Fintype.card (driver.join physical).Coord = Fintype.card driver.Coord + Fintype.card physical.Coord :=
  ⟨Fintype.card_sum .., Fintype.card_sum ..⟩

/-- Appendix B. Every viable restriction must have room for more than
the allowed number of free transverse directions. -/
def MoreThan (s : System Γ h) (J : ℕ) : Prop :=
  ∀ (U : Set s.Coord) [Fintype U], Viable s.roots U → J < Fintype.card U

/-- Appendix B. A joined viable restriction contains an injective copy
of the viable physical restriction. -/
theorem MoreThan.join {J : ℕ} (driver physical : System Γ h) (many : physical.MoreThan J) :
    (driver.join physical).MoreThan J := by
  classical
  intro U _ serves
  let e : physical.Coord → (driver.join physical).Coord := Sum.inr
  let retained := e ⁻¹' U
  have viable : Viable physical.roots retained := by
    intro r hr
    apply (Request.serves_rename e U r).mp
    exact serves _ (List.mem_append_right _ (List.mem_map_of_mem hr))
  let lift (v : retained) : U := ⟨e v.val,v.property⟩
  have injection : Function.Injective lift := fun _ _ h =>
    Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))
  exact (many retained viable).trans_le (Fintype.card_le_of_injective lift injection)

/-- §3. Projecting a qualifying point to the driver and to the single physical
input gives qualifying points, each on its own viable set of coordinates. -/
theorem qualifies_join {allowance : ℕ} (driver physical : System Γ h) {p : Point (driver.join physical).Coord}
    (hp : (driver.join physical).qualifiesAt allowance p) :
    driver.qualifiesAt allowance (p.1,fun i => p.2 (Sum.inl i)) ∧
      physical.qualifiesAt allowance (p.1,fun i => p.2 (Sum.inr i)) := by
  constructor
  · apply qualifies_projection (inLeft _ _) _ driver.rows (driver.join physical).rows _ _ hp
    · intro r hr
      exact List.mem_append_left _ (List.mem_map_of_mem hr)
    · exact fun r => ⟨Sum.inl r,rfl⟩
    · rintro (r|s)
      · exact Or.inl ⟨r,rfl⟩
      · exact Or.inr fun i => Coordinate.extend_outside _ _ (by rintro ⟨_, h⟩; cases h)
  · apply qualifies_projection (inRight _ _) _ physical.rows (driver.join physical).rows _ _ hp
    · intro r hr
      exact List.mem_append_right _ (List.mem_map_of_mem hr)
    · exact fun r => ⟨Sum.inr r,rfl⟩
    · rintro (r|s)
      · exact Or.inr fun i => Coordinate.extend_outside _ _ (by rintro ⟨_, h⟩; cases h)
      · exact Or.inl ⟨s,rfl⟩

/-- §2. A transverse path is affine on every interval containing no designated
interior break. Designating redundant breaks is allowed, so the lower bound
proved for any subdivision applies in particular to a minimal one. -/
structure Path (s : System Γ h) (domain : Passage) (allowance : ℕ := 2) where
  point : ℝ → Point s.Coord
  breaks : Finset ℝ
  continuous : ContinuousOn point domain.interval
  affine : ∀ p : Passage, p.Within domain → p.breakCount breaks = 0 →
    ∃ f : ℝ →ᵃ[ℝ] Point s.Coord, EqOn point f p.interval
  qualifying : ∀ t ∈ domain.interval, s.qualifiesAt allowance (point t)

/-- The same path restricted to a trimmed parameter interval retains the
old break set. Counting uses only the breaks inside the new interval. -/
def Path.trim {allowance : ℕ} {s : System Γ h} {p q : Passage} (path : Path s p allowance) (sub : q.Within p) : Path s q allowance where
  point := path.point
  breaks := path.breaks
  continuous := path.continuous.mono (Icc_subset_Icc sub.1 sub.2)
  affine r hr := path.affine r (Passage.within_trans hr sub)
  qualifying _ ht := path.qualifying _ (Icc_subset_Icc sub.1 sub.2 ht)

abbrev Path.time {allowance : ℕ} {s : System Γ h} {p : Passage} (path : Path s p allowance) (t : ℝ) := (path.point t).1

/-- §3. Pull back the coordinates along an embedding, keeping the time coordinate. -/
def projection {I J : Type} (e : I ↪ J) : Point J →ₗ[ℝ] Point I where
  toFun p := (p.1,p.2 ∘ e)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- §3. Projecting a qualifying path neither changes its parameter knots nor adds breaks. -/
def Path.project {allowance : ℕ} {s t : System Γ h} {p : Passage} (path : Path t p allowance) (e : s.Coord ↪ t.Coord)
    (cert : ∀ q, t.qualifiesAt allowance q → s.qualifiesAt allowance (projection e q)) : Path s p allowance where
  point := projection e ∘ path.point
  breaks := path.breaks
  continuous := (projection e).continuous_of_finiteDimensional.comp_continuousOn path.continuous
  affine part inside noBreak := by
    obtain ⟨f, hf⟩ := path.affine part inside noBreak
    exact ⟨(projection e).toAffineMap.comp f, fun _ ht => congrArg _ (hf ht)⟩
  qualifying t ht := cert _ (path.qualifying t ht)

def Path.driver {allowance : ℕ} {driver physical : System Γ h} {p : Passage} (path : Path (driver.join physical) p allowance) :
    Path driver p allowance := path.project (inLeft _ _) fun _ qual => (qualifies_join driver physical qual).1

def Path.physical {allowance : ℕ} {driver physical : System Γ h} {p : Passage} (path : Path (driver.join physical) p allowance) :
    Path physical p allowance := path.project (inRight _ _) fun _ qual => (qualifies_join driver physical qual).2

/-- §2. Hardness refers to every qualifying crossing of each listed episode. -/
def Hard {N : ℕ} (s : System Γ h) (episodes : Fin N → Episode) (cost : ℕ) (allowance : ℕ := 2) : Prop :=
  ∀ (i : Fin N) (p : Passage) (path : Path s p allowance), p.Crosses path.time (episodes i).passage →
    cost ≤ p.breakCount path.breaks

/-- Appendix B writes the allowance first when referring to a path or its cost. -/
abbrev PathAt (J : ℕ) (s : System Γ h) (p : Passage) := s.Path p J

abbrev HardAt (J : ℕ) {n : ℕ} (s : System Γ h) (episodes : Fin n → Episode) (cost : ℕ) :=
  s.Hard episodes cost J

/-- Appendix B, “Allowing moves in a face”. Use one more independent
request tree than the allowed number of transverse directions. -/
def initialAt (J : ℕ) (Γ : Type) [Fintype Γ] (H : ℕ) (marks : Finset ℝ) : System Γ H := by
  classical
  let I := Fin (J+1) × InitialFloor.Word Γ H
  refine { Coord := I, Row := I × Option (↑marks), rows := InitialFloor.row marks,
           roots := InitialFloor.rootsWithCount (J+1) Γ H, floors := ?_ }
  intro i
  refine ⟨(i,none),1,by norm_num,?_⟩
  apply LinearMap.ext
  intro z
  have slack := InitialFloor.row_slack marks (i,none) ((0 : ℝ),z)
  change (InitialFloor.row marks (i,none)).normal z - _ = _ at slack
  change (InitialFloor.row marks (i,none)).normal z = 1 * z i
  rw [one_mul]
  exact sub_left_inj.mp slack

/-- §2 uses three copies of the word tree to exceed the allowance of two. -/
def initial (Γ : Type) [Fintype Γ] (h : ℕ) (marks : Finset ℝ) : System Γ h :=
  initialAt 2 Γ h marks

/-- §2. The initial cost is at least one break per episode whenever each
interior contains a mark. This statement uses the actual qualifying paths. -/
theorem initial_hard (Γ : Type) [Fintype Γ] (h : ℕ) (marks : Finset ℝ) {N : ℕ}
    (episodes : Fin N → Episode)
    (marked : ∀ i, ∃ m ∈ marks, (episodes i).left < m ∧ m < (episodes i).right) :
    (initial Γ h marks).Hard episodes 1 := by
  classical
  intro i p path cross
  by_contra! small
  obtain ⟨m,member,left,right⟩ := marked i
  obtain ⟨f, agrees⟩ := path.affine p ⟨le_rfl,le_rfl⟩ (by omega)
  have ends (t) (ht : t ∈ p.interval) : (f t).1 = path.time t := congrArg Prod.fst (agrees ht).symm
  have sl : p.left ∈ p.interval := ⟨le_rfl,p.left_lt_right.le⟩
  have sr : p.right ∈ p.interval := ⟨p.left_lt_right.le,le_rfl⟩
  have segment_ok : segment ℝ (f p.left) (f p.right) ⊆ {x | (initial Γ h marks).qualifies x} := by
    rw [← image_segment]
    rintro x ⟨t, ht, rfl⟩
    have bound : t ∈ p.interval := by simpa [segment_eq_Icc p.left_lt_right.le, Passage.interval] using ht
    exact agrees bound ▸ path.qualifying t bound
  change segment ℝ (f p.left) (f p.right) ⊆
    {x | Qualifies (InitialFloor.roots Γ h) (InitialFloor.row marks) x} at segment_ok
  rcases cross.2 with ⟨a,b⟩ | ⟨a,b⟩
  · exact InitialFloor.no_qualifying_chord (Γ := Γ) (h := h) member ((ends _ sl).trans a ▸ left)
      ((ends _ sr).trans b ▸ right) segment_ok
  · rw [segment_symm] at segment_ok
    exact InitialFloor.no_qualifying_chord (Γ := Γ) (h := h) member ((ends _ sr).trans b ▸ left)
      ((ends _ sl).trans a ▸ right) segment_ok

end System
end HirschJournal
