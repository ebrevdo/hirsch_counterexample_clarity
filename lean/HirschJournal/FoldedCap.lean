import HirschJournal.FoldedRows
import HirschJournal.CapFromStages
import HirschJournal.PrescribedSizes
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Face moves in the capped folded polytope (Appendix B)

The cost applies to every pair of vertices. A point on an s-dimensional face
retains at most s+1 transverse directions when the sum cap is removed.
-/

noncomputable section

open Set AffineMap HirschNative
open scoped BigOperators
open scoped Topology

namespace HirschJournal.FoldedCap

variable {Γ : Type} {h m : ℕ} {s : System Γ h} {M roof : ℝ}

/-- The original cap, now installed on the translated rows of the fold. -/
abbrev capped (s : System Γ h) (m : ℕ) (hm : 0 < m) (M roof : ℝ) :=
  let f := FoldedRows.system s m hm M
  (slabSystem f.rows f.floors).capped roof

/-- Appendix B. The full coordinate set certifies points on a face of the
specified dimension after dropping the cap. -/
theorem qualifiesAt_face {e : ℕ} (hm : 0 < m) {F : Set (Point s.Coord)}
    (face : IsExtreme ℝ (capped s m hm M roof).body F)
    (dim : Module.finrank ℝ (vectorSpan ℝ F) ≤ e) {p : Point s.Coord} (hp : p ∈ F) :
    let f := FoldedRows.system s m hm M
    QualifiesAt (e+1) f.roots f.rows p := by
  let f := FoldedRows.system s m hm M
  let slab := slabSystem f.rows f.floors
  exact certificate_of_full_kernel (e+1) f.rows f.floors f.roots
    (slab.mem_capped.mp (face.subset hp)).1
    ((slab.transverse_finrank_le_face_add_one face hp).trans (Nat.add_le_add_right dim 1))

/-- The complete cells enclosed by two objective values, times the original
cost per full crossing. This formula handles either order. -/
def cellCost (m D : ℕ) (x y : ℝ) : ℕ :=
  (⌊(m:ℝ)*max x y⌋₊ - ⌈(m:ℝ)*min x y⌉₊)*D

/-- A sequence of moves along small faces pays the folded crossing cost.
Consecutive points may coincide, as happens when a perturbed walk is mapped
back to the original polytope. -/
theorem sequence_cost {e D len : ℕ} (hm : 0 < m) (large : FoldedRows.LargeEnough m M s.rows)
    (hard : ∀ (part : Passage) (path : System.PathAt (e+1) s part),
      part.Crosses path.time ⟨0,1,zero_lt_one⟩ → D ≤ part.breakCount path.breaks)
    (nodes : Fin (len+1) → (capped s m hm M roof).body)
    (steps : ∀ i : Fin len, ∃ F : Set (Point s.Coord), Convex ℝ F ∧
      IsExtreme ℝ (capped s m hm M roof).body F ∧ Module.finrank ℝ (vectorSpan ℝ F) ≤ e ∧
      (nodes i.castSucc).val ∈ F ∧ (nodes i.succ).val ∈ F) :
    cellCost m D (nodes 0).val.1 (nodes (Fin.last len)).val.1 ≤ len := by
  let f := FoldedRows.system s m hm M
  let slab := slabSystem f.rows f.floors
  let t (i : Fin (len+1)) := (nodes i).val.1
  have unit (i : Fin (len+1)) : t i ∈ Icc 0 1 := (slab.mem_capped.mp (nodes i).property).2.1
  cases len with
  | zero =>
    change cellCost m D (nodes 0).val.1 (nodes 0).val.1 ≤ 0
    simp [cellCost,Nat.sub_eq_zero_of_le (Nat.floor_le_ceil _)]
  | succ len =>
    let n := len+1
    have pos : 0 < n := Nat.succ_pos _
    have valid (i : Fin n) : segment ℝ (nodes i.castSucc).val (nodes i.succ).val ⊆
        {x | QualifiesAt (e+1) f.roots f.rows x} := by
      obtain ⟨F,convex,face,dim,left,right⟩ := steps i
      exact fun _ hp => qualifiesAt_face hm face dim (convex.segment_subset left right hp)
    obtain ⟨path,first,last,count⟩ := System.unit_path_at (e+1) (s := f) pos
      (fun i => (nodes i).val) valid
    let domain := System.unitDomain n pos
    have left : path.time domain.left = t 0 := congrArg Prod.fst first
    have right : path.time domain.right = t (Fin.last n) := congrArg Prod.fst last
    let a := min (t 0) (t (Fin.last n))
    let b := max (t 0) (t (Fin.last n))
    have endpoints : (path.time domain.left = a ∧ path.time domain.right = b) ∨
        (path.time domain.right = a ∧ path.time domain.left = b) := by
      rcases le_total (t 0) (t (Fin.last n)) with order|order
      · exact Or.inl ⟨left.trans (min_eq_left order).symm,right.trans (max_eq_right order).symm⟩
      · exact Or.inr ⟨right.trans (min_eq_right order).symm,left.trans (max_eq_left order).symm⟩
    exact (FoldedRows.folded_cost hm large hard path (le_min (unit _).1 (unit _).1)
      (min_le_max) (max_le (unit _).2 (unit _).2) endpoints).trans count.le

/-- Every walk of genuine vertices using s-face moves has the folded lower bound. -/
theorem walk_cost {e D : ℕ} (hm : 0 < m) (large : FoldedRows.LargeEnough m M s.rows)
    (hard : ∀ (part : Passage) (path : System.PathAt (e+1) s part),
      part.Crosses path.time ⟨0,1,zero_lt_one⟩ → D ≤ part.breakCount path.breaks)
    {u v : (capped s m hm M roof).body.extremePoints ℝ}
    (walk : (PrescribedSizes.faceMoves (capped s m hm M roof).body e).Walk u v) :
    cellCost m D u.val.1 v.val.1 ≤ walk.length := by
  let nodes (i : Fin (walk.length+1)) : (capped s m hm M roof).body :=
    ⟨(walk.getVert i.val).val,(walk.getVert i.val).property.1⟩
  have cost := sequence_cost hm large hard nodes (fun i => (walk.adj_getVert_succ i.isLt).2)
  simpa only [nodes,Fin.val_zero,Fin.val_last,SimpleGraph.Walk.getVert_zero,
    SimpleGraph.Walk.getVert_length] using cost

/-- Convexity realizes every intermediate objective value between the end vertices. -/
theorem objective_range (hm : 0 < m) {u v : (capped s m hm M roof).body.extremePoints ℝ}
    (left : u.val.1 = 0) (right : v.val.1 = 1) :
    Prod.fst '' (capped s m hm M roof).body = Icc 0 1 := by
  let f := FoldedRows.system s m hm M
  let slab := slabSystem f.rows f.floors
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact (slab.mem_capped.mp hp).2.1
  · intro x hx
    refine ⟨lineMap u.val v.val x, (capped s m hm M roof).convex_body.segment_subset
      u.property.1 v.property.1 (lineMap_mem_segment ℝ _ _ hx),?_⟩
    simp [fst_lineMap,left,right,lineMap_apply_ring]


/-- One integer cap has a strict midpoint and a common transverse anchor
at both endpoint times, as needed in the perturbation argument. -/
theorem exists_strict_anchors (s : System Γ h) (m : ℕ) (hm : 0 < m) (M : ℝ) :
    ∃ roof : ℕ, ∃ v : s.Coord → ℝ, let A := capped s m hm M roof
      (∀ r, A.bound r < A.normal r (1/2,v)) ∧ (0,v) ∈ A.body ∧ (1,v) ∈ A.body := by
  let f := FoldedRows.system s m hm M
  let slab := slabSystem f.rows f.floors
  obtain ⟨bound,v,strict,below⟩ := slab.exists_strict_slab
  obtain ⟨roof,hroof⟩ := exists_nat_gt bound
  have roofSlack := below.trans hroof
  let H := slab.capped roof
  let mid : HirschNative.Point f.Coord := (1/2,v)
  have strictMid (r) : H.bound r < H.normal r mid := by
    cases r with
    | inl r =>
      change slab.offset r < slab.normal r v - slab.slope r*(1/2)
      linarith [strict (1/2) (by constructor <;> norm_num) r]
    | inr wall =>
      cases wall with
      | low => change (0:ℝ) < 1/2; norm_num
      | high => change (-1:ℝ) < -(1/2); norm_num
      | roof => exact neg_lt_neg roofSlack
  have endsAt (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (t,v) ∈ H.body :=
    slab.mem_capped.mpr ⟨fun r => (strict t ht r).le,ht,roofSlack.le⟩
  exact ⟨roof,v,strictMid,endsAt 0 (by simp),endsAt 1 (by simp)⟩

/-- Appendix B. Before perturbation, an integer sum cap makes the folded
system a full-dimensional, bounded polytope. It has vertices on both ends
of the slab, exactly the objective range [0,1], and at most mF+3 facets.
All its face walks obey the stated whole-cell lower bound. -/
theorem exists_capped_polytope {e D : ℕ} (hm : 0 < m) (large : FoldedRows.LargeEnough m M s.rows)
    (hard : ∀ (part : Passage) (path : System.PathAt (e+1) s part),
      part.Crosses path.time ⟨0,1,zero_lt_one⟩ → D ≤ part.breakCount path.breaks) :
    ∃ roof : ℕ, let body := (capped s m hm M roof).body
      IsCompact body ∧ (body.extremePoints ℝ).Finite ∧ convexHull ℝ (body.extremePoints ℝ) = body ∧
      Module.finrank ℝ (vectorSpan ℝ body) = Fintype.card s.Coord + 1 ∧
      (Halfspaces.geometricFacets body).ncard ≤ m*Fintype.card s.Row+3 ∧
      Prod.fst '' body = Icc 0 1 ∧
      (∃ first last : body.extremePoints ℝ, first.val.1 = 0 ∧ last.val.1 = 1) ∧
      ∀ u v : body.extremePoints ℝ, ∀ w : (PrescribedSizes.faceMoves body e).Walk u v,
        cellCost m D u.val.1 v.val.1 ≤ w.length := by
  let f := FoldedRows.system s m hm M
  let slab := slabSystem f.rows f.floors
  obtain ⟨roof,v,strictMid,atZero,atOne⟩ := exists_strict_anchors s m hm M
  let H := slab.capped roof
  let mid : HirschNative.Point f.Coord := (1/2,v)
  have interiorPoint : mid ∈ interior H.body := by
    rw [mem_interior_iff_mem_nhds]
    have close (r) : ∀ᶠ p in 𝓝 mid, H.bound r ≤ H.normal r p :=
      ((H.normal r).continuous_of_finiteDimensional.tendsto mid).eventually
        (eventually_ge_nhds (strictMid r))
    exact Filter.eventually_all.mpr close
  have affineSpanTop := H.convex_body.interior_nonempty_iff_affineSpan_eq_top.mp ⟨mid,interiorPoint⟩
  have span := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ affineSpanTop
  have dimension : Module.finrank ℝ (vectorSpan ℝ H.body) = Fintype.card s.Coord + 1 := by
    rw [span,finrank_top]
    change Module.finrank ℝ (ℝ × (s.Coord → ℝ)) = _
    simp [Module.finrank_prod,add_comm]
  obtain ⟨first,last,left,right⟩ := slab.exists_end_vertices_at atZero atOne
  have compact := slab.compact_capped (roof:ℝ)
  have hull := H.finite_vertex_hull compact
  have walls : Fintype.card Transverse.Wall = 3 := by decide
  have count := H.facet_count_le
  change (Halfspaces.geometricFacets H.body).ncard ≤ Fintype.card (f.Row ⊕ Transverse.Wall) at count
  rw [Fintype.card_sum,walls,FoldedRows.row_count] at count
  exact ⟨roof,compact,hull.1,hull.2,dimension,count,objective_range hm left right,
    ⟨first,last,left,right⟩,fun _ _ => walk_cost hm large hard⟩

end HirschJournal.FoldedCap

