import HirschJournal.FoldedCap
import HirschJournal.RationalApproximation

/-!
# Appendix B. The simple rational folded polytope

The two time inequalities retain their rational coefficients. Pulling a
walk through both perturbations preserves each whole cell of its endpoint
interval, including cells with an endpoint at a knot.
-/

noncomputable section

open Set Filter AffineMap HirschNative
open HirschJournal.RationalApproximation HirschJournal.RelaxedFaces
open scoped Topology

namespace HirschJournal.FoldedRational

/-- Time is the first coordinate in the standard coordinate basis. -/
def coordinates (I : Type) : HirschNative.Point I ≃ₗ[ℝ] (Option I → ℝ) where
  toFun p := fun j => j.elim p.1 p.2
  invFun a := (a none, fun i => a (some i))
  left_inv _ := rfl
  right_inv _ := funext fun j => by cases j <;> rfl
  map_add' _ _ := funext fun j => by cases j <;> rfl
  map_smul' _ _ := funext fun j => by cases j <;> rfl

def basis (I : Type) [Fintype I] : Module.Basis (Option I) ℝ (HirschNative.Point I) :=
  Module.Basis.ofEquivFun (coordinates I)

theorem coord_read {I : Type} [Fintype I] (j : Option I) (p : HirschNative.Point I) :
    (basis I).coord j p = (coordinates I p) j := by
  change (basis I).equivFun p j = _
  rw [basis, Module.Basis.equivFun_ofEquivFun]

private theorem basis_time {I : Type} [Fintype I] [DecidableEq I] (j : Option I) :
    (basis I j).1 = if j = none then 1 else 0 := by
  have atTime := coord_read (I := I) none (basis I j)
  change (basis I).coord none (basis I j) = (basis I j).1 at atTime
  rw [← atTime, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- The full set of folded cell boundaries, with both end times included. -/
def knots (m : ℕ) : Finset ℝ := by
  classical
  exact (Finset.range (m+1)).image fun j : ℕ => (j : ℝ) / m

private theorem mem_knots {m j : ℕ} (bound : j ≤ m) : (j : ℝ)/m ∈ knots m := by
  classical
  exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩

/-- Appendix B. The old images enclose every whole cell enclosed by the
new endpoints, even if the old times occur in reverse order. -/
theorem cellCost_mono {m D : ℕ} (hm : 0 < m) {x y X Y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hX : X ∈ Icc 0 1) (hY : Y ∈ Icc 0 1)
    (left : ∀ c ∈ knots m, (x ≤ c → X ≤ c) ∧ (c ≤ x → c ≤ X))
    (right : ∀ c ∈ knots m, (y ≤ c → Y ≤ c) ∧ (c ≤ y → c ≤ Y)) :
    FoldedCap.cellCost m D x y ≤ FoldedCap.cellCost m D X Y := by
  classical
  let cells (a b : ℝ) := (Finset.range m).filter fun j : ℕ => a ≤ (j : ℝ)/m ∧ ((j+1 : ℕ) : ℝ)/m ≤ b
  have incl : cells (min x y) (max x y) ⊆ cells (min X Y) (max X Y) := by
    intro j hj
    obtain ⟨hjm, lo, hi⟩ := Finset.mem_filter.mp hj
    have lKnot := mem_knots (Nat.le_of_lt (Finset.mem_range.mp hjm))
    have rKnot := mem_knots (Nat.succ_le_of_lt (Finset.mem_range.mp hjm))
    refine Finset.mem_filter.mpr ⟨hjm, ?_⟩
    rcases le_total x y with ordered | ordered
    · rw [min_eq_left ordered] at lo
      rw [max_eq_right ordered] at hi
      exact ⟨(min_le_left ..).trans ((left _ lKnot).1 lo), ((right _ rKnot).2 hi).trans (le_max_right ..)⟩
    · rw [min_eq_right ordered] at lo
      rw [max_eq_left ordered] at hi
      exact ⟨(min_le_right ..).trans ((right _ lKnot).1 lo), ((left _ rKnot).2 hi).trans (le_max_left ..)⟩
  have cost (a b : ℝ) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
      FoldedCap.cellCost m D a b = (cells (min a b) (max a b)).card * D := by
    rw [FoldedCap.cellCost, ← FoldedCells.whole_cells hm (le_min ha.1 hb.1) (min_le_max) (max_le ha.2 hb.2)]
  rw [cost _ _ hx hy, cost _ _ hX hY]
  exact Nat.mul_le_mul_right D (Finset.card_le_card incl)

variable {Γ : Type} {h : ℕ}
abbrev Row (s : System Γ h) (m : ℕ) := (Fin m × s.Row) ⊕ Transverse.Wall
abbrev Data (s : System Γ h) (m : ℕ) := Row s m × Option (Option s.Coord) → ℚ
abbrev realization (s : System Γ h) (m : ℕ) (u : Data s m) :=
  coefficientSystem (basis s.Coord) (fun k => (u k : ℝ))

/-- The two fixed rows impose zero and one as the end times. -/
def timeRows (s : System Γ h) (m : ℕ) : Finset (Row s m) := by
  classical
  exact {.inr .low, .inr .high}

/-- Rational coefficients of the two time rows. Only their entries are used. -/
def timeData (s : System Γ h) (m : ℕ) : Data s m
  | (.inr .low, some none) => 1
  | (.inr .high, none) | (.inr .high, some none) => -1
  | _ => 0

private theorem isTime {s : System Γ h} {m : ℕ} {i : Row s m} :
    i ∈ timeRows s m ↔ i = .inr .low ∨ i = .inr .high := by
  classical
  simp [timeRows]

private theorem time_rows_rational (s : System Γ h) {m : ℕ} (hm : 0 < m) (M roof : ℝ) :
    let A := FoldedCap.capped s m hm M roof
    ∀ i ∈ timeRows s m, ∀ k, (timeData s m (i, k) : ℝ) = coefficients (basis s.Coord) A (i, k) := by
  classical
  intro A i hi k
  rcases isTime.mp hi with rfl | rfl
  · cases k with
    | none => norm_num [timeData, coefficients, A, FoldedCap.capped, Transverse.capped]
    | some k =>
      change (timeData s m (.inr .low, some k) : ℝ) = (basis s.Coord k).1
      rw [basis_time]
      cases k <;> norm_num [timeData]
  · cases k with
    | none => norm_num [timeData, coefficients, A, FoldedCap.capped, Transverse.capped]
    | some k =>
      change (timeData s m (.inr .high, some k) : ℝ) = -(basis s.Coord k).1
      rw [basis_time]
      cases k <;> norm_num [timeData]

private theorem one_fixed (s : System Γ h) {m : ℕ} (hm : 0 < m) (M roof : ℝ) (x : Point s.Coord)
    (i : Row s m) (hi : i ∈ timeRows s m) :
    let A := FoldedCap.capped s m hm M roof
    A.normal i x = A.bound i → A.normal i ≠ 0 ∧ ∀ j ∈ timeRows s m, A.normal j x = A.bound j → j = i := by
  intro A hit
  have nonzero : (LinearMap.fst ℝ ℝ (s.Coord → ℝ)) ≠ 0 := by
    intro eq
    have one := LinearMap.congr_fun eq ((1 : ℝ), (0 : s.Coord → ℝ))
    norm_num at one
  rcases isTime.mp hi with rfl | rfl
  · refine ⟨nonzero, fun j hj same => ?_⟩
    rcases isTime.mp hj with rfl | rfl
    · rfl
    · change x.1 = 0 at hit
      change -x.1 = -1 at same
      exfalso
      linarith
  · refine ⟨neg_ne_zero.mpr nonzero, fun j hj same => ?_⟩
    rcases isTime.mp hj with rfl | rfl
    · change -x.1 = -1 at hit
      change x.1 = 0 at same
      exfalso
      linarith
    · rfl

private theorem interval_of_time_rows {s : System Γ h} {m : ℕ} (hm : 0 < m) {M roof : ℝ}
    (u : Data s m) (held : ∀ i ∈ timeRows s m, ∀ k, u (i, k) = timeData s m (i, k))
    {p : Point s.Coord} (hp : p ∈ (realization s m u).body) : p.1 ∈ Icc (0 : ℝ) 1 := by
  let A := FoldedCap.capped s m hm M roof
  have row (i : Row s m) (hi : i ∈ timeRows s m) :
      (realization s m u).normal i = A.normal i ∧ (realization s m u).bound i = A.bound i := by
    have read (k) : (u (i, k) : ℝ) = coefficients (basis s.Coord) A (i, k) := by
      rw [held i hi k]
      exact time_rows_rational s hm M roof i hi k
    have recover := coefficientSystem_coefficients (basis s.Coord) A
    constructor
    · calc
        _ = (coefficientSystem (basis s.Coord) (coefficients (basis s.Coord) A)).normal i := by
          simp only [realization, coefficientSystem, read]
        _ = _ := congrArg (fun H => Halfspaces.normal H i) recover
    · exact read none
  obtain ⟨ln, lb⟩ := row (.inr .low) (isTime.mpr (Or.inl rfl))
  obtain ⟨hn, hb⟩ := row (.inr .high) (isTime.mpr (Or.inr rfl))
  have left := hp (.inr .low)
  have right := hp (.inr .high)
  rw [ln, lb] at left
  rw [hn, hb] at right
  exact ⟨left, neg_le_neg_iff.mp right⟩

/-- Appendix B. Transport the folded sequence bound through any vertex map
that preserves face dimensions and both sides of the knots. -/
theorem transferred_cost {s : System Γ h} {m e D : ℕ} (hm : 0 < m) {M roof : ℝ}
    (large : FoldedRows.LargeEnough m M s.rows)
    (hard : ∀ (part : Passage) (path : System.PathAt (e+1) s part),
      part.Crosses path.time ⟨0, 1, zero_lt_one⟩ → D ≤ part.breakCount path.breaks)
    (Q : Halfspaces (Point s.Coord) (Row s m)) (unit : ∀ p ∈ Q.body, p.1 ∈ Icc (0 : ℝ) 1)
    (transfer : PreservesFaces (FoldedCap.capped s m hm M roof) Q
      (LinearMap.fst ℝ ℝ _) (knots m))
    (x y : Q.body.extremePoints ℝ)
    (walk : (PrescribedSizes.faceMoves Q.body e).Walk x y) :
    FoldedCap.cellCost m D x.val.1 y.val.1 ≤ walk.length := by
  obtain ⟨φ, tracks, faces⟩ := transfer
  let A := FoldedCap.capped s m hm M roof
  let nodes (j : Fin (walk.length+1)) : A.body :=
    ⟨(φ (walk.getVert j.val)).val, (φ (walk.getVert j.val)).property.1⟩
  have bound := FoldedCap.sequence_cost hm large hard nodes (by
    intro i
    obtain ⟨F, convex, extreme, dim, start, finish⟩ := (walk.adj_getVert_succ i.isLt).2
    obtain ⟨G, cv, ex, d, lands⟩ := faces F convex extreme ⟨_, start⟩
    exact ⟨G, cv, ex, d.trans dim, lands _ start, lands _ finish⟩)
  have oldUnit (p : A.body.extremePoints ℝ) : p.val.1 ∈ Icc (0 : ℝ) 1 :=
    ((slabSystem (FoldedRows.system s m hm M).rows (FoldedRows.system s m hm M).floors).mem_capped.mp p.property.1).2.1
  have compares := cellCost_mono (D := D) hm (unit x.val x.property.1) (unit y.val y.property.1)
    (oldUnit (φ x)) (oldUnit (φ y)) (tracks x).2 (tracks y).2
  apply compares.trans
  simpa only [nodes, Fin.val_zero, Fin.val_last, SimpleGraph.Walk.getVert_zero,
    SimpleGraph.Walk.getVert_length] using bound

/-- Appendix B. Exhibit both perturbations of the capped fold together.
The intermediate polytope keeps the normals and strictly relaxes every
non-time bound. Both vertex maps preserve faces and knot sides. -/
theorem exists_folded_perturbations (s : System Γ h) {m : ℕ} (hm : 0 < m) (M : ℝ) :
    ∃ (roof : ℕ) (z : s.Coord → ℝ) (u : Data s m),
      let A := FoldedCap.capped s m hm M roof
      let Q := realization s m u
      let ends : Finset (Point s.Coord) := by classical exact {(0, z), (1, z)}
      (∀ i ∈ timeRows s m, ∀ k, u (i, k) = timeData s m (i, k)) ∧
      IsCompact Q.body ∧ (∀ i, Q.bound i < Q.normal i (1/2, z)) ∧
      (∀ x ∈ ends, x ∈ Q.body) ∧ SimpleRows Q ∧
      PreservesFaces A Q (LinearMap.fst ℝ ℝ _) (knots m) ∧
      OutwardRelaxation A Q (timeRows s m) (1/2, z) ends (LinearMap.fst ℝ ℝ _) (knots m) := by
  classical
  obtain ⟨roof, z, strict, lower, upper⟩ := FoldedCap.exists_strict_anchors s m hm M
  let A := FoldedCap.capped s m hm M roof
  let a := coefficients (basis s.Coord) A
  have recover : coefficientSystem (basis s.Coord) a = A := coefficientSystem_coefficients _ _
  let ends : Finset (Point s.Coord) := {(0, z), (1, z)}
  have endFeasible (p : Point s.Coord) (hp : p ∈ ends) : p ∈ A.body := by
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact lower
    · exact Finset.mem_singleton.mp h ▸ upper
  have compact := (slabSystem (FoldedRows.system s m hm M).rows (FoldedRows.system s m hm M).floors).compact_capped (roof : ℝ)
  obtain ⟨u, held, hc, center, anchors, simple, preserves, mid⟩ := rational_simple_approximation (basis s.Coord) a
    (timeRows s m) (timeData s m) (time_rows_rational s hm M roof)
    (fun x i hi => by rw [recover]; exact one_fixed s hm M roof x i hi)
    (recover ▸ compact) (center := (1/2, z)) (fun i => by rw [recover]; exact strict i)
    ends (fun p hp => recover ▸ endFeasible p hp) (LinearMap.fst ℝ ℝ _) (knots m)
  rw [recover] at preserves mid
  exact ⟨roof, z, u, held, hc, center, anchors, simple, preserves, mid⟩

/-- The geometric bounds shared by both intermediate and rational realizations. -/
structure Bounds (s : System Γ h) (m e D : ℕ) (Q : Halfspaces (Point s.Coord) (Row s m)) : Prop where
  compact : IsCompact Q.body
  vertices : (Q.body.extremePoints ℝ).Finite
  hull : convexHull ℝ (Q.body.extremePoints ℝ) = Q.body
  full : Module.finrank ℝ (vectorSpan ℝ Q.body) = Fintype.card s.Coord + 1
  facets : (Halfspaces.geometricFacets Q.body).ncard ≤ m*Fintype.card s.Row + 3
  simple : ∀ v : Q.body.extremePoints ℝ, {F ∈ Halfspaces.geometricFacets Q.body | v.val ∈ F}.ncard =
    Fintype.card s.Coord + 1
  range_eq : Prod.fst '' Q.body = Icc 0 1
  cost : ∀ x y : Q.body.extremePoints ℝ, ∀ walk : (PrescribedSizes.faceMoves Q.body e).Walk x y,
    FoldedCap.cellCost m D x.val.1 y.val.1 ≤ walk.length

private theorem bounds_of_transfer (s : System Γ h) {m e D : ℕ} (hm : 0 < m) {M roof : ℝ}
    (large : FoldedRows.LargeEnough m M s.rows)
    (hard : ∀ (part : Passage) (path : System.PathAt (e+1) s part),
      part.Crosses path.time ⟨0, 1, zero_lt_one⟩ → D ≤ part.breakCount path.breaks)
    (Q : Halfspaces (Point s.Coord) (Row s m)) (z : s.Coord → ℝ) (hc : IsCompact Q.body)
    (center : ∀ i, Q.bound i < Q.normal i (1/2, z)) (lo : (0, z) ∈ Q.body) (hi : (1, z) ∈ Q.body)
    (unit : ∀ p ∈ Q.body, p.1 ∈ Icc (0 : ℝ) 1) (simple : SimpleRows Q)
    (preserves : PreservesFaces (FoldedCap.capped s m hm M roof) Q (LinearMap.fst ℝ ℝ _) (knots m)) :
    Bounds s m e D Q := by
  have span : vectorSpan ℝ Q.body = ⊤ := by
    apply top_unique
    intro d _
    apply Q.direction_mem_span (IsExtreme.refl ℝ _) (show (1/2, z) ∈ Q.body from fun i => (center i).le)
    intro i eq
    exact ((center i).ne' eq).elim
  have dimension : Module.finrank ℝ (Point s.Coord) = Fintype.card s.Coord + 1 := by
    simp [Point, Module.finrank_prod, add_comm]
  have hull := Q.finite_vertex_hull hc
  have rows : Fintype.card (Row s m) = m * Fintype.card s.Row + 3 := by
    change Fintype.card ((Fin m × s.Row) ⊕ Transverse.Wall) = _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, show Fintype.card Transverse.Wall = 3 by decide]
  refine ⟨hc, hull.1, hull.2, ?_, Q.facet_count_le.trans_eq rows, ?_, ?_,
    transferred_cost hm large hard Q unit preserves⟩
  · rw [span, finrank_top, dimension]
  · intro v
    obtain ⟨B, solves, tight⟩ := simple v
    rw [← dimension, ← solves]
    apply incident_facet_count
    · exact solves.symm ▸ v.property.1
    · exact solves.symm ▸ tight
  · apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      exact unit p hp
    · intro t ht
      exact ⟨lineMap (0, z) (1, z) t, Q.convex_body.lineMap_mem lo hi ht,
        by simp [fst_lineMap, lineMap_apply_ring]⟩

/-- Appendix B. The explicitly witnessed outward relaxation and its
rational approximation have the same row labels, dimension, objective
range and folded lower bound on all low-dimensional-face walks. -/
theorem exists_folded_pair (s : System Γ h) {m e D : ℕ} (hm : 0 < m) {M : ℝ}
    (large : FoldedRows.LargeEnough m M s.rows)
    (hard : ∀ (part : Passage) (path : System.PathAt (e+1) s part),
      part.Crosses path.time ⟨0, 1, zero_lt_one⟩ → D ≤ part.breakCount path.breaks) :
    ∃ (roof : ℕ) (b' : Row s m → ℝ) (u : Data s m),
      let A := FoldedCap.capped s m hm M roof
      let middle := system A.normal b'
      let Q := realization s m u
      (∀ i ∈ timeRows s m, b' i = A.bound i) ∧
      (∀ i ∉ timeRows s m, ∃ δ : ℚ, δ < 0 ∧ b' i = (δ : ℝ) + A.bound i) ∧
      Bounds s m e D middle ∧ Bounds s m e D Q ∧
      PreservesFaces A middle (LinearMap.fst ℝ ℝ _) (knots m) ∧
      PreservesFaces middle Q (LinearMap.fst ℝ ℝ _) (knots m) := by
  classical
  obtain ⟨roof, z, u, held, hc, center, anchors, simple, preserves, middle⟩ := exists_folded_perturbations s hm M
  let A := FoldedCap.capped s m hm M roof
  obtain ⟨b', fixedBounds, outward, midCompact, midCenter, midAnchors, midSimple, first, last⟩ := middle
  let mid := system A.normal b'
  have unit (p : Point s.Coord) (hp : p ∈ mid.body) : p.1 ∈ Icc (0 : ℝ) 1 := by
    have lo := hp (.inr .low)
    have hi := hp (.inr .high)
    change b' (.inr .low) ≤ p.1 at lo
    change b' (.inr .high) ≤ -p.1 at hi
    have lowEq : b' (Sum.inr .low : Row s m) = 0 := fixedBounds _ (isTime.mpr (Or.inl rfl))
    have highEq : b' (Sum.inr .high : Row s m) = -1 := fixedBounds _ (isTime.mpr (Or.inr rfl))
    exact ⟨lowEq.ge.trans lo, neg_le_neg_iff.mp (highEq.ge.trans hi)⟩
  have lowAnchor : (0, z) ∈ ({(0, z), (1, z)} : Finset (Point s.Coord)) := by simp
  have highAnchor : (1, z) ∈ ({(0, z), (1, z)} : Finset (Point s.Coord)) := by simp
  refine ⟨roof, b', u, fixedBounds, outward, ?_, ?_, first, last⟩
  · exact bounds_of_transfer s hm large hard mid z midCompact midCenter (midAnchors _ lowAnchor)
      (midAnchors _ highAnchor) unit midSimple first
  · exact bounds_of_transfer s hm large hard _ z hc center (anchors _ (by simp)) (anchors _ (by simp))
      (fun _ hp => interval_of_time_rows (M := M) (roof := roof) hm u held hp) simple preserves

/-- Appendix B. The rational folded realization has the same labeled rows
as the real capped fold. Its objective image is the unit interval and each
walk of genuine vertices in small faces pays for every enclosed cell. -/
theorem exists_folded_polytope (s : System Γ h) {m e D : ℕ} (hm : 0 < m) {M : ℝ}
    (large : FoldedRows.LargeEnough m M s.rows)
    (hard : ∀ (part : Passage) (path : System.PathAt (e+1) s part),
      part.Crosses path.time ⟨0, 1, zero_lt_one⟩ → D ≤ part.breakCount path.breaks) :
    ∃ (roof : ℕ) (u : Data s m), let Q := realization s m u
      PreservesFaces (FoldedCap.capped s m hm M roof) Q (LinearMap.fst ℝ ℝ _) (knots m) ∧
      IsCompact Q.body ∧ (Q.body.extremePoints ℝ).Finite ∧ convexHull ℝ (Q.body.extremePoints ℝ) = Q.body ∧
      Module.finrank ℝ (vectorSpan ℝ Q.body) = Fintype.card s.Coord + 1 ∧
      (Halfspaces.geometricFacets Q.body).ncard ≤ m*Fintype.card s.Row + 3 ∧
      (∀ v : Q.body.extremePoints ℝ, {F ∈ Halfspaces.geometricFacets Q.body | v.val ∈ F}.ncard =
        Fintype.card s.Coord + 1) ∧
      (∀ v : Q.body.extremePoints ℝ, ∃ r : Option s.Coord → ℚ, ∀ i, coordinates _ v.val i = (r i : ℝ)) ∧
      Prod.fst '' Q.body = Icc 0 1 ∧ ∀ x y : Q.body.extremePoints ℝ,
        ∀ walk : (PrescribedSizes.faceMoves Q.body e).Walk x y, FoldedCap.cellCost m D x.val.1 y.val.1 ≤ walk.length := by
  obtain ⟨roof, _, u, _, _, _, shape, first, last⟩ := exists_folded_pair s hm large hard
  refine ⟨roof, u, first.trans last, shape.compact, shape.vertices, shape.hull, shape.full,
    shape.facets, shape.simple, ?_, shape.range_eq, shape.cost⟩
  intro v
  obtain ⟨r, rat⟩ := rational_vertex_coordinates (basis s.Coord) u v
  exact ⟨r, fun i => (coord_read i v.val).symm.trans (rat i)⟩

end HirschJournal.FoldedRational
