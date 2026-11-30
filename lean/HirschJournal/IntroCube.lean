import HirschJournal.Join
import HirschJournal.PaddingFacets
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.InformationTheory.Hamming

/-!
# Introduction. The cube

The geometric edge graph of the unit cube changes one binary coordinate at
a time. Its metric counts the differing coordinates and its diameter is the
dimension. The two bounds on each coordinate are exactly its facets.
-/

noncomputable section

open Set HirschNative

namespace HirschJournal.IntroCube

def rows (d : ℕ) : Halfspaces (Fin d → ℝ) (Fin d × Bool) where
  normal
    | (i, false) => LinearMap.proj i
    | (i, true) => -LinearMap.proj i
  bound
    | (_, false) => 0
    | (_, true) => -1

private theorem bounded {d : ℕ} {x : Fin d → ℝ} :
    x ∈ (rows d).body ↔ ∀ i, x i ∈ Icc (0 : ℝ) 1 := by
  constructor
  · intro h i
    exact ⟨h (i, false), neg_le_neg_iff.mp (h (i, true))⟩
  · rintro h ⟨i, b⟩
    cases b
    · exact (h i).1
    · exact neg_le_neg (h i).2

/-- Introduction. A geometric cube vertex is exactly a binary vector. -/
theorem vertices {d : ℕ} {x : Fin d → ℝ} :
    x ∈ (rows d).body.extremePoints ℝ ↔ ∀ i, x i = 0 ∨ x i = 1 := by
  have body : (rows d).body = univ.pi (fun _ : Fin d => Icc (0 : ℝ) 1) := by
    ext v
    simpa only [mem_univ_pi] using (bounded (x := v))
  rw [body, extremePoints_pi]
  simp

private theorem witnesses (d : ℕ) : PaddingFacets.Witnesses (rows d) := by
  refine ⟨⟨fun _ => 1/2, ?_⟩, ?_⟩
  · rintro ⟨i, b⟩
    cases b <;> norm_num [rows, LinearMap.proj_apply, LinearMap.neg_apply]
  · rintro ⟨i, b⟩
    let x (j : Fin d) : ℝ := if j = i then (if b then 1 else 0) else 1/2
    refine ⟨x, bounded.mpr (fun j => ?_), ?_⟩
    · by_cases hj : j = i <;> cases b <;> norm_num [x, hj]
    · rintro ⟨j, side⟩
      by_cases eq : j = i <;> cases b <;> cases side <;>
        norm_num [rows, LinearMap.proj_apply, LinearMap.neg_apply, x, eq]

/-- Introduction. Fixing any coordinate to either endpoint gives a facet;
these faces exhaust the facets, each exactly once. -/
def facetEquiv (d : ℕ) : (Fin d × Bool) ≃ Halfspaces.geometricFacets (rows d).body :=
  PaddingFacets.facetEquiv (rows d) (witnesses d)

theorem facet_count (d : ℕ) : (Halfspaces.geometricFacets (rows d).body).ncard = 2*d := by
  rw [PaddingFacets.facet_count _ (witnesses d)]
  simp [Nat.mul_comm]

/-- Introduction. The facet indexed by a coordinate and a side fixes the
coordinate to that endpoint. Its dimension is one less than the cube's. -/
theorem coordinate_facet {d : ℕ} (i : Fin d) (side : Bool) :
    (facetEquiv d (i, side)).val = {x ∈ (rows d).body | x i = (if side then 1 else 0)} ∧
    Module.finrank ℝ (vectorSpan ℝ (facetEquiv d (i, side)).val) = d-1 := by
  constructor
  · change PaddingFacets.wall (rows d) (i, side) = _
    cases side
    · rfl
    · ext x
      change (x ∈ (rows d).body ∧ -x i = -1) ↔ (x ∈ (rows d).body ∧ x i = 1)
      simp
  · have dim := (facetEquiv d (i, side)).property.2.2.2
    rw [PaddingFacets.full_span _ (witnesses d), finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at dim
    omega

abbrev Vertex (d : ℕ) := (rows d).body.extremePoints ℝ
abbrev graph (d : ℕ) := edgeGraph (rows d).body

private def changed {d : ℕ} (u v : Vertex d) := Finset.univ.filter fun i => u.val i ≠ v.val i

private theorem mem_changed {d : ℕ} {u v : Vertex d} {i} :
    i ∈ changed u v ↔ u.val i ≠ v.val i := by simp [changed]

private theorem face_dimension {d : ℕ} {u v : Vertex d} {F : Set (Fin d → ℝ)}
    (cv : Convex ℝ F) (ex : IsExtreme ℝ (rows d).body F) (hu : u.val ∈ F) (hv : v.val ∈ F) :
    (changed u v).card ≤ Module.finrank ℝ (vectorSpan ℝ F) := by
  let middle := (1/2 : ℝ) • u.val + (1/2 : ℝ) • v.val
  have inside : middle ∈ F := cv hu hv (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num) (by norm_num)
  let e : ↥(changed u v) ↪ Fin d := ⟨Subtype.val, Subtype.val_injective⟩
  have parallel (dir : ↥(changed u v) → ℝ) : Coordinate.extend e dir ∈ vectorSpan ℝ F := by
    apply (rows d).direction_mem_span ex inside
    rintro ⟨i, b⟩ hit
    have left := bounded.mp u.property.1 i
    have right := bounded.mp v.property.1 i
    have same : u.val i = v.val i := by
      cases b
      · change 1/2 * u.val i + 1/2 * v.val i = 0 at hit
        linarith [left.1, right.1]
      · change -(1/2 * u.val i + 1/2 * v.val i) = -1 at hit
        linarith [left.2, right.2]
    have zero := Coordinate.extend_outside e dir (j := i) (by
      rintro ⟨j, rfl⟩
      exact mem_changed.mp j.property same)
    cases b
    · exact zero
    · change -(Coordinate.extend e dir i) = 0
      simp [zero]
  let embed := (Coordinate.extend e).codRestrict (vectorSpan ℝ F) parallel
  have inj : Function.Injective embed := by
    intro a b eq
    have he := congrArg Subtype.val eq
    funext i
    exact (Coordinate.extend_at e a i).symm.trans ((congrFun he (e i)).trans (Coordinate.extend_at e b i))
  simpa using LinearMap.finrank_le_finrank_of_injective inj

private theorem edge_of_one {d : ℕ} (u v : Vertex d) (i : Fin d)
    (diff : u.val i ≠ v.val i) (others : ∀ j, j ≠ i → u.val j = v.val j) : (graph d).Adj u v := by
  let A := rows d
  let T := {r : Fin d × Bool | r.1 ≠ i ∧ A.normal r u.val = A.bound r}
  let F := {p ∈ A.body | ∀ r ∈ T, A.normal r p = A.bound r}
  have first : u.val ∈ F := ⟨u.property.1, fun _ hr => hr.2⟩
  have last : v.val ∈ F := by
    refine ⟨v.property.1, ?_⟩
    rintro ⟨j, b⟩ hr
    have eq := others j hr.1
    cases b
    · exact eq.symm.trans hr.2
    · exact (congrArg Neg.neg eq.symm).trans hr.2
  have exposed : IsExposed ℝ A.body F := A.equalities_exposed u.property.1 first.2
  have fixed (j : Fin d) (ne : j ≠ i) (p : Fin d → ℝ) (hp : p ∈ F) : p j = u.val j := by
    rcases vertices.mp u.property j with zero | one
    · exact (hp.2 (j, false) ⟨ne, zero⟩).trans zero.symm
    · have eq := hp.2 (j, true) ⟨ne, congrArg Neg.neg one⟩
      change -p j = -1 at eq
      exact (neg_inj.mp eq).trans one.symm
  let axis := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp (vectorSpan ℝ F).subtype
  have inj : Function.Injective axis := by
    intro a b equal
    apply Subtype.ext
    funext j
    by_cases hi : j = i
    · subst j
      exact equal
    · let proj := LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j
      have constant := Halfspaces.linear_constant_on_span proj (s := F) (b := u.val j) (fixed j hi)
      have za : a.val j = 0 := constant a.property
      have zb : b.val j = 0 := constant b.property
      exact za.trans zb.symm
  have upper : Module.finrank ℝ (vectorSpan ℝ F) ≤ 1 := by
    simpa using LinearMap.finrank_le_finrank_of_injective inj
  have lower := face_dimension (exposed.convex A.convex_body) exposed.isExtreme first last
  have pos := Finset.card_pos.mpr ⟨i, mem_changed.mpr diff⟩
  exact ⟨fun eq => diff (congrArg (fun v : Vertex d => v.val i) eq), F, exposed.convex A.convex_body,
    exposed.isExtreme, by omega, first, last⟩

/-- Introduction. A geometric cube edge changes exactly one coordinate. -/
theorem adjacent_iff {d : ℕ} (u v : Vertex d) : (graph d).Adj u v ↔ hammingDist u.val v.val = 1 := by
  constructor
  · rintro ⟨different, F, cv, ex, dimension, hu, hv⟩
    have upper := face_dimension cv ex hu hv
    have pos := hammingDist_pos.mpr (fun eq => different (Subtype.ext eq))
    change 0 < (changed u v).card at pos
    change (changed u v).card = 1
    omega
  · intro one
    obtain ⟨i, only⟩ := Finset.card_eq_one.mp (show (changed u v).card = 1 from one)
    have eq (j : Fin d) : u.val j ≠ v.val j ↔ j = i := by
      rw [← mem_changed, only, Finset.mem_singleton]
    exact edge_of_one u v i ((eq i).mpr rfl) (fun j hj => not_not.mp (mt (eq j).mp hj))

/-- Change one differing coordinate to its destination value. The remaining
set of differences loses exactly that coordinate. -/
private theorem step {d : ℕ} (u v : Vertex d) {i : Fin d} (hi : i ∈ changed u v) :
    ∃ z : Vertex d, (graph d).Adj u z ∧ changed z v = (changed u v).erase i := by
  classical
  let value := Function.update u.val i (v.val i)
  have binary (j : Fin d) : value j = 0 ∨ value j = 1 := by
    by_cases hj : j = i
    · subst j
      simpa [value] using vertices.mp v.property i
    · simpa [value, hj] using vertices.mp u.property j
  let z : Vertex d := ⟨value, vertices.mpr binary⟩
  refine ⟨z, edge_of_one u z i ?_ ?_, ?_⟩
  · simpa [z, value] using mem_changed.mp hi
  · intro j hj
    simp [z, value, hj]
  · ext j
    by_cases hj : j = i
    · subst j
      simp [changed, z, value]
    · simp [changed, z, value, hj]

private theorem shortest_candidate {d : ℕ} (u v : Vertex d) :
    ∃ w : (graph d).Walk u v, w.length = hammingDist u.val v.val := by
  generalize num : hammingDist u.val v.val = n
  induction n generalizing u with
  | zero =>
    have equal : u = v := Subtype.ext (hammingDist_eq_zero.mp num)
    subst u
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    change (changed u v).card = n+1 at num
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (changed u v).card by omega)
    obtain ⟨z, adj, erased⟩ := step u v hi
    have next : hammingDist z.val v.val = n := by
      change (changed z v).card = n
      rw [erased, Finset.card_erase_of_mem hi, num]
      omega
    obtain ⟨tail, length⟩ := ih z next
    exact ⟨tail.cons adj, by simp [length]⟩

private theorem walk_lower {d : ℕ} {u v : Vertex d} (w : (graph d).Walk u v) :
    hammingDist u.val v.val ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c adj tail ih =>
    have tri := hammingDist_triangle a.val b.val c.val
    rw [(adjacent_iff a b).mp adj] at tri
    simpa [add_comm] using tri.trans (Nat.add_le_add_left ih 1)

/-- Introduction. The edge distance between two cube vertices is their
number of differing coordinates. -/
theorem distance {d : ℕ} (u v : Vertex d) : (graph d).dist u v = hammingDist u.val v.val := by
  obtain ⟨candidate, len⟩ := shortest_candidate u v
  have upper := SimpleGraph.dist_le candidate
  rw [len] at upper
  obtain ⟨best, bestLength⟩ := candidate.reachable.exists_walk_length_eq_dist
  exact le_antisymm upper (bestLength ▸ walk_lower best)

/-- Introduction. Opposite cube vertices attain the diameter d. This
also covers the singleton cube in dimension zero. -/
theorem diameter (d : ℕ) : (graph d).diam = d := by
  let zero : Vertex d := ⟨fun _ => 0, vertices.mpr fun _ => Or.inl rfl⟩
  let one : Vertex d := ⟨fun _ => 1, vertices.mpr fun _ => Or.inr rfl⟩
  let _ : Nonempty (Vertex d) := ⟨zero⟩
  have all (u v : Vertex d) : (graph d).dist u v ≤ d := by
    rw [distance]
    simpa using (hammingDist_le_card_fintype (x := u.val) (y := v.val))
  have bounded : (graph d).ediam ≤ (d : ℕ∞) := by
    apply SimpleGraph.ediam_le_of_edist_le
    intro u v
    obtain ⟨w, len⟩ := shortest_candidate u v
    have h : w.length ≤ d := len ▸ (distance u v ▸ all u v)
    exact w.edist_le.trans (by exact_mod_cast h)
  have opposite : (graph d).dist zero one = d := by
    rw [distance]
    simp [hammingDist, zero, one]
  obtain ⟨u, v, far⟩ := (graph d).exists_dist_eq_diam
  have finite : (graph d).ediam ≠ ⊤ := ne_top_of_le_ne_top (by simp) bounded
  exact le_antisymm (far ▸ all u v) (opposite.ge.trans (SimpleGraph.dist_le_diam finite))

end HirschJournal.IntroCube
