import HirschJournal.PaddingFacets

/-!
# The rational simplex for product padding (Appendix B)

The vertices are the origin and the standard unit vectors. Each misses exactly
its opposite facet. The barycentric coordinates prove the vertex list complete.
-/

noncomputable section

open Set HirschNative
open scoped BigOperators

namespace HirschJournal.SimplexFactor

/-- The nonnegative coordinate halfspaces and the upper bound one on their sum. -/
def rows (d : ℕ) : Halfspaces (Fin d → ℝ) (Option (Fin d)) where
  normal
    | none => -(∑ i, LinearMap.proj i)
    | some i => LinearMap.proj i
  bound
    | none => -1
    | some _ => 0

def node {d : ℕ} : Option (Fin d) → Fin d → ℝ
  | none => 0
  | some i => Pi.single i 1

theorem mem_body {d : ℕ} {x : Fin d → ℝ} :
    x ∈ (rows d).body ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := by
  have r : (rows d).normal none x = -(∑ i, x i) := by simp [rows,LinearMap.sum_apply]
  constructor
  · intro h
    exact ⟨fun i => h (some i),by have ht := h none; rw [r] at ht; change -1 ≤ _ at ht; linarith⟩
  · rintro ⟨each,sum⟩ (_|i)
    · rw [r]; exact neg_le_neg sum
    · exact each i

theorem node_mem {d : ℕ} (i : Option (Fin d)) : node i ∈ (rows d).body := by
  rw [mem_body]
  cases i with
  | none => simp [node]
  | some i => simp [node,Pi.single_apply]; intros; split <;> norm_num

theorem node_tight {d : ℕ} (i j : Option (Fin d)) :
    (rows d).normal j (node i) = (rows d).bound j ↔ j ≠ i := by
  cases i <;> cases j <;> simp [rows,node,LinearMap.sum_apply,Pi.single_apply]

theorem witnesses (d : ℕ) (hd : 0 < d) : PaddingFacets.Witnesses (rows d) := by
  apply PaddingFacets.witnesses_of_separation
  · exact ⟨node none,node_mem _⟩
  · intro i
    exact ⟨node i,node_mem i,fun h => (node_tight i i).mp h rfl⟩
  · intro i
    obtain ⟨j,ne⟩ : ∃ j : Option (Fin d), i ≠ j := by
      cases i with
      | none => exact ⟨some ⟨0,hd⟩,by simp⟩
      | some i => exact ⟨none,by simp⟩
    exact ⟨node j,node_mem j,(node_tight j i).mpr ne⟩
  · intro i j ne
    exact ⟨node j,⟨node_mem j,(node_tight j i).mpr ne.symm⟩,fun h => (node_tight j j).mp h rfl⟩

/-- Every feasible point is the convex combination with its coordinate
weights on the unit vectors and its unused mass on the origin. -/
theorem hull_nodes (d : ℕ) : convexHull ℝ (range (@node d)) = (rows d).body := by
  classical
  apply Subset.antisymm (convexHull_min (by rintro _ ⟨i,rfl⟩; exact node_mem i) (rows d).convex_body)
  intro x hx
  obtain ⟨each,sum⟩ := mem_body.mp hx
  let weight : Option (Fin d) → ℝ := fun i => i.elim (1-∑ j,x j) x
  have nonneg (i : Option (Fin d)) : 0 ≤ weight i := by
    cases i with
    | none => exact sub_nonneg.mpr sum
    | some i => exact each i
  have mass : ∑ i, weight i = 1 := by simp [Fintype.sum_option,weight]
  have combination : ∑ i, weight i • node i = x := by
    funext j
    simp [Fintype.sum_option,weight,node,Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul]
  rw [← combination]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => nonneg i) mass
    (fun i _ => subset_convexHull ℝ _ (mem_range_self i))

theorem vertex_is_node {d : ℕ} {x : Fin d → ℝ} (vertex : x ∈ (rows d).body.extremePoints ℝ) :
    ∃ i, node i = x := by
  rw [← hull_nodes] at vertex
  exact (extremePoints_convexHull_subset (𝕜 := ℝ) (A := range (@node d)) vertex : x ∈ range (@node d))

theorem compact (d : ℕ) : IsCompact (rows d).body := by
  apply (isCompact_Icc (a := (0:Fin d → ℝ)) (b := 1)).of_isClosed_subset (rows d).closed_body
  intro x hx
  obtain ⟨each,sum⟩ := mem_body.mp hx
  exact ⟨each,fun i => (Finset.single_le_sum (f := x) (fun j _ => each j) (Finset.mem_univ i)).trans sum⟩

theorem dimension (d : ℕ) (hd : 0 < d) : Module.finrank ℝ (vectorSpan ℝ (rows d).body) = d := by
  rw [PaddingFacets.full_span _ (witnesses d hd),finrank_top]
  simp

theorem facet_count (d : ℕ) (hd : 0 < d) : (Halfspaces.geometricFacets (rows d).body).ncard = d+1 := by
  rw [PaddingFacets.facet_count _ (witnesses d hd)]
  simp

theorem rational {d : ℕ} {x : Fin d → ℝ} (vertex : x ∈ (rows d).body.extremePoints ℝ)
    (i : Fin d) : ∃ q : ℚ, (q:ℝ) = x i := by
  obtain ⟨j,rfl⟩ := vertex_is_node vertex
  cases j with
  | none => exact ⟨0,by simp [node]⟩
  | some j =>
    by_cases e : i=j
    · exact ⟨1,by simp [node,e]⟩
    · exact ⟨0,by simp [node,e]⟩

theorem simple {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ} (vertex : x ∈ (rows d).body.extremePoints ℝ) :
    {F ∈ Halfspaces.geometricFacets (rows d).body | x ∈ F}.ncard = d := by
  obtain ⟨i,rfl⟩ := vertex_is_node vertex
  rw [PaddingFacets.incident_count _ (witnesses d hd) _ vertex.1]
  have off : {j | (rows d).normal j (node i) = (rows d).bound j} = ({i} : Set (Option (Fin d)))ᶜ := by
    ext j
    exact node_tight i j
  rw [off,Set.ncard_compl]
  simp

end HirschJournal.SimplexFactor

