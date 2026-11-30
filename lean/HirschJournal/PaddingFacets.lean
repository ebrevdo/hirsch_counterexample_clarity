import HirschJournal.Cap

/-!
# Row labels for the geometric facets of the padding factors

A strict interior point proves full dimension. A point tight on just one
given row proves that this row defines a facet distinct from every other row.
-/

noncomputable section

open Set HirschNative

namespace HirschJournal.PaddingFacets

variable {X R : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [Fintype R] (A : Halfspaces X R)

/-- A finite description with a strictly feasible point and one witness
lying on each individual wall alone. -/
structure Witnesses : Prop where
  strict : ∃ x, ∀ i, A.bound i < A.normal i x
  single : ∀ i, ∃ x ∈ A.body, ∀ j, A.normal j x = A.bound j ↔ j=i

def wall (i : R) : Set X := {x ∈ A.body | A.normal i x = A.bound i}

omit [FiniteDimensional ℝ X] in
theorem full_span (w : Witnesses A) : vectorSpan ℝ A.body = ⊤ := by
  obtain ⟨x,strict⟩ := w.strict
  apply top_unique
  intro v _
  exact A.direction_mem_span (IsExtreme.refl ℝ A.body) (fun i => (strict i).le) (fun i h =>
    False.elim ((strict i).ne' h))

/-- Every listed row cuts out a geometric facet. -/
theorem row_facet (w : Witnesses A) (i : R) : wall A i ∈ Halfspaces.geometricFacets A.body := by
  classical
  obtain ⟨x,feas,hit⟩ := w.single i
  have hx : x ∈ wall A i := ⟨feas,(hit i).mpr rfl⟩
  have exposed : IsExposed ℝ A.body (wall A i) := by
    simpa [wall] using A.equalities_exposed (rows := {i}) feas (by simpa using hx.2)
  have span : vectorSpan ℝ (wall A i) = (A.normal i).ker := by
    refine le_antisymm (Halfspaces.linear_constant_on_span _ fun _ hz => hz.2) ?_
    intro v hv
    exact A.direction_mem_span exposed.isExtreme hx (fun j hj => (hit j).mp hj ▸ hv)
  have nonzero : A.normal i ≠ 0 := by
    obtain ⟨y,strict⟩ := w.strict
    intro zero
    have a := strict i
    have b := hx.2
    rw [zero,LinearMap.zero_apply] at a b
    linarith
  refine ⟨⟨x,hx⟩,exposed.convex A.convex_body,exposed.isExtreme,?_⟩
  rw [span,full_span A w,finrank_top]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero nonzero

omit [FiniteDimensional ℝ X] [Fintype R] in
private theorem wall_injective (w : Witnesses A) : Function.Injective (wall A) := by
  intro i j eq
  obtain ⟨x,feas,hit⟩ := w.single i
  have hx : x ∈ wall A i := ⟨feas,(hit i).mpr rfl⟩
  exact ((hit j).mp (eq ▸ hx : x ∈ wall A j).2).symm

/-- Geometric facets are in bijection with all row labels. -/
def facetEquiv (w : Witnesses A) : R ≃ Halfspaces.geometricFacets A.body :=
  Equiv.ofBijective (fun r => ⟨wall A r,row_facet A w r⟩)
    ⟨fun _ _ eq => wall_injective A w (congrArg Subtype.val eq),fun F => by
      obtain ⟨r,h⟩ := A.facet_is_row_hyperplane F.property
      exact ⟨r,Subtype.ext h.symm⟩⟩

theorem facet_count (w : Witnesses A) : (Halfspaces.geometricFacets A.body).ncard = Fintype.card R := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (facetEquiv A w),Nat.card_eq_fintype_card]

/-- Facets containing a feasible point are indexed by its tight rows. -/
theorem incident_count (w : Witnesses A) (x : X) (feas : x ∈ A.body) :
    {F ∈ Halfspaces.geometricFacets A.body | x ∈ F}.ncard =
      {i : R | A.normal i x = A.bound i}.ncard := by
  let tight := {i : R | A.normal i x = A.bound i}
  let incident := {F ∈ Halfspaces.geometricFacets A.body | x ∈ F}
  let index (i : tight) : incident := ⟨wall A i.val,row_facet A w i,feas,i.property⟩
  have injective : Function.Injective index :=
    fun _ _ eq => Subtype.ext (wall_injective A w (congrArg Subtype.val eq))
  have surjective : Function.Surjective index := by
    intro F
    obtain ⟨i,eq⟩ := A.facet_is_row_hyperplane F.property.1
    have same : F.val = wall A i := eq
    have hx : x ∈ wall A i := same ▸ F.property.2
    exact ⟨⟨i,hx.2⟩,Subtype.ext eq.symm⟩
  exact (Nat.card_coe_set_eq incident).symm.trans
    ((Nat.card_congr (Equiv.ofBijective index ⟨injective,surjective⟩)).symm.trans (Nat.card_coe_set_eq tight))

/-- It suffices to distinguish every pair of rows at separate points on the
first wall. A relative interior point of that wall then separates them all. -/
theorem witnesses_of_separation (nonempty : A.body.Nonempty)
    (strict : ∀ i, ∃ x ∈ A.body, A.normal i x ≠ A.bound i)
    (onWall : ∀ i, (wall A i).Nonempty)
    (separate : ∀ i j, j ≠ i → ∃ x ∈ wall A i, A.normal j x ≠ A.bound j) :
    Witnesses A := by
  constructor
  · obtain ⟨x,hx,common⟩ := A.point_with_common_tight_rows nonempty A.convex_body (Subset.refl _)
    refine ⟨x,fun i => lt_of_le_of_ne (hx i) ?_⟩
    intro equality
    obtain ⟨z,hz,ne⟩ := strict i
    exact ne (common ⟨i,equality.symm⟩ z hz)
  · intro i
    obtain ⟨q,hq⟩ := onWall i
    have exposed : IsExposed ℝ A.body (wall A i) := by
      simpa [wall] using A.equalities_exposed (rows := {i}) hq.1 (by simpa using hq.2)
    obtain ⟨x,hx,common⟩ := A.point_with_common_tight_rows (onWall i)
      (exposed.convex A.convex_body) (fun _ h => h.1)
    refine ⟨x,hx.1,fun j => ⟨fun eq => ?_,fun eq => eq ▸ hx.2⟩⟩
    by_contra ne
    obtain ⟨z,hz,miss⟩ := separate i j ne
    exact miss (common ⟨j,eq⟩ z hz)

end HirschJournal.PaddingFacets

