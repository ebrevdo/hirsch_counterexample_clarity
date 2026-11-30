import HirschJournal.CoordinateImage

/-!
# Rational product padding in Appendix B

Factors carry their finite halfspace descriptions, so the facet count uses
actual geometric facets and is unaffected by redundant rows. A product walk
projects to a walk of at most the same length in its first factor.
-/

noncomputable section

open Set Module HirschNative

namespace HirschJournal.PrescribedSizes

/-- A full-dimensional, simple, rational factor with its halfspace description. -/
structure RationalFactor (d : ℕ) where
  Row : Type
  [finiteRows : Fintype Row]
  rows : Halfspaces (Fin d → ℝ) Row
  nonempty : rows.body.Nonempty
  compact : IsCompact rows.body
  full : finrank ℝ (vectorSpan ℝ rows.body) = d
  rational : ∀ v ∈ rows.body.extremePoints ℝ, ∀ i, ∃ q : ℚ, (q : ℝ) = v i
  simple : ∀ v ∈ rows.body.extremePoints ℝ, {F ∈ Halfspaces.geometricFacets rows.body | v ∈ F}.ncard = d

attribute [instance] RationalFactor.finiteRows

namespace RationalFactor

variable {d e : ℕ}

/-- Concatenate the two coordinate vectors in standard finite-dimensional space. -/
def append (d e : ℕ) : ((Fin d → ℝ) × (Fin e → ℝ)) ≃ₗ[ℝ] (Fin (d+e) → ℝ) :=
  (LinearEquiv.sumPiEquivProdPi ℝ (Fin d) (Fin e) (fun _ => ℝ)).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm)

theorem append_rational {x : Fin d → ℝ} {y : Fin e → ℝ}
    (hx : ∀ i, ∃ q : ℚ, (q:ℝ) = x i) (hy : ∀ i, ∃ q : ℚ, (q:ℝ) = y i) :
    ∀ i, ∃ q : ℚ, (q:ℝ) = append d e (x,y) i := by
  intro i
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  change ∃ q : ℚ, (q:ℝ) = Sum.elim x y (finSumFinEquiv.symm (finSumFinEquiv i))
  rw [Equiv.symm_apply_apply]
  cases i with
  | inl i => exact hx i
  | inr j => exact hy j

/-- Appendix B. The product adds dimensions and preserves simplicity and
rationality. The exposed time coordinate will act on its first factor. -/
def product (A : RationalFactor d) (B : RationalFactor e) : RationalFactor (d+e) := by
  let f := append d e
  let H := CoordinateImage.rows f (ProductFaces.rows A.rows B.rows)
  have setEq : H.body = f '' (A.rows.body ×ˢ B.rows.body) := by
    rw [CoordinateImage.rows_body, ProductFaces.body_eq]
  refine ⟨A.Row ⊕ B.Row, H, setEq ▸ (A.nonempty.prod B.nonempty).image f,
    setEq ▸ (A.compact.prod B.compact).image f.toLinearMap.continuous_of_finiteDimensional,
    ?_, ?_, ?_⟩
  · rw [setEq,CoordinateImage.dimension,ProductFaces.dimension_add A.nonempty B.nonempty,A.full,B.full]
  · rw [setEq,← image_extremePoints (𝕜 := ℝ) f,extremePoints_prod]
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact append_rational (A.rational x hx) (B.rational y hy)
  · rw [setEq,← image_extremePoints (𝕜 := ℝ) f,extremePoints_prod]
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    rw [CoordinateImage.incident_count,ProductFaces.incident_count hx.1 hy.1,A.simple x hx,B.simple y hy]

theorem product_body (A : RationalFactor d) (B : RationalFactor e) :
    (product A B).rows.body = append d e '' (A.rows.body ×ˢ B.rows.body) := by
  change (CoordinateImage.rows (append d e) (ProductFaces.rows A.rows B.rows)).body = _
  rw [CoordinateImage.rows_body,ProductFaces.body_eq]

abbrev facetCount (A : RationalFactor d) := (Halfspaces.geometricFacets A.rows.body).ncard

theorem product_facets (A : RationalFactor d) (B : RationalFactor e) :
    (product A B).facetCount = A.facetCount+B.facetCount := by
  unfold facetCount
  rw [product_body,CoordinateImage.facet_count,ProductFaces.facet_count A.nonempty B.nonempty]

/-- Forget the padding coordinates at a product vertex. -/
def project (A : RationalFactor d) (B : RationalFactor e)
    (v : (product A B).rows.body.extremePoints ℝ) : A.rows.body.extremePoints ℝ := by
  refine ⟨((append d e).symm v.val).1,?_⟩
  have eqv : (product A B).rows.body.extremePoints ℝ = append d e ''
      (A.rows.body.extremePoints ℝ ×ˢ B.rows.body.extremePoints ℝ) := by
    rw [product_body,← image_extremePoints (𝕜 := ℝ) (append d e),extremePoints_prod]
  have hv := eqv.subset v.property
  obtain ⟨p,⟨hp,_⟩,eq⟩ := hv
  simpa only [← eq,LinearEquiv.symm_apply_apply] using hp

/-- Inverse images of product steps project to allowed steps or a repeated
vertex. Thus deleting repetitions preserves the lower bound on walk length. -/
theorem project_walk (A : RationalFactor d) (B : RationalFactor e) {s : ℕ}
    {u v : (product A B).rows.body.extremePoints ℝ} (walk : (faceMoves (product A B).rows.body s).Walk u v) :
    ∃ p : (faceMoves A.rows.body s).Walk (project A B u) (project A B v), p.length ≤ walk.length := by
  apply CoordinateImage.walk_le (project A B) _ walk
  intro u v step
  by_cases same : project A B u = project A B v
  · exact Or.inl same
  right
  obtain ⟨_,F,cv,ex,dim,hu,hv⟩ := step
  let f := append d e
  let G := f.symm '' F
  have extreme := CoordinateImage.extreme f.symm ex
  rw [product_body] at extreme
  have back : f.symm '' (append d e '' (A.rows.body ×ˢ B.rows.body)) = A.rows.body ×ˢ B.rows.body := by
    simp [f,Set.image_image]
  rw [back] at extreme
  have inG : f.symm u.val ∈ G := mem_image_of_mem _ hu
  have proj := ProductFaces.projected_face (cv.linear_image f.symm.toLinearMap) extreme ⟨_,inG⟩
  refine ⟨same, Prod.fst '' G,proj.1,proj.2.1,proj.2.2.trans ?_,mem_image_of_mem _ inG,?_⟩
  · exact (CoordinateImage.dimension f.symm F).le.trans dim
  · exact mem_image_of_mem _ (mem_image_of_mem _ hv)

/-- Equip a factor with the objective from the folded construction. -/
def withObjective (A : RationalFactor d) (x : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (range : x '' A.rows.body = Icc 0 1) : SimpleRationalPolytope where
  dim := d
  body := A.rows.body
  compact := A.compact
  vertices := (A.rows.finite_vertex_hull A.compact).1
  hull := (A.rows.finite_vertex_hull A.compact).2
  full := A.full
  facets := A.rows.finite_facets
  simple := A.simple
  rational := A.rational
  edge_reachable := A.rows.edge_reachable A.compact
  objective := x
  range_eq := range

/-- The time functional on a product uses just the first factor. -/
def productObjective (e : ℕ) (x : (Fin d → ℝ) →ₗ[ℝ] ℝ) : (Fin (d+e) → ℝ) →ₗ[ℝ] ℝ :=
  x.comp ((LinearMap.fst ℝ _ _).comp (append d e).symm.toLinearMap)

theorem product_range (A : RationalFactor d) (B : RationalFactor e) (x : (Fin d → ℝ) →ₗ[ℝ] ℝ) :
    (productObjective e x) '' (product A B).rows.body = x '' A.rows.body := by
  rw [product_body,Set.image_image]
  have eq : (fun p => productObjective e x (append d e p)) = fun p => x p.1 := by
    funext p; simp [productObjective]
  rw [eq,← Set.image_image,Set.fst_image_prod _ B.nonempty]

/-- A lower bound depending only on the end times passes to the product. -/
theorem product_cost (A : RationalFactor d) (B : RationalFactor e) {s : ℕ}
    (x : (Fin d → ℝ) →ₗ[ℝ] ℝ) (cost : ℝ → ℝ → ℕ)
    (hard : ∀ u v, ∀ w : (faceMoves A.rows.body s).Walk u v, cost (x u.val) (x v.val) ≤ w.length) :
    ∀ u v, ∀ w : (faceMoves (product A B).rows.body s).Walk u v,
      cost (productObjective e x u.val) (productObjective e x v.val) ≤ w.length := by
  intro u v w
  obtain ⟨p,hp⟩ := project_walk A B w
  exact (hard _ _ p).trans hp

theorem dim_le_facets (A : RationalFactor d) : d ≤ A.facetCount := by
  obtain ⟨v,hv⟩ := A.compact.extremePoints_nonempty A.nonempty
  exact (A.simple v hv).symm.le.trans (Set.ncard_le_ncard (fun _ h => h.1) A.rows.finite_facets)

section Coordinates

variable {X I R : Type} [Fintype I] [Fintype R] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- Express a polytope in its specified rational coordinate basis. -/
def inBasis (b : Basis I ℝ X) : X ≃ₗ[ℝ] (Fin (Fintype.card I) → ℝ) :=
  b.equivFun.trans (LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin I).symm)

/-- Converting to standard coordinates preserves all the geometric data used
for product padding, including rationality in the original basis. -/
def ofBasis (b : Basis I ℝ X) (H : Halfspaces X R) (hne : H.body.Nonempty) (hc : IsCompact H.body)
    (full : finrank ℝ (vectorSpan ℝ H.body) = Fintype.card I)
    (rat : ∀ v ∈ H.body.extremePoints ℝ, ∀ i, ∃ q : ℚ, (q:ℝ) = b.repr v i)
    (simple : ∀ v ∈ H.body.extremePoints ℝ,
      {F ∈ Halfspaces.geometricFacets H.body | v ∈ F}.ncard = Fintype.card I) :
    RationalFactor (Fintype.card I) := by
  let f := inBasis b
  let A := CoordinateImage.rows f H
  have eq : A.body = f '' H.body := CoordinateImage.rows_body f H
  refine ⟨R,A,eq ▸ hne.image f,eq ▸ hc.image f.toLinearMap.continuous_of_finiteDimensional,?_,?_,?_⟩
  · rw [eq,CoordinateImage.dimension,full]
  · rw [eq,← image_extremePoints (𝕜 := ℝ) f]
    rintro _ ⟨v,hv,rfl⟩ i
    exact rat v hv ((Fintype.equivFin I).symm i)
  · rw [eq,← image_extremePoints (𝕜 := ℝ) f]
    rintro _ ⟨v,hv,rfl⟩
    rw [CoordinateImage.incident_count,simple v hv]

omit [Fintype R] in
/-- A step across a face pulls back to a step of the same allowance under
a coordinate change. The pulled-back walk has the same endpoint times. -/
theorem cost_in_basis (b : Basis I ℝ X) (H : Halfspaces X R) (x : X →ₗ[ℝ] ℝ) {s : ℕ}
    (cost : ℝ → ℝ → ℕ)
    (hard : ∀ u v, ∀ w : (faceMoves H.body s).Walk u v, cost (x u.val) (x v.val) ≤ w.length) :
    let f := inBasis b
    let A := CoordinateImage.rows f H
    ∀ u v, ∀ w : (faceMoves A.body s).Walk u v,
      cost (x (f.symm u.val)) (x (f.symm v.val)) ≤ w.length := by
  let f := inBasis b
  let A := CoordinateImage.rows f H
  have eq : A.body = f '' H.body := CoordinateImage.rows_body f H
  have extreme : A.body.extremePoints ℝ = f '' H.body.extremePoints ℝ := by
    rw [eq,image_extremePoints (𝕜 := ℝ) f]
  let back (v : A.body.extremePoints ℝ) : H.body.extremePoints ℝ := ⟨f.symm v.val,by
    obtain ⟨p,hp,e⟩ := extreme.subset v.property
    simpa [← e] using hp⟩
  dsimp only
  intro u v w
  obtain ⟨p,hp⟩ := CoordinateImage.walk_le back (G := faceMoves A.body s) (H := faceMoves H.body s) (fun {i j} step => by
    right
    obtain ⟨ne,F,cv,ex,dim,hi,hj⟩ := step
    have ex' := CoordinateImage.extreme f.symm ex
    rw [eq] at ex'
    have e : f.symm '' (f '' H.body) = H.body := by simp [Set.image_image]
    refine ⟨fun h => ne (Subtype.ext (f.symm.injective (congrArg Subtype.val h))),
      f.symm '' F,cv.linear_image f.symm.toLinearMap,e ▸ ex',
      (CoordinateImage.dimension f.symm F).le.trans dim,mem_image_of_mem _ hi,mem_image_of_mem _ hj⟩) w
  exact (hard _ _ p).trans hp

end Coordinates

end RationalFactor
end HirschJournal.PrescribedSizes
