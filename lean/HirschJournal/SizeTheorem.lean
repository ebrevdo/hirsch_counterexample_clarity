import HirschJournal.SmallFaceSystems
import HirschJournal.SizeScales
import HirschJournal.FoldedRational
import HirschJournal.ExactPadding
import HirschJournal.EndVertices

/-!
# Simple rational polytopes of prescribed size (Appendix B)

The growing-allowance construction gives one hard system in few coordinates.
Folding and rational perturbation make its crossing cost proportional to
the number of enclosed cells. The two product factors supply the exact
dimension and facet count without shortening any projected walk.
-/

noncomputable section

open Set Filter Module HirschNative

namespace HirschJournal.PrescribedSizes

/-- Appendix B, at one fixed scale. The folded, rationally perturbed
polytope can be used as the first factor of the exact product padding. -/
private theorem folded_factor (S : System (Fin 1) 0) {m s D : ℕ} (hm : 0 < m)
    (hard : ∀ (p : Passage) (path : S.Path p (s+1)), p.Crosses path.time ⟨0,1,zero_lt_one⟩ →
      D ≤ p.breakCount path.breaks) :
    ∃ (d₀ : ℕ) (A : RationalFactor d₀) (x : (Fin d₀ → ℝ) →ₗ[ℝ] ℝ),
      d₀ = 1+Fintype.card S.Coord ∧ A.facetCount ≤ m*Fintype.card S.Row+3 ∧
      x '' A.rows.body = Icc 0 1 ∧
      ∀ u v, ∀ w : (faceMoves A.rows.body s).Walk u v,
        FoldedCap.cellCost m D (x u.val) (x v.val) ≤ w.length := by
  obtain ⟨M,_,large⟩ := FoldedRows.exists_integer_largeEnough m S.rows
  obtain ⟨_,data,_,compact,_,_,dim,facets,simple,rat,range,cost⟩ :=
    FoldedRational.exists_folded_polytope S hm large hard
  let H := FoldedRational.realization S m data
  let b := FoldedRational.basis S.Coord
  let f := RationalFactor.inBasis b
  have count : Fintype.card (Option S.Coord) = Fintype.card S.Coord+1 := Fintype.card_option
  have nonempty : H.body.Nonempty := by
    obtain ⟨p,hp,_⟩ := range.symm.subset (show (0:ℝ) ∈ Icc 0 1 by simp)
    exact ⟨p,hp⟩
  have rational v (hv : v ∈ H.body.extremePoints ℝ) i : ∃ q : ℚ, (q:ℝ) = b.repr v i := by
    obtain ⟨r,values⟩ := rat ⟨v,hv⟩
    exact ⟨r i,(values i).symm.trans (FoldedRational.coord_read i v).symm⟩
  let A := RationalFactor.ofBasis b H nonempty compact (dim.trans count.symm) rational
    (fun v hv => (simple ⟨v,hv⟩).trans count.symm)
  let time : Point S.Coord →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ _
  let x := time.comp f.symm.toLinearMap
  have eq : A.rows.body = f '' H.body := CoordinateImage.rows_body f H
  refine ⟨_,A,x,by rw [count,add_comm],?_,?_,?_⟩
  · unfold RationalFactor.facetCount
    rw [eq,CoordinateImage.facet_count]
    exact facets
  · rw [eq,Set.image_image]
    simpa [x,time] using range
  · exact RationalFactor.cost_in_basis b H time _ cost

/-- Theorem B.1. For every positive cost exponent, prescribe the dimension
and the facet excess of a simple rational polytope. Every allowed face walk
between sufficiently separated objective values pays the claimed cost. -/
theorem prescribed_size_polytopes : PrescribedSizeTheorem := by
  intro t ht
  obtain ⟨k,hk⟩ := exists_nat_gt (4*t+2)
  let R := k+2
  have posR : 0 < R := by dsimp [R]; omega
  obtain ⟨L,ρ,hL,hρ,stages⟩ := StageBudget.small_face_systems k R posR
    (ξ := 1) (η := 1) zero_lt_one (by simp [R])
  obtain ⟨minDepth,stages⟩ := eventually_atTop.mp stages
  obtain ⟨threshold,choices⟩ := SizeScales.choices ht hρ hk hL posR minDepth
  refine ⟨ρ/8,by positivity,threshold,?_⟩
  intro d E big _ _
  obtain ⟨c⟩ := choices d E big
  let N := (L^c.e)^R
  let s := ⌊((min d E : ℕ):ℝ)^(ρ/8)⌋₊
  obtain ⟨S,dimension,rows,hard⟩ := stages c.e c.depth (s+1) c.allowance
  have dimNat : 1+Fintype.card S.Coord ≤ N := by
    simpa only [Real.rpow_one,Nat.cast_le] using dimension
  have rowsNat : Fintype.card S.Row + 3 ≤ N^2 := by
    norm_num at rows
    exact_mod_cast rows
  obtain ⟨d₀,A,x,dim,facets,range,cost⟩ := folded_factor S c.positive hard
  have dimRoom : d₀+3 ≤ d := by
    rw [dim]
    exact (Nat.add_le_add_right dimNat 3).trans c.dimension
  have facetRoom : A.facetCount-d₀+2 ≤ E := by
    have ct : c.m*Fintype.card S.Row ≤ c.m*N^2 :=
      Nat.mul_le_mul_left _ (by omega)
    have room := c.room
    change c.m*N^2+5 ≤ E at room
    omega
  obtain ⟨P,pdim,pfacets,pays⟩ := exact_padding A dimRoom facetRoom x range _ cost
  refine ⟨P,pdim,pfacets,?_⟩
  intro u v gap w
  exact (c.cost _ _ (P.score_mem u.property.1).1 (P.score_mem v.property.1).1 gap).trans
    (by exact_mod_cast pays u v w)

/-- Corollary B.2, now instantiated with the unconditional size theorem. -/
theorem prescribed_facet_family : PrescribedFacetCorollary :=
  prescribed_facets_of_prescribed_sizes prescribed_size_polytopes

end HirschJournal.PrescribedSizes
