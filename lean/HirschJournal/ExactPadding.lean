import HirschJournal.ProductPadding
import HirschJournal.PolygonFactor
import HirschJournal.SimplexFactor

/-!
# Prescribing the dimension and facet excess (Appendix B)

The polygon supplies the missing excess up to one facet. The simplex supplies
the last unit of excess and the rest of the dimension.
-/

noncomputable section

open Set Module HirschNative

namespace HirschJournal.PrescribedSizes

private def polygon (n : ℕ) (hn : 2 ≤ n) : RationalFactor 2 where
  Row := Option (Fin n)
  rows := PolygonFactor.rows n
  nonempty := ⟨PolygonFactor.node (0 : Fin (n+1)),PolygonFactor.node_mem _⟩
  compact := PolygonFactor.compact n hn
  full := PolygonFactor.dimension n hn
  rational _ := PolygonFactor.rational hn
  simple _ := PolygonFactor.simple hn

private def simplex (d : ℕ) (hd : 0 < d) : RationalFactor d where
  Row := Option (Fin d)
  rows := SimplexFactor.rows d
  nonempty := ⟨SimplexFactor.node none,SimplexFactor.node_mem none⟩
  compact := SimplexFactor.compact d
  full := SimplexFactor.dimension d hd
  rational _ := SimplexFactor.rational
  simple _ := SimplexFactor.simple hd

/-- Appendix B, exact size. Both products preserve the folded walk bound
for every pair of vertices with its own objective gap. -/
theorem exact_padding {d₀ d E s : ℕ} (A : RationalFactor d₀) (hd : d₀+3 ≤ d)
    (room : A.facetCount-d₀+2 ≤ E) (x : (Fin d₀ → ℝ) →ₗ[ℝ] ℝ)
    (range : x '' A.rows.body = Icc 0 1) (cost : ℝ → ℝ → ℕ)
    (hard : ∀ u v, ∀ w : (faceMoves A.rows.body s).Walk u v, cost (x u.val) (x v.val) ≤ w.length) :
    ∃ P : SimpleRationalPolytope, P.dim = d ∧
      (Halfspaces.geometricFacets P.body).ncard = d+E ∧ ∀ u v, ∀ w : (P.moves s).Walk u v,
        cost (P.objective u.val) (P.objective v.val) ≤ w.length := by
  let n := E - (A.facetCount-d₀)
  let h := d - d₀ - 2
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hh : 0 < h := by dsimp [h]; omega
  let B := polygon n hn
  let C := simplex h hh
  let AB := A.product B
  let ABC := AB.product C
  let x₁ := RationalFactor.productObjective 2 x
  let x₂ := RationalFactor.productObjective h x₁
  have r₁ : x₁ '' AB.rows.body = Icc 0 1 := (A.product_range B x).trans range
  have r₂ : x₂ '' ABC.rows.body = Icc 0 1 := (AB.product_range C x₁).trans r₁
  refine ⟨ABC.withObjective x₂ r₂,by change d₀+2+h=d; dsimp [h]; omega,?_,
    AB.product_cost C x₁ cost (A.product_cost B x cost hard)⟩
  change ABC.facetCount = d+E
  rw [RationalFactor.product_facets,RationalFactor.product_facets,
    show B.facetCount=n+1 from PolygonFactor.facet_count n hn,
    show C.facetCount=h+1 from SimplexFactor.facet_count h hh]
  have dim := A.dim_le_facets
  dsimp [n,h]; omega

end HirschJournal.PrescribedSizes
