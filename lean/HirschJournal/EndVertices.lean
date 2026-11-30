import HirschJournal.PrescribedSizes

/-!
# End vertices and ordinary edges (Appendix B)

The range of the objective gives vertices at both end times. At allowance
one, the permitted steps are exactly the edges in the geometric edge graph.
-/

open Set Module HirschNative

namespace HirschJournal.PrescribedSizes.SimpleRationalPolytope

variable (P : SimpleRationalPolytope)

theorem score_mem {v : Fin P.dim → ℝ} (hv : v ∈ P.body) : P.objective v ∈ Icc (0:ℝ) 1 :=
  P.range_eq.subset (mem_image_of_mem _ hv)

/-- The two supporting hyperplanes at objective zero and one contain
vertices. If all vertices lay strictly to one side, their hull would too. -/
theorem end_vertices : ∃ u v : P.body.extremePoints ℝ, P.objective u.val = 0 ∧ P.objective v.val = 1 := by
  obtain ⟨x,hx,zero⟩ := P.range_eq.symm.subset (show (0:ℝ) ∈ Icc 0 1 by simp)
  obtain ⟨y,hy,one⟩ := P.range_eq.symm.subset (show (1:ℝ) ∈ Icc 0 1 by simp)
  have low : ∃ u : P.body.extremePoints ℝ, P.objective u.val = 0 := by
    by_contra! none
    have all : P.body.extremePoints ℝ ⊆ P.objective ⁻¹' Ioi 0 :=
      fun v hv => lt_of_le_of_ne (P.score_mem hv.1).1 (none ⟨v,hv⟩).symm
    have inner := convexHull_min all ((convex_Ioi (0:ℝ)).linear_preimage P.objective)
    rw [P.hull] at inner
    exact (inner hx : 0 < P.objective x).ne zero.symm
  have high : ∃ v : P.body.extremePoints ℝ, P.objective v.val = 1 := by
    by_contra! none
    have all : P.body.extremePoints ℝ ⊆ P.objective ⁻¹' Iio 1 :=
      fun v hv => lt_of_le_of_ne (P.score_mem hv.1).2 (none ⟨v,hv⟩)
    have inner := convexHull_min all ((convex_Iio (1:ℝ)).linear_preimage P.objective)
    rw [P.hull] at inner
    exact (inner hy : P.objective y < 1).ne one
  obtain ⟨u,hu⟩ := low
  obtain ⟨v,hv⟩ := high
  exact ⟨u,v,hu,hv⟩

/-- A common face of dimension zero cannot contain distinct vertices. -/
theorem moves_one : P.moves 1 = edgeGraph P.body := by
  ext u v
  constructor
  · rintro ⟨ne,F,cv,ex,dim,hu,hv⟩
    have diff := vsub_mem_vectorSpan ℝ hu hv
    have nonzero : (⟨u.val-v.val,diff⟩ : vectorSpan ℝ F) ≠ 0 := by
      intro h
      exact ne (Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val h)))
    have pos : 0 < finrank ℝ (vectorSpan ℝ F) := finrank_pos_iff_exists_ne_zero.mpr ⟨_,nonzero⟩
    exact ⟨ne,F,cv,ex,by omega,hu,hv⟩
  · rintro ⟨ne,F,cv,ex,dim,hu,hv⟩
    exact ⟨ne,F,cv,ex,dim.le,hu,hv⟩

end HirschJournal.PrescribedSizes.SimpleRationalPolytope
