import HirschJournal.Cap
import HirschJournal.OneChord

/-!
# Passing from the journal's restricted kernels to the geometric cap (§2)

Inside the exact slab the full set of coordinates serves every request. Its
restricted kernel is isomorphic to the transverse kernel used by the cap. This
connects the journal's crossing hypothesis to actual one-dimensional faces.
-/

noncomputable section

namespace HirschJournal

open Set
open scoped BigOperators

variable {I Γ R : Type} [Fintype I]

private theorem bound_eq (b : ℝ →ᵃ[ℝ] ℝ) (x : ℝ) : b x = b.linear 1 * x + b 0 := by
  have add := b.map_vadd (0 : ℝ) x
  have scale := b.linear.map_smul x (1 : ℝ)
  simp only [vadd_eq_add, add_zero] at add
  simp only [smul_eq_mul, mul_one] at scale
  rw [add, scale, mul_comm]

/-- §2. Express the time dependence of each floor or blocking row in slope-intercept form. -/
def slabSystem (rows : R → BlockingRow I)
    (floors : ∀ i, ∃ r, ∃ w : ℝ, 0 < w ∧ (rows r).normal = w • LinearMap.proj i) :
    HirschNative.Transverse I R where
  normal r := (rows r).normal
  slope r := (rows r).bound.linear 1
  offset r := (rows r).bound 0
  positive r := by
    obtain ⟨i, hi⟩ := (rows r).exists_pos_coefficient
    simpa only [BlockingRow.normal, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.proj_apply, Pi.one_apply, mul_one] using
      (Finset.sum_pos' (s := Finset.univ) (fun j _ => (rows r).nonneg_coefficients j)
        ⟨i, Finset.mem_univ i, hi⟩)
  coordinateFloor := floors

omit [Fintype I] in
private theorem all_served (h : ℕ) (r : Request I Γ h) : r.Serves (Set.univ : Set I) := by
  cases h with
  | zero => exact Set.mem_univ _
  | succ h => exact Or.inl (Set.mem_univ _)

/-- §2 and Appendix B. The full coordinate set serves all roots, and its
restricted kernel has dimension at most that of the transverse kernel. -/
theorem certificate_of_full_kernel (J : ℕ) (rows : R → BlockingRow I)
    (floors : ∀ i, ∃ r, ∃ w : ℝ, 0 < w ∧ (rows r).normal = w • LinearMap.proj i)
    {h : ℕ} (roots : List (Request I Γ h)) {p : Point I}
    (feasible : (slabSystem rows floors).feasible p)
    (dimension : Module.finrank ℝ ((slabSystem rows floors).transverseDirections p) ≤ J) :
    ∃ (U : Set I) (finiteU : Fintype U), Feasible rows p ∧ Viable roots U ∧
      Module.finrank ℝ (@restrictedKernel I R _ rows U finiteU p) ≤ J := by
  classical
  let U : Set I := Set.univ
  let expand : (U → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun z i => z ⟨i, Set.mem_univ i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective expand := by
    intro x y he
    funext i
    exact congrFun he i.val
  have restricted (r : R) (z : U → ℝ) : (rows r).normalOn U z = (rows r).normal (expand z) := by
    simp only [BlockingRow.normalOn, BlockingRow.normal, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply]
    exact Fintype.sum_equiv (Equiv.Set.univ I) _ _ (fun _ => rfl)
  have mapKernel : ∀ v ∈ restrictedKernel rows U p,
      expand v ∈ (slabSystem rows floors).transverseDirections p := by
    intro v hv
    rw [restrictedKernel, Submodule.mem_iInf] at hv
    rw [HirschNative.Transverse.transverseDirections, Submodule.mem_iInf]
    intro r
    have tight : r.val ∈ tightSupported rows U p := by
      refine ⟨fun _ _ => Set.mem_univ _, ?_⟩
      rw [BlockingRow.slack, sub_eq_zero, bound_eq]
      exact r.property
    change (rows r.val).normal (expand v) = 0
    rw [← restricted r.val v]
    exact hv ⟨r,tight⟩
  let lift := (expand.domRestrict (restrictedKernel rows U p)).codRestrict
    ((slabSystem rows floors).transverseDirections p) (fun v => mapKernel v.val v.property)
  have lift_inj : Function.Injective lift := fun _ _ eq => Subtype.ext (inj (Subtype.ext_iff.mp eq))
  refine ⟨U, inferInstance, fun r => ?_, fun r _ => all_served _ r, ?_⟩
  · rw [BlockingRow.slack, sub_nonneg, bound_eq]
    exact feasible r
  · exact (LinearMap.finrank_le_finrank_of_injective (f := lift) lift_inj).trans dimension

/-- §2. Along an edge the full coordinate set certifies the two-direction bound. -/
theorem qualifies_of_full_kernel (rows : R → BlockingRow I)
    (floors : ∀ i, ∃ r, ∃ w : ℝ, 0 < w ∧ (rows r).normal = w • LinearMap.proj i)
    {h : ℕ} (roots : List (Request I Γ h)) {p : Point I}
    (full : (slabSystem rows floors).qualifies p) : Qualifies roots rows p :=
  certificate_of_full_kernel 2 rows floors roots full.1 full.2

/-- §2, “One stage and the cap”. A lower bound for all qualifying slab
crossings gives the same edge-distance lower bound in a finite-vertex polytope.
The cap introduces precisely three candidate additional facets. -/
theorem cap_of_qualifying_crossings [Fintype R] (rows : R → BlockingRow I)
    (floors : ∀ i, ∃ r, ∃ w : ℝ, 0 < w ∧ (rows r).normal = w • LinearMap.proj i)
    {h : ℕ} (roots : List (Request I Γ h)) {cost : ℕ}
    (crossings : ∀ (len : ℕ) (points : Fin (len + 1) → Point I),
      (points 0).1 = 0 → (points (Fin.last len)).1 = 1 →
      (∀ i : Fin len, segment ℝ (points i.castSucc) (points i.succ) ⊆
        {p | Qualifies roots rows p ∧ p.1 ∈ Icc 0 1}) → cost ≤ len) :
    ∃ roof : ℝ, let body := ((slabSystem rows floors).capped roof).body
      IsCompact body ∧ (body.extremePoints ℝ).Finite ∧ convexHull ℝ (body.extremePoints ℝ) = body ∧
      (HirschNative.Halfspaces.geometricFacets body).ncard ≤ Fintype.card R + 3 ∧
      ∃ first last : ↥(body.extremePoints ℝ), first.val.1 = 0 ∧ last.val.1 = 1 ∧
        cost ≤ (HirschNative.edgeGraph body).dist first last := by
  apply (slabSystem rows floors).exact_slab_cap
  intro len points first last segments
  exact crossings len points first last fun i p hp => by
    obtain ⟨full, slab⟩ := segments i hp
    exact ⟨qualifies_of_full_kernel rows floors roots full, slab⟩

end HirschJournal
