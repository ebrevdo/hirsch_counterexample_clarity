import HirschJournal.FixedNormals
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Positivity

/-!
# A basis in the temporary scheduler face

The resource transfer in §3 needs a basis at a vertex that keeps every
specified equality. For finite blocking rows, the individual floors
ensure that a nonzero two-sided direction can be followed until a new
row becomes tight.
-/

noncomputable section

open Set Module

namespace HirschJournal.FixedNormals

variable {R X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Feasible points of a system with fixed normals and right-hand sides. -/
def Feasible (normal : R → X →ₗ[ℝ] ℝ) (bounds : R → ℝ) (point : X) : Prop :=
  ∀ r, bounds r ≤ normal r point

/-- The labeled tight rows at a point. -/
def activeRows [Fintype R] (normal : R → X →ₗ[ℝ] ℝ) (bounds : R → ℝ) (point : X) :
    Finset R := by
  classical
  exact Finset.univ.filter fun r => normal r point = bounds r

@[simp] theorem mem_activeRows [Fintype R] {normal : R → X →ₗ[ℝ] ℝ}
    {bounds : R → ℝ} {point : X} {row : R} :
    row ∈ activeRows normal bounds point ↔ normal row point = bounds row := by
  classical
  simp [activeRows]

private theorem exists_feasible_step [Fintype R]
    {normal : R → X →ₗ[ℝ] ℝ} {bounds : R → ℝ} {point direction : X}
    (hpoint : Feasible normal bounds point)
    (hkeep : ∀ r ∈ activeRows normal bounds point, normal r direction = 0)
    (hdecrease : ∃ r, normal r direction < 0) :
    ∃ point', Feasible normal bounds point' ∧
      activeRows normal bounds point ⊂ activeRows normal bounds point' := by
  classical
  let decreasing := Finset.univ.filter fun r => normal r direction < 0
  have hdec r : r ∈ decreasing ↔ normal r direction < 0 := by simp [decreasing]
  let step r := (normal r point - bounds r) / (-normal r direction)
  have hnonempty : decreasing.Nonempty := by
    obtain ⟨r, hr⟩ := hdecrease
    exact ⟨r, (hdec r).2 hr⟩
  obtain ⟨r, hr, hminimal⟩ := decreasing.exists_min_image step hnonempty
  have hslack : 0 < normal r point - bounds r := by
    apply sub_pos.mpr
    refine lt_of_le_of_ne (hpoint r) fun he => ?_
    exact (hdec r).1 hr |>.ne (hkeep r (mem_activeRows.mpr he.symm))
  have ht : 0 < step r := div_pos hslack (neg_pos.mpr ((hdec r).1 hr))
  let point' := point + step r • direction
  have happly (s : R) : normal s point' = normal s point + step r * normal s direction := by
    simp [point', smul_eq_mul]
  have hfeas : Feasible normal bounds point' := by
    intro s
    rw [happly]
    by_cases hs : normal s direction < 0
    · have h := (le_div_iff₀ (neg_pos.mpr hs)).mp (hminimal s ((hdec s).2 hs))
      change step r * (-normal s direction) ≤ normal s point - bounds s at h
      linarith
    · exact (hpoint s).trans (le_add_of_nonneg_right (mul_nonneg ht.le (le_of_not_gt hs)))
  have hsubset : activeRows normal bounds point ⊆ activeRows normal bounds point' := by
    intro s hs
    apply mem_activeRows.mpr
    rw [happly, hkeep s hs, mul_zero, add_zero, mem_activeRows.mp hs]
  have hrnew : r ∈ activeRows normal bounds point' := by
    apply mem_activeRows.mpr
    rw [happly]
    have h := div_mul_cancel₀ (normal r point - bounds r) (neg_ne_zero.mpr ((hdec r).1 hr).ne)
    change step r * (-normal r direction) = _ at h
    linarith
  have hrold : r ∉ activeRows normal bounds point := by
    intro h
    exact ((hdec r).1 hr).ne (hkeep r h)
  exact ⟨point', hfeas, Finset.ssubset_iff_subset_ne.mpr
    ⟨hsubset, fun heq => hrold (heq ▸ hrnew)⟩⟩

private theorem exists_rowBasis_of_separating [Fintype R] [FiniteDimensional ℝ X]
    {normal : R → X →ₗ[ℝ] ℝ} {rows : Finset R}
    (hsep : ∀ direction ≠ 0, ∃ r ∈ rows, normal r direction ≠ 0) :
    ∃ basis : RowBasis normal, basis.val ⊆ rows := by
  classical
  have hspan : Submodule.span ℝ (normal '' (rows : Set R)) = ⊤ :=
    Submodule.span_eq_top_of_ne_zero fun direction hdir => by
      obtain ⟨r, hr, h⟩ := hsep direction hdir
      exact ⟨normal r, ⟨r, hr, rfl⟩, h⟩
  obtain ⟨selected, hsubset, _, hspans, hindependent⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℝ normal)
      (empty_subset (rows : Set R))
  let selectedRows := (Set.toFinite selected).toFinset
  have hset : (selectedRows : Set R) = selected := by simp [selectedRows]
  have hli : LinearIndependent ℝ (fun r : selectedRows => normal r.val) := by
    change LinearIndepOn ℝ normal (selectedRows : Set R)
    rwa [hset]
  have hrange : range (fun r : selectedRows => normal r.val) = normal '' selected := by
    rw [← hset]
    ext n
    exact ⟨fun ⟨r, hr⟩ => ⟨r.val, r.property, hr⟩, fun ⟨r, hr, hn⟩ => ⟨⟨r, hr⟩, hn⟩⟩
  have htop : ⊤ ≤ Submodule.span ℝ (range (fun r : selectedRows => normal r.val)) := by
    rw [hrange, ← hspan]
    exact Submodule.span_le.mpr hspans
  let dual : Basis selectedRows ℝ (Module.Dual ℝ X) := Basis.mk hli htop
  let e := (Module.evalEquiv ℝ X).trans dual.dualBasis.equivFun
  have he : ⇑e = evaluation normal selectedRows := by
    funext x r
    change dual.dualBasis.equivFun ((Module.evalEquiv ℝ X) x) r = normal r.val x
    rw [Basis.dualBasis_equivFun, Module.evalEquiv_apply, Module.Dual.eval_apply]
    simp [dual]
  refine ⟨⟨selectedRows, he ▸ e.bijective⟩, fun r hr => ?_⟩
  exact hsubset (hset ▸ hr)

/-- §3, “Transferring the kernel bound.” A nonempty face given by prescribed
tight rows contains a point determined by a basis of tight rows. Separating
normals exclude lines, and individual floors imply this hypothesis. -/
theorem feasible_basis_in_face [Fintype R] [FiniteDimensional ℝ X]
    (normal : R → X →ₗ[ℝ] ℝ) (bounds : R → ℝ) (keep : Set R) {point : X}
    (hpoint : Feasible normal bounds point)
    (hkeep : ∀ r ∈ keep, normal r point = bounds r)
    (hsep : ∀ direction ≠ 0, ∃ r, normal r direction ≠ 0) :
    ∃ basis : RowBasis normal,
      (∀ r, 0 ≤ basis.slack r bounds) ∧ ∀ r ∈ keep, basis.slack r bounds = 0 := by
  classical
  let possible : Set (Finset R) := {s | ∃ q, Feasible normal bounds q ∧
    (∀ r ∈ keep, normal r q = bounds r) ∧ s = activeRows normal bounds q}
  have hnonempty : possible.Nonempty :=
    ⟨activeRows normal bounds point, point, hpoint, hkeep, rfl⟩
  obtain ⟨_, ⟨q, hq, hk, rfl⟩, hmax⟩ :=
    Set.exists_max_image possible Finset.card (Set.toFinite possible) hnonempty
  have htight : ∀ direction ≠ 0, ∃ r ∈ activeRows normal bounds q, normal r direction ≠ 0 := by
    intro direction hdir
    by_contra! hz
    obtain ⟨r, hr⟩ := hsep direction hdir
    have hdecrease : ∃ dir, (∀ r ∈ activeRows normal bounds q, normal r dir = 0) ∧
        ∃ r, normal r dir < 0 := by
      rcases lt_or_gt_of_ne hr with hneg | hpos
      · exact ⟨direction, hz, r, hneg⟩
      · exact ⟨-direction, fun r hr => by simp [hz r hr], r, by simpa using neg_neg_of_pos hpos⟩
    obtain ⟨dir, hzero, hdec⟩ := hdecrease
    obtain ⟨q', hq', hstrict⟩ := exists_feasible_step hq hzero hdec
    have hk' : ∀ r ∈ keep, normal r q' = bounds r := by
      intro r hr
      exact mem_activeRows.mp (hstrict.subset (mem_activeRows.mpr (hk r hr)))
    exact (Finset.card_lt_card hstrict).not_ge (hmax _ ⟨q', hq', hk', rfl⟩)
  obtain ⟨basis, hsub⟩ := exists_rowBasis_of_separating htight
  have he : basis.point bounds = q := by
    apply basis.property.injective
    funext r
    exact (basis.point_eq bounds r).trans (mem_activeRows.mp (hsub r.property)).symm
  exact ⟨basis, fun r => by rw [basis.slack_apply, he]; exact sub_nonneg.mpr (hq r),
    fun r hr => by rw [basis.slack_apply, he, hk r hr, sub_self]⟩

/-- §3, individual floors. A nonempty temporary face of a scheduler slice
contains a feasible basis keeping the prescribed equalities. -/
theorem feasible_basis_of_individual_floors {Coord : Type*} [Fintype Coord] [Fintype R]
    (normal : R → (Coord → ℝ) →ₗ[ℝ] ℝ) (bounds : R → ℝ) (keep : Set R) {point : Coord → ℝ}
    (hpoint : Feasible normal bounds point)
    (hkeep : ∀ r ∈ keep, normal r point = bounds r)
    (floors : ∀ i, ∃ (r : R) (w : ℝ), 0 < w ∧ normal r = w • LinearMap.proj i) :
    ∃ basis : RowBasis normal,
      (∀ r, 0 ≤ basis.slack r bounds) ∧ ∀ r ∈ keep, basis.slack r bounds = 0 := by
  apply feasible_basis_in_face normal bounds keep hpoint hkeep
  intro direction hdir
  obtain ⟨i, hi⟩ : ∃ i, direction i ≠ 0 := by
    by_contra! h
    exact hdir (funext h)
  obtain ⟨r, w, hw, hrow⟩ := floors i
  refine ⟨r, ?_⟩
  rw [hrow, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  exact mul_ne_zero hw.ne' hi

end HirschJournal.FixedNormals
