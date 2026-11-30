import HirschJournal.ProbeRestriction

/-!
# Choosing the probe tolerances before the polygon scale (§3)

Only the ordinary and red scheduler rows occur in the fixed matrices.
There are finitely many probes, retained scheduler sets, and bases.
One rational vector is generic for all their tests. A common positive
stability tolerance and rational band width then work simultaneously.
-/

noncomputable section

open Set Filter

namespace HirschJournal.FixedNormals

variable {X R S G : Type} [Fintype X] [Fintype R] [Fintype S]

open Classical in
/-- Half the radius reserved by the fixed-normal lemma at one slice. -/
def sliceRadius (row : R → BlockingRow X) (V : Set X) (s : ℝ) :=
  stabilityRadius (restrictedNormal row V) (fun r => (row r.val).bound s) / 2

omit [Fintype S] in
theorem sliceRadius_pos (row : R → BlockingRow X) (V : Set X) (s : ℝ) : 0 < sliceRadius row V s := by
  classical
  exact half_pos (stabilityRadius_pos _ _)

/-- A finite family of strict margins has one common positive lower bound,
also when its index set is empty. -/
private theorem common_margin {I : Type} [Fintype I] (room : I → ℝ) (pos : ∀ i, 0 < room i) :
    ∃ δ > (0:ℝ), ∀ i, δ ≤ room i := by
  classical
  let values := insert 1 (Finset.univ.image room)
  let nonempty : values.Nonempty := Finset.insert_nonempty ..
  refine ⟨values.min' nonempty,?_,fun i => values.min'_le _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
  rcases Finset.mem_insert.mp (values.min'_mem nonempty) with one | inside
  · rw [one]; norm_num
  · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp inside
    exact (pos i).trans_le eq.le

/-- §3. Fix a common tolerance for changing bounds at a probe, and a rational
band width that keeps every scheduler right-hand side within that tolerance. -/
theorem uniform_probe_room (row : R → BlockingRow X) (s : S → ℚ) :
    ∃ δ > (0:ℝ), (∀ V i, δ ≤ sliceRadius row V (s i)) ∧
      ∃ w : ℚ, 0 < w ∧ ∀ i r (x : ℝ), |x-(s i:ℝ)| < w → |(row r).bound x-(row r).bound (s i)| < δ := by
  classical
  obtain ⟨δ,pos,lower⟩ := common_margin (fun (q : Set X × S) => sliceRadius row q.1 (s q.2))
    (fun q => sliceRadius_pos ..)
  choose radii hr good using fun (q : S × R) =>
    Metric.continuousAt_iff.mp ((row q.2).bound.continuous_of_finiteDimensional.continuousAt
      (x := (s q.1 : ℝ))) δ pos
  obtain ⟨radius,rpos,small⟩ := common_margin radii hr
  obtain ⟨w,lo,hi⟩ := exists_rat_btwn rpos
  refine ⟨δ,pos,fun V i => lower (V,i),w,by exact_mod_cast lo,?_⟩
  intro i r x inside
  have near : dist x (s i:ℝ) < radii (i,r) := by
    rw [Real.dist_eq]; exact (inside.trans hi).trans_le (small (i,r))
  simpa only [Real.dist_eq] using good (i,r) near

open Classical in
/-- §3, fixed normals. The group raises can be chosen rationally in the given
open box while meeting all basis tests at all retained sets and probes. -/
theorem generic_on_slices [Fintype G] (rows : R → BlockingRow X) (group : R → Option G)
    (unraised : S → R → ℝ) (allowed : Set (G → ℝ)) (isOpen : IsOpen allowed) (has : allowed.Nonempty) :
    ∃ p : G → ℚ, (fun g => (p g:ℝ)) ∈ allowed ∧ ∀ (V : Set X) (s : S),
      (fun g => (p g:ℝ)) ∈ genericParameters (groupedSlack (restrictedNormal rows V)
        (fun r => unraised s r.val) (fun r => group r.val)) := by
  classical
  let tests := Σ V : Set X, S × (RowBasis (restrictedNormal rows V) × SupportedRows rows V)
  let f : tests → (G → ℝ) →ᵃ[ℝ] ℝ := fun ⟨V,s,key⟩ =>
    groupedSlack (restrictedNormal rows V) (fun r => unraised s r.val) (fun r => group r.val) key
  obtain ⟨p,box,generic⟩ := exists_rational_generic f allowed isOpen has
  exact ⟨p,box,fun V s k => generic ⟨V,s,k⟩⟩

end HirschJournal.FixedNormals
