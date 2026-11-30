import HirschJournal.Normalize
import HirschJournal.Allowance
import HirschJournal.FoldedCells
import Mathlib.Tactic.Positivity

/-!
# Translated affine rows for a folded crossing (Appendix B)

The chart of each closed cell reads one copy of the original time interval.
A common translation of the transverse coordinates makes the active chart
the largest affine bound for every row. Its transverse normal stays fixed,
including when two charts agree at a knot.
-/

noncomputable section

open Set AffineMap
open scoped BigOperators

namespace HirschJournal.FoldedRows

variable {I R : Type} [Fintype I]

private def affine (offset slope : ℝ) : ℝ →ᵃ[ℝ] ℝ :=
  lineMap offset (offset+slope)

private theorem affine_apply (offset slope x : ℝ) : affine offset slope x = offset+slope*x := by
  rw [affine, lineMap_apply_ring]
  ring

/-- The orientation of a cell alternates from left to right. -/
def orientation (k : ℕ) : ℝ := (-1)^k

theorem orientation_cases (k : ℕ) : orientation k = 1 ∨ orientation k = -1 := by
  induction k with
  | zero => exact Or.inl (by norm_num [orientation])
  | succ k ih =>
    rcases ih with h|h
    · exact Or.inr (by simpa [orientation,pow_succ] using h)
    · exact Or.inl (by simp [orientation,pow_succ,show (-1:ℝ)^k = -1 from h])

/-- The affine extension of the alternating time reading on cell k. -/
def time (m k : ℕ) : ℝ →ᵃ[ℝ] ℝ :=
  affine ((1-orientation k)/2 - orientation k*k) (orientation k*m)

theorem time_apply (m k : ℕ) (x : ℝ) :
    time m k x = (1-orientation k)/2 + orientation k * ((m:ℝ)*x-k) := by
  rw [time,affine_apply]
  ring

/-- The affine extension of M times the sum of all preceding hinges. -/
def correction (m : ℕ) (M : ℝ) (k : ℕ) : ℝ →ᵃ[ℝ] ℝ :=
  affine (-M*((k:ℝ)*(k+1))/(2*m)) (M*k)

theorem correction_succ (m : ℕ) (hm : 0 < m) (M : ℝ) (k : ℕ) (x : ℝ) :
    correction m M (k+1) x - correction m M k x = M*(x-((k+1:ℕ):ℝ)/m) := by
  simp only [correction,affine_apply,Nat.cast_succ]
  have hp : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

theorem time_succ (m k : ℕ) (hm : 0 < m) (x : ℝ) :
    time m (k+1) x-time m k x = -2*(m:ℝ)*orientation k*(x-((k+1:ℕ):ℝ)/m) := by
  simp only [time_apply,Nat.cast_succ,orientation,pow_succ]
  have hp : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

/-- The time and translated transverse point read on this cell. -/
def read (m : ℕ) (M : ℝ) (k : ℕ) (p : Point I) : Point I :=
  (time m k p.1, fun i => p.2 i - correction m M k p.1)

/-- One affine copy of an input row, with exactly its original transverse normal. -/
def arm (m : ℕ) (M : ℝ) (k : ℕ) (r : BlockingRow I) : BlockingRow I :=
  { r with bound := r.bound.comp (time m k) + r.totalWeight • correction m M k }

omit [Fintype I] in
private theorem bound_affine (r : BlockingRow I) (x : ℝ) :
    r.bound x = r.bound 0 + r.bound.linear 1 * x := by
  have add := r.bound.map_vadd (0:ℝ) x
  have scale := r.bound.linear.map_smul x (1:ℝ)
  simp only [vadd_eq_add,add_zero] at add
  simp only [smul_eq_mul,mul_one] at scale
  rw [add,scale,add_comm,mul_comm]

/-- The common correction dominates the drop in slope at all successive knots. -/
def LargeEnough (m : ℕ) (M : ℝ) (rows : R → BlockingRow I) : Prop :=
  ∀ i, 2*(m:ℝ)*|(rows i).bound.linear 1| < (rows i).totalWeight*M

theorem exists_largeEnough [Finite R] (m : ℕ) (rows : R → BlockingRow I) :
    ∃ M : ℝ, 0 < M ∧ LargeEnough m M rows := by
  obtain ⟨b,hb⟩ := Finite.bddAbove_range (fun i => 2*(m:ℝ)*|(rows i).bound.linear 1| / (rows i).totalWeight)
  refine ⟨max 0 b+1,by have := le_max_left (0:ℝ) b; linarith,?_⟩
  intro i
  have bound := hb (mem_range_self i)
  have strict := bound.trans_lt (show b < max 0 b+1 by have := le_max_right (0:ℝ) b; linarith)
  simpa only [mul_comm] using (div_lt_iff₀ (rows i).totalWeight_pos).mp strict

/-- The translation strength may be an integer, also for rational input data. -/
theorem exists_integer_largeEnough [Finite R] (m : ℕ) (rows : R → BlockingRow I) :
    ∃ M : ℕ, 0 < M ∧ LargeEnough m M rows := by
  obtain ⟨bound,pos,large⟩ := exists_largeEnough m rows
  obtain ⟨M,greater⟩ := exists_nat_gt bound
  refine ⟨M,by exact_mod_cast pos.trans greater,fun i => ?_⟩
  exact (large i).trans (mul_lt_mul_of_pos_left greater (rows i).totalWeight_pos)

theorem arm_succ (m : ℕ) (hm : 0 < m) (M : ℝ) (k : ℕ) (r : BlockingRow I) (x : ℝ) :
    (arm m M (k+1) r).bound x - (arm m M k r).bound x =
      (r.totalWeight*M-2*(m:ℝ)*orientation k*r.bound.linear 1)*(x-((k+1:ℕ):ℝ)/m) := by
  change r.bound (time m (k+1) x) + r.totalWeight * correction m M (k+1) x -
      (r.bound (time m k x) + r.totalWeight * correction m M k x) = _
  rw [bound_affine r (time m (k+1) x),bound_affine r (time m k x)]
  linear_combination r.totalWeight * correction_succ m hm M k x + r.bound.linear 1 * time_succ m k hm x

private theorem jump_pos {m : ℕ} {M : ℝ} {r : BlockingRow I}
    (large : 2*(m:ℝ)*|r.bound.linear 1| < r.totalWeight*M) (k : ℕ) :
    0 < r.totalWeight*M-2*(m:ℝ)*orientation k*r.bound.linear 1 := by
  have h := le_abs_self (r.bound.linear 1)
  have hn := neg_le_abs (r.bound.linear 1)
  have pos : 0 ≤ 2*(m:ℝ) := by positivity
  rcases orientation_cases k with hk|hk
  · rw [hk]; linarith [mul_le_mul_of_nonneg_left h pos]
  · rw [hk]; linarith [mul_le_mul_of_nonneg_left hn pos]

private theorem chain_le {v : ℕ → ℝ} {a b : ℕ} (ab : a ≤ b)
    (step : ∀ i, a ≤ i → i < b → v i ≤ v (i+1)) : v a ≤ v b := by
  induction b, ab using Nat.le_induction with
  | base => rfl
  | succ b ab ih =>
    exact (ih (fun i ai ib => step i ai (by omega))).trans (step b ab (by omega))

/-- On the whole closed cell, its own arm is greatest among all affine arms. -/
theorem active_dominates {m : ℕ} (hm : 0 < m) {M : ℝ} {r : BlockingRow I}
    (large : 2*(m:ℝ)*|r.bound.linear 1| < r.totalWeight*M) {k : ℕ} {x : ℝ}
    (cell : x ∈ Icc ((k:ℝ)/m) (((k+1:ℕ):ℝ)/m)) (j : ℕ) :
    (arm m M j r).bound x ≤ (arm m M k r).bound x := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  rcases le_total j k with jk|kj
  · apply chain_le jk
    intro i _ ik
    have il : (((i+1:ℕ):ℝ)/m) ≤ x :=
      (div_le_div_of_nonneg_right (by exact_mod_cast ik) pos.le).trans cell.1
    have h := mul_nonneg (jump_pos large i).le (sub_nonneg.mpr il)
    rwa [← arm_succ m hm M i r x,sub_nonneg] at h
  · have h := chain_le (v := fun i => -(arm m M i r).bound x) kj (by
      intro i ki _
      have ir : x ≤ (((i+1:ℕ):ℝ)/m) := cell.2.trans
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ ki) pos.le)
      have diff := mul_nonpos_of_nonneg_of_nonpos (jump_pos large i).le (sub_nonpos.mpr ir)
      rw [← arm_succ m hm M i r x,sub_nonpos] at diff
      exact neg_le_neg diff)
    exact neg_le_neg_iff.mp h

/-- The active slack equals the original slack after undoing the translation. -/
theorem active_slack (m : ℕ) (M : ℝ) (k : ℕ) (r : BlockingRow I) (p : Point I) :
    (arm m M k r).slack p = r.slack (read m M k p) := by
  rw [BlockingRow.slack_eq_sum,BlockingRow.slack_eq_sum]
  change (∑ i, r.coefficients i*p.2 i) -
    (r.bound (time m k p.1) + (∑ i, r.coefficients i)*correction m M k p.1) =
    (∑ i, r.coefficients i*(p.2 i - correction m M k p.1)) - r.bound (time m k p.1)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring


/-- Install one row for each pair consisting of a cell and an original row. -/
def system {Γ : Type} {h : ℕ} (s : System Γ h) (m : ℕ) (hm : 0 < m) (M : ℝ) : System Γ h where
  Coord := s.Coord
  Row := Fin m × s.Row
  rows ij := arm m M ij.1.val (s.rows ij.2)
  roots := s.roots
  floors i := by
    obtain ⟨r,w,hw,eq⟩ := s.floors i
    exact ⟨(⟨0,hm⟩,r),w,hw,eq⟩

theorem row_count {Γ : Type} {h : ℕ} (s : System Γ h) (m : ℕ) (hm : 0 < m) (M : ℝ) :
    Fintype.card (system s m hm M).Row = m * Fintype.card s.Row := by
  change Fintype.card (Fin m × s.Row) = _
  simp

variable {Γ : Type} {h : ℕ} {s : System Γ h} {m : ℕ} {M : ℝ}

private theorem active_slack_le (hm : 0 < m) (large : LargeEnough m M s.rows)
    {k : Fin m} {p : Point s.Coord} (cell : p.1 ∈ Icc (((k:ℕ):ℝ)/m) (((k.val+1:ℕ):ℝ)/m))
    (j : Fin m) (r : s.Row) :
    (s.rows r).slack (read m M k p) ≤ (arm m M j (s.rows r)).slack p := by
  rw [← active_slack m M k]
  change (s.rows r).normal p.2 - _ ≤ (s.rows r).normal p.2 - _
  exact sub_le_sub_left (active_dominates hm (large r) cell j) _

/-- Feasibility on each closed cell is equivalent to feasibility of its reading. -/
theorem feasible_iff (hm : 0 < m) (large : LargeEnough m M s.rows) {k : Fin m} {p : Point s.Coord}
    (cell : p.1 ∈ Icc (((k:ℕ):ℝ)/m) (((k.val+1:ℕ):ℝ)/m)) :
    Feasible (system s m hm M).rows p ↔ Feasible s.rows (read m M k p) := by
  constructor
  · intro feasible r
    rw [← active_slack m M k]
    exact feasible (k,r)
  · intro feasible jr
    exact (feasible jr.2).trans (active_slack_le hm large cell jr.1 jr.2)

/-- The restricted transverse kernel agrees even at a knot shared by two cells. -/
theorem restrictedKernel_eq (hm : 0 < m) (large : LargeEnough m M s.rows) {k : Fin m}
    {p : Point s.Coord} (cell : p.1 ∈ Icc (((k:ℕ):ℝ)/m) (((k.val+1:ℕ):ℝ)/m))
    (feasible : Feasible (system s m hm M).rows p) (U : Set s.Coord) [Fintype U] :
    restrictedKernel (ι := s.Coord) (system s m hm M).rows U p =
      restrictedKernel s.rows U (read m M k p) := by
  ext z
  simp only [restrictedKernel,Submodule.mem_iInf]
  constructor
  · intro hz row
    obtain ⟨r,sup,zero⟩ := row
    exact hz ⟨(k,r),sup,(active_slack m M k (s.rows r) p).trans zero⟩
  · intro hz row
    obtain ⟨⟨j,r⟩,sup,zero⟩ := row
    have lower := (feasible_iff hm large cell).mp feasible r
    have upper := active_slack_le hm large cell j r
    change (arm m M j (s.rows r)).slack p = 0 at zero
    exact hz ⟨r,sup,le_antisymm (upper.trans_eq zero) lower⟩

/-- Every certificate, with any dimension allowance, transfers through a closed cell. -/
theorem qualifiesAt_iff (J : ℕ) (hm : 0 < m) (large : LargeEnough m M s.rows) {k : Fin m}
    {p : Point s.Coord} (cell : p.1 ∈ Icc (((k:ℕ):ℝ)/m) (((k.val+1:ℕ):ℝ)/m)) :
    QualifiesAt J (system s m hm M).roots (system s m hm M).rows p ↔
      QualifiesAt J s.roots s.rows (read m M k p) := by
  change QualifiesAt J s.roots (fun ij : Fin m × s.Row => arm m M ij.1 (s.rows ij.2)) p ↔ _
  constructor
  · rintro ⟨U,finiteU,feas,viable,bound⟩
    exact ⟨U,finiteU,(feasible_iff hm large cell).mp feas,viable,
      (restrictedKernel_eq hm large cell feas U) ▸ bound⟩
  · rintro ⟨U,finiteU,feas,viable,bound⟩
    have outer := (feasible_iff hm large cell).mpr feas
    exact ⟨U,finiteU,outer,viable,(restrictedKernel_eq hm large cell outer U).symm ▸ bound⟩

/-- The reading on a fixed cell is an affine map in all coordinates. -/
def readAffine (I : Type) (m : ℕ) (M : ℝ) (k : ℕ) : Point I →ᵃ[ℝ] Point I :=
  let x := (LinearMap.fst ℝ ℝ (I → ℝ)).toAffineMap
  let y := (LinearMap.snd ℝ ℝ (I → ℝ)).toAffineMap
  let diagonal := (LinearMap.pi (fun _ : I => (LinearMap.id : ℝ →ₗ[ℝ] ℝ))).toAffineMap
  ((time m k).comp x).prod (y - diagonal.comp ((correction m M k).comp x))

/-- Pull back an outer portion on one cell with the original parameter and break set. -/
def readPath {J : ℕ} (hm : 0 < m) (large : LargeEnough m M s.rows)
    {domain part : Passage} (path : System.PathAt J (system s m hm M) domain)
    (within : part.Within domain) {k : Fin m}
    (cell : MapsTo path.time part.interval (Icc (((k:ℕ):ℝ)/m) (((k.val+1:ℕ):ℝ)/m))) :
    System.PathAt J s part where
  point := readAffine s.Coord m M k ∘ path.point
  breaks := path.breaks
  continuous := (readAffine s.Coord m M k).continuous_of_finiteDimensional.comp_continuousOn
    (path.continuous.mono (Icc_subset_Icc within.1 within.2))
  affine piece inside noBreak := by
    obtain ⟨f,hf⟩ := path.affine piece (Passage.within_trans inside within) noBreak
    exact ⟨(readAffine s.Coord m M k).comp f,fun _ ht => congrArg _ (hf ht)⟩
  qualifying t ht := (qualifiesAt_iff J hm large (cell ht)).mp
    (path.qualifying t (Icc_subset_Icc within.1 within.2 ht))


/-- The physical time interval of a cell. -/
def cellPassage (m : ℕ) (hm : 0 < m) (k : Fin m) : Passage where
  left := (k.val:ℝ)/m
  right := ((k.val+1:ℕ):ℝ)/m
  left_lt_right := div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self _) (by exact_mod_cast hm)

/-- A passage across either orientation of a cell reads a passage across the unit slab. -/
theorem crosses_unit {m : ℕ} (hm : 0 < m) (k : Fin m) {part : Passage} {f : ℝ → ℝ}
    (cross : part.Crosses f (cellPassage m hm k)) :
    part.Crosses (time m k ∘ f) ⟨0,1,zero_lt_one⟩ := by
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  have bounds (t) (ht : t ∈ part.interval) : (k.val:ℝ) ≤ (m:ℝ)*f t ∧ (m:ℝ)*f t ≤ k.val+1 := by
    obtain ⟨lo,hi⟩ := cross.1 ht
    exact ⟨by simpa [mul_comm] using (div_le_iff₀ pos).mp lo,
      by simpa [mul_comm] using (le_div_iff₀ pos).mp hi⟩
  have ends : (f part.left = (k.val:ℝ)/m ∧ f part.right = ((k.val+1:ℕ):ℝ)/m) ∨
      (f part.left = ((k.val+1:ℕ):ℝ)/m ∧ f part.right = (k.val:ℝ)/m) := cross.2
  have low : (m:ℝ)*((k.val:ℝ)/m) = k.val := by field_simp
  have high : (m:ℝ)*(((k.val+1:ℕ):ℝ)/m) = k.val+1 := by push_cast; field_simp
  constructor
  · intro t ht
    obtain ⟨lo,hi⟩ := bounds t ht
    change 0 ≤ time m k (f t) ∧ time m k (f t) ≤ 1
    rw [time_apply]
    rcases orientation_cases k with hk|hk <;> rw [hk] <;> constructor <;> linarith
  · change (time m k (f part.left) = 0 ∧ time m k (f part.right) = 1) ∨
        (time m k (f part.left) = 1 ∧ time m k (f part.right) = 0)
    rw [time_apply,time_apply]
    rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r,low,high] <;>
      rcases orientation_cases k with hk|hk <;> rw [hk] <;> norm_num

/-- Each enclosed whole cell contributes the full original crossing cost. The
indexing may be in any order, and the physical path may backtrack. -/
theorem charge_cells {J D n : ℕ} (hm : 0 < m) (large : LargeEnough m M s.rows)
    (hard : ∀ (part : Passage) (path : System.PathAt J s part),
      part.Crosses path.time ⟨0,1,zero_lt_one⟩ → D ≤ part.breakCount path.breaks)
    {p : Passage} (path : System.PathAt J (system s m hm M) p) (cells : Fin n ↪ Fin m)
    (enclosed :
      ((∀ i, path.time p.left ≤ (cellPassage m hm (cells i)).left) ∧
       (∀ i, (cellPassage m hm (cells i)).right ≤ path.time p.right)) ∨
      ((∀ i, path.time p.right ≤ (cellPassage m hm (cells i)).left) ∧
       (∀ i, (cellPassage m hm (cells i)).right ≤ path.time p.left))) :
    n*D ≤ p.breakCount path.breaks := by
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  have before {i j : Fin m} (less : i < j) :
      (cellPassage m hm i).right ≤ (cellPassage m hm j).left := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast less) pos.le
  have separated : Pairwise fun i j =>
      (cellPassage m hm (cells i)).right ≤ (cellPassage m hm (cells j)).left ∨
      (cellPassage m hm (cells j)).right ≤ (cellPassage m hm (cells i)).left := by
    intro i j ne
    exact (lt_or_gt_of_ne (cells.injective.ne ne)).imp before before
  obtain ⟨parts,within,disjoint,cross⟩ := Passage.trimSeparatedEpisodes
    (continuous_fst.comp_continuousOn path.continuous) (fun i => cellPassage m hm (cells i)) separated enclosed
  apply Passage.mul_le_breakCount path.breaks parts within disjoint
  intro i
  let inner := readPath hm large path (within i) (k := cells i) (cross i).1
  exact hard _ inner (crosses_unit hm (cells i) (cross i))


/-- The chart's translation equals the manuscript's convex sum of all hinges,
including at either endpoint of its cell. -/
theorem correction_eq_hinges {m : ℕ} (hm : 0 < m) (M : ℝ) (k : Fin m) {x : ℝ}
    (cell : x ∈ (cellPassage m hm k).interval) :
    correction m M k x = M * ∑ i ∈ Finset.range (m-1), max (x-((i+1:ℕ):ℝ)/m) 0 := by
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  have previousHinges (n : ℕ) : correction m M n x = M * ∑ i ∈ Finset.range n, (x-((i+1:ℕ):ℝ)/m) := by
    induction n with
    | zero => simp [correction,affine_apply]
    | succ n ih =>
      rw [Finset.sum_range_succ,mul_add,← ih]
      linarith [correction_succ m hm M n x]
  rw [previousHinges]
  congr 1
  calc
    _ = ∑ i ∈ Finset.range k.val, max (x-((i+1:ℕ):ℝ)/m) 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      have le : i+1 ≤ k.val := Finset.mem_range.mp hi
      have base : ((i+1:ℕ):ℝ)/m ≤ (k.val:ℝ)/m :=
        div_le_div_of_nonneg_right (by exact_mod_cast le) pos.le
      exact (max_eq_left (sub_nonneg.mpr (base.trans cell.1))).symm
    _ = _ := by
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega : k.val ≤ m-1)
      · intro i _ outside
        have le : k.val ≤ i := by simpa using outside
        have endBound : ((k.val+1:ℕ):ℝ)/m ≤ ((i+1:ℕ):ℝ)/m :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ le) pos.le
        exact max_eq_right (sub_nonpos.mpr (cell.2.trans endBound))

/-- Distinct arms can be jointly greatest on a closed cell only at the knot
they share. The two defining rows there have the same transverse normal. -/
theorem matching_arms {m : ℕ} (hm : 0 < m) {M : ℝ} {r : BlockingRow I}
    (large : 2*(m:ℝ)*|r.bound.linear 1| < r.totalWeight*M) {k : Fin m} {x : ℝ}
    (cell : x ∈ (cellPassage m hm k).interval) {j : Fin m}
    (equal : (arm m M j r).bound x = (arm m M k r).bound x) :
    j = k ∨ (j.val+1 = k.val ∧ x=(k.val:ℝ)/m) ∨
      (k.val+1 = j.val ∧ x=((k.val+1:ℕ):ℝ)/m) := by
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  rcases lt_trichotomy j k with less|same|greater
  · right; left
    have step : ((j.val+1:ℕ):ℝ)/m ≤ (k.val:ℝ)/m :=
      div_le_div_of_nonneg_right (by exact_mod_cast less) pos.le
    have le := active_dominates hm large cell (j.val+1)
    rw [← equal] at le
    have diff := arm_succ m hm M j r x
    have zero : x ≤ ((j.val+1:ℕ):ℝ)/m := by
      by_contra! lt
      exact (not_lt_of_ge le) (sub_pos.mp (diff.symm ▸ mul_pos (jump_pos large j) (sub_pos.mpr lt)))
    have eq := le_antisymm step (cell.1.trans zero)
    have same : j.val+1 = k.val := by exact_mod_cast (div_left_inj' pos.ne').mp eq
    exact ⟨same,le_antisymm (zero.trans step) cell.1⟩
  · exact Or.inl same
  · right; right
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (show j.val ≠ 0 by change k.val < j.val at greater; omega)
    have order : k.val+1 ≤ l+1 := by change k.val < j.val at greater; omega
    have step : ((k.val+1:ℕ):ℝ)/m ≤ ((l+1:ℕ):ℝ)/m :=
      div_le_div_of_nonneg_right (by exact_mod_cast order) pos.le
    have le := active_dominates hm large cell l
    rw [← equal,hl] at le
    have diff := arm_succ m hm M l r x
    have zero : ((l+1:ℕ):ℝ)/m ≤ x := by
      by_contra! lt
      have neg := mul_neg_of_pos_of_neg (jump_pos large l) (sub_neg.mpr lt)
      rw [← diff] at neg
      exact (not_lt_of_ge le) (sub_neg.mp neg)
    have eq := le_antisymm step (zero.trans cell.2)
    have same : k.val+1 = l+1 := by exact_mod_cast (div_left_inj' pos.ne').mp eq
    exact ⟨same.trans hl.symm,le_antisymm cell.2 (step.trans zero)⟩

/-- Appendix B, folding a crossing. The exact whole-cell count multiplies the
original lower bound, in either orientation of the endpoint times. -/
theorem folded_cost {J D : ℕ} (hm : 0 < m) (large : LargeEnough m M s.rows)
    (hard : ∀ (part : Passage) (path : System.PathAt J s part),
      part.Crosses path.time ⟨0,1,zero_lt_one⟩ → D ≤ part.breakCount path.breaks)
    {p : Passage} (path : System.PathAt J (system s m hm M) p) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (ends : (path.time p.left = a ∧ path.time p.right = b) ∨
            (path.time p.right = a ∧ path.time p.left = b)) :
    (⌊(m:ℝ)*b⌋₊ - ⌈(m:ℝ)*a⌉₊)*D ≤ p.breakCount path.breaks := by
  classical
  let whole := (Finset.range m).filter (fun j : ℕ => a ≤ (j:ℝ)/m ∧ ((j+1:ℕ):ℝ)/m ≤ b)
  let ordered := whole.orderIsoOfFin (rfl : whole.card = whole.card)
  let cells : Fin whole.card ↪ Fin m :=
    ⟨fun i => ⟨(ordered i).val, Finset.mem_range.mp (Finset.mem_filter.mp (ordered i).property).1⟩,
      fun _ _ h => ordered.injective (Subtype.ext (congrArg Fin.val h))⟩
  have inside (i : Fin whole.card) : a ≤ (cellPassage m hm (cells i)).left ∧
      (cellPassage m hm (cells i)).right ≤ b := (Finset.mem_filter.mp (ordered i).property).2
  rw [← FoldedCells.whole_cells hm ha hab hb]
  apply charge_cells hm large hard path cells
  rcases ends with ⟨l,r⟩|⟨r,l⟩
  · exact Or.inl ⟨fun i => l ▸ (inside i).1,fun i => r ▸ (inside i).2⟩
  · exact Or.inr ⟨fun i => r ▸ (inside i).1,fun i => l ▸ (inside i).2⟩

end HirschJournal.FoldedRows

