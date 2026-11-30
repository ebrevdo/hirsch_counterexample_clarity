import HirschJournal.Normalize

/-!
# The two convex clock floors (§3)

A jump in slope is represented by the positive part of a linear function.
The floor with K jumps is the maximum of at most K+1 affine functions.
Two such floors realize the rise and reset prescribed for each episode.
-/

noncomputable section

open Set AffineMap
open scoped BigOperators

namespace HirschJournal.ClockFloors

variable {K : Type} [Fintype K]

/-- The times and nonnegative sizes of the jumps in the slope of one floor. -/
structure Jumps (K : Type) where
  time : K → ℝ
  size : K → ℝ
  nonneg : ∀ i, 0 ≤ size i

namespace Jumps

variable (jumps : Jumps K)

def value (x : ℝ) : ℝ := 1 + ∑ i, jumps.size i * max (x-jumps.time i) 0

theorem one_le (x : ℝ) : 1 ≤ jumps.value x := by
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (jumps.nonneg i) (le_max_right ..))

/-- The through ending at a selected jump time, including simultaneous jumps. -/
def through : Option K → Finset K
  | none => ∅
  | some i => Finset.univ.filter (fun j => jumps.time j ≤ jumps.time i)

def arm (k : Option K) : ℝ →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ ℝ 1 + ∑ i ∈ jumps.through k,
    jumps.size i • (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (jumps.time i))

theorem arm_apply (k : Option K) (x : ℝ) :
    jumps.arm k x = 1 + ∑ i ∈ jumps.through k, jumps.size i * (x-jumps.time i) := by
  classical
  change 1 + ((∑ i ∈ jumps.through k, jumps.size i • (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (jumps.time i))) : ℝ →ᵃ[ℝ] ℝ) x = _
  congr 1
  induction jumps.through k using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [Finset.sum_insert hi,ih,smul_eq_mul]

theorem arm_le (k : Option K) (x : ℝ) : jumps.arm k x ≤ jumps.value x := by
  rw [arm_apply,value]
  gcongr
  refine (Finset.sum_le_sum (fun i (_ : i ∈ jumps.through k) =>
    mul_le_mul_of_nonneg_left (le_max_left _ 0) (jumps.nonneg i))).trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  exact fun i _ _ => mul_nonneg (jumps.nonneg i) (le_max_right ..)

/-- §3. One of the affine floor arms is active at any prescribed time. -/
theorem attained (x : ℝ) : ∃ k, jumps.arm k x = jumps.value x := by
  classical
  let active := Finset.univ.filter (fun i => jumps.time i ≤ x)
  have part : ∃ k, jumps.through k = active := by
    by_cases nonempty : active.Nonempty
    · obtain ⟨i,hi,maximal⟩ := Finset.exists_max_image active jumps.time nonempty
      refine ⟨some i,?_⟩
      ext j
      simp only [through,active,Finset.mem_filter,Finset.mem_univ,true_and]
      have last : jumps.time i ≤ x := (Finset.mem_filter.mp hi).2
      exact ⟨fun h => h.trans last,fun h => maximal j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
    · exact ⟨none,(Finset.not_nonempty_iff_eq_empty.mp nonempty).symm⟩
  obtain ⟨k,hk⟩ := part
  refine ⟨k,?_⟩
  rw [arm_apply,hk,value,add_right_inj]
  unfold active
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases leq : jumps.time i ≤ x
  · simp [leq]
  · simp [leq,max_eq_right (sub_nonpos.mpr (le_of_not_ge leq))]

/-- Install the arm as an individual floor on the chosen clock coordinate. -/
def row {Y : Type} [Fintype Y] (i : Y) (k : Option K) : BlockingRow Y :=
  { BlockingRow.zeroFloor i with bound := jumps.arm k }

theorem row_slack {Y : Type} [Fintype Y] (i : Y) (k : Option K) (p : Point Y) :
    (jumps.row i k).slack p = p.2 i - jumps.arm k p.1 := by
  change (BlockingRow.zeroFloor i).normal p.2 - _ = _
  rw [BlockingRow.zeroFloor_normal]
  rfl

theorem rows_iff {Y : Type} [Fintype Y] (i : Y) (p : Point Y) :
    (∀ k, 0 ≤ (jumps.row i k).slack p) ↔ jumps.value p.1 ≤ p.2 i := by
  constructor
  · intro rows
    obtain ⟨k,eq⟩ := jumps.attained p.1
    have hr := rows k
    rwa [row_slack,eq,sub_nonneg] at hr
  · intro bound k
    rw [row_slack,sub_nonneg]
    exact (jumps.arm_le k p.1).trans bound

end Jumps

/-- Each pulse rises over an inner interval and resets just after the episode. -/
structure Pulse where
  start : ℝ
  stop : ℝ
  reset : ℝ
  finish : ℝ
  rise : start < stop
  plateau : stop ≤ reset
  fall : reset < finish

namespace Pulse

def ramp (a b x : ℝ) := (max (x-a) 0 - max (x-b) 0)/(b-a)

theorem ramp_before {a b x : ℝ} (ab : a < b) (h : x ≤ a) : ramp a b x = 0 := by
  simp [ramp,max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr (h.trans ab.le))]

theorem ramp_after {a b x : ℝ} (ab : a < b) (h : b ≤ x) : ramp a b x = 1 := by
  rw [ramp,max_eq_left (sub_nonneg.mpr (ab.le.trans h)),max_eq_left (sub_nonneg.mpr h)]
  convert div_self (sub_ne_zero.mpr ab.ne') using 1
  ring

def profile (p : Pulse) (M x : ℝ) := M*(ramp p.start p.stop x - ramp p.reset p.finish x)

theorem before (p : Pulse) (M : ℝ) {x : ℝ} (h : x ≤ p.start) : p.profile M x = 0 := by
  simp [profile,ramp_before p.rise h,ramp_before p.fall ((h.trans p.rise.le).trans p.plateau)]

theorem after (p : Pulse) (M : ℝ) {x : ℝ} (h : p.finish ≤ x) : p.profile M x = 0 := by
  simp [profile,ramp_after p.rise ((p.plateau.trans p.fall.le).trans h),ramp_after p.fall h]

theorem high (p : Pulse) (M : ℝ) {x : ℝ} (h : x ∈ Icc p.stop p.reset) : p.profile M x = M := by
  simp [profile,ramp_after p.rise h.1,ramp_before p.fall h.2]

end Pulse

/-- §3. Assign the upward slope jumps to A and the downward jumps to C. -/
def floor (p : K → Pulse) (M : ℝ) (hM : 0 ≤ M) (late : Bool) : Jumps (K × Bool) where
  time k := if k.2 then (if late then (p k.1).reset else (p k.1).finish)
    else (if late then (p k.1).stop else (p k.1).start)
  size k := if k.2 then M / ((p k.1).finish - (p k.1).reset) else M / ((p k.1).stop - (p k.1).start)
  nonneg k := by
    split
    · exact div_nonneg hM (sub_nonneg.mpr (p k.1).fall.le)
    · exact div_nonneg hM (sub_nonneg.mpr (p k.1).rise.le)

/-- The difference of the two convex floors is the sum of the prescribed pulses. -/
theorem floor_difference (p : K → Pulse) (M : ℝ) (hM : 0 ≤ M) (x : ℝ) :
    (floor p M hM false).value x - (floor p M hM true).value x =
      ∑ k, (p k).profile M x := by
  simp only [Jumps.value,Fintype.sum_prod_type,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [floor,Pulse.profile,Pulse.ramp,div_eq_mul_inv]
  ring

/-- If one pulse is selected and every other pulse is outside its support,
the floor difference is exactly the selected pulse, including the two phases
on which the difference is respectively zero and 3Q+1. -/
theorem single_episode (p : K → Pulse) (M : ℝ) (hM : 0 ≤ M) (i : K) (x : ℝ)
    (isolated : ∀ j, j ≠ i → x ≤ (p j).start ∨ (p j).finish ≤ x) :
    (floor p M hM false).value x - (floor p M hM true).value x = (p i).profile M x := by
  rw [floor_difference]
  apply Finset.sum_eq_single i
  · intro j _ ne
    rcases isolated j ne with left | right
    · exact (p j).before M left
    · exact (p j).after M right
  · simp

end HirschJournal.ClockFloors
