import HirschJournal.OneChord
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith

/-!
# The initial marked floor (§2)

Three disjoint request trees force every viable set to retain three coordinates.
A qualifying chord would touch the marked floor at an interior parameter. The two
distinct supporting lines there cannot both agree with that chord.
-/

noncomputable section

open AffineMap Set
open scoped BigOperators

namespace HirschJournal.InitialFloor

universe u

/-- §2. Words of length at most the depth, with the empty word at the root. -/
def Word (Γ : Type u) : ℕ → Type u
  | 0 => PUnit
  | h + 1 => Option (Γ × Word Γ h)

instance wordFinite {Γ : Type u} [Fintype Γ] : (h : ℕ) → Fintype (Word Γ h)
  | 0 => inferInstanceAs (Fintype PUnit)
  | h + 1 =>
    letI : Fintype (Word Γ h) := wordFinite h
    inferInstanceAs (Fintype (Option (Γ × Word Γ h)))

/-- §2. Each letter offers the one child obtained by extending the word. -/
def tree {Γ ι : Type u} : {h : ℕ} → (Word Γ h → ι) → Request ι Γ h
  | 0, f => f PUnit.unit
  | _ + 1, f => (f none, fun letter => [tree (fun child => f (some (letter, child)))])

/-- §2. Serving one root requires retaining an actual word in that tree. -/
theorem serves_tree {Γ ι : Type u} (U : Set ι) : {h : ℕ} → (f : Word Γ h → ι) →
    (tree f).Serves U → ∃ w, f w ∈ U
  | 0, _, served => ⟨PUnit.unit, served⟩
  | _ + 1, f, served => by
    obtain hit | ⟨letter, all⟩ := served
    · exact ⟨none, hit⟩
    · obtain ⟨word, member⟩ := serves_tree U (fun w => f (some (letter, w)))
        (all _ (List.mem_singleton_self _))
      exact ⟨some (letter, word), member⟩

/-- Appendix B. Each initial tree uses its own copy of the word coordinates. -/
def rootsWithCount (count : ℕ) (Γ : Type u) (h : ℕ) :
    List (Request (Fin count × Word Γ h) Γ h) :=
  List.ofFn (fun j : Fin count => tree (fun w => (j,w)))

/-- Appendix B. Serving all the roots selects distinct coordinates, one per tree. -/
theorem rootsWithCount_retained {Γ : Type u} {count h : ℕ} {U : Set (Fin count × Word Γ h)}
    [Fintype U] (serves : Viable (rootsWithCount count Γ h) U) : count ≤ Fintype.card U := by
  have perTree (j : Fin count) : ∃ w, (j,w) ∈ U :=
    serves_tree U (fun w => (j,w)) (serves _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
  choose word retained using perTree
  let f (j : Fin count) : U := ⟨(j, word j), retained j⟩
  have injective : Function.Injective f := fun _ _ he => congrArg (fun u : U => u.val.1) he
  simpa using Fintype.card_le_of_injective f injective

/-- §2 takes three trees to exceed the transverse allowance of two. -/
def roots (Γ : Type u) (h : ℕ) : List (Request (Fin 3 × Word Γ h) Γ h) :=
  rootsWithCount 3 Γ h

theorem three_retained {Γ : Type u} {h : ℕ} {U : Set (Fin 3 × Word Γ h)} [Fintype U]
    (serves : Viable (roots Γ h) U) : 3 ≤ Fintype.card U :=
  rootsWithCount_retained serves

/-- §2. One affine arm for every initial segment of the sorted marks. -/
def arm (cuts : Finset ℝ) : ℝ →ᵃ[ℝ] ℝ :=
  (cuts.card : ℝ) • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (1 - ∑ a ∈ cuts, a)

theorem arm_apply (cuts : Finset ℝ) (x : ℝ) : arm cuts x = 1 + ∑ a ∈ cuts, (x-a) := by
  have expand := Finset.sum_sub_distrib (s := cuts) (f := fun _ : ℝ => x) (g := fun a : ℝ => a)
  rw [expand]
  simp [arm, smul_eq_mul]
  ring

/-- §2. The floor shared by all coordinates. -/
def floor (marks : Finset ℝ) (x : ℝ) : ℝ := 1 + ∑ a ∈ marks, max (x-a) 0

/-- §2. The horizontal arm starts before the first mark. Each mark starts one
more arm, giving exactly one more floor row than there are marks. -/
def marksThrough (marks : Finset ℝ) : Option (↑marks) → Finset ℝ
  | none => ∅
  | some a => marks.filter (· ≤ a.val)

theorem arm_le_floor {marks cuts : Finset ℝ} (sub : cuts ⊆ marks) (x : ℝ) :
    arm cuts x ≤ floor marks x := by
  rw [arm_apply, floor]
  gcongr
  exact (Finset.sum_le_sum (fun a (_ : a ∈ cuts) => le_max_left (x-a) 0)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_right ..))

private theorem marksThrough_subset (marks : Finset ℝ) (part : Option (↑marks)) : marksThrough marks part ⊆ marks := by
  cases part <;> simp [marksThrough]

/-- §2. The largest mark at or before x selects an arm attaining the floor at x. -/
theorem exists_active_arm (marks : Finset ℝ) (x : ℝ) :
    ∃ part, arm (marksThrough marks part) x = floor marks x := by
  let cuts := marks.filter (· ≤ x)
  have arm_eq : arm cuts x = floor marks x := by
    rw [arm_apply, floor, Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : a ≤ x
    · simp [h]
    · simp [h, max_eq_right (sub_nonpos.mpr (le_of_lt (lt_of_not_ge h)))]
  by_cases present : cuts.Nonempty
  · let last := cuts.max' present
    have inCuts : last ∈ cuts := Finset.max'_mem cuts present
    have lastBound := (Finset.mem_filter.mp inCuts).2
    refine ⟨some ⟨last, (Finset.mem_filter.mp inCuts).1⟩, ?_⟩
    have same : marksThrough marks (some ⟨last, (Finset.mem_filter.mp inCuts).1⟩) = cuts := by
      ext a
      simp only [marksThrough, cuts, Finset.mem_filter]
      exact and_congr_right fun ha => ⟨(·.trans lastBound), fun h => Finset.le_max' cuts a
        (Finset.mem_filter.mpr ⟨ha,h⟩)⟩
    simpa [same] using arm_eq
  · exact ⟨none, by simpa [marksThrough, Finset.not_nonempty_iff_eq_empty.mp present] using arm_eq⟩

/-- §2. A floor row uses just one transverse coordinate. -/
def row {ι : Type*} [DecidableEq ι] (marks : Finset ℝ) (r : ι × Option (↑marks)) : BlockingRow ι where
  coefficients := Pi.single r.1 1
  nonneg_coefficients i := by simp [Pi.single_apply]; split <;> norm_num
  exists_pos_coefficient := ⟨r.1, by simp⟩
  bound := arm (marksThrough marks r.2)

theorem row_slack {ι : Type*} [Fintype ι] [DecidableEq ι] (marks : Finset ℝ)
    (r : ι × Option (↑marks)) (p : Point ι) :
    (row marks r).slack p = p.2 r.1 - arm (marksThrough marks r.2) p.1 := by
  rw [BlockingRow.slack_eq_sum]
  simp [row, Pi.single_apply]

theorem feasible_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (marks : Finset ℝ) (p : Point ι) :
    Feasible (row (ι := ι) marks) p ↔ ∀ i, floor marks p.1 ≤ p.2 i := by
  constructor
  · intro feasible i
    obtain ⟨part, exactArm⟩ := exists_active_arm marks p.1
    have bound := feasible (i,part)
    rwa [row_slack, exactArm, sub_nonneg] at bound
  · intro bound r
    rw [row_slack, sub_nonneg]
    exact (arm_le_floor (marksThrough_subset ..) _).trans (bound _)

/-- §2. A chord across a mark lies strictly above the marked floor there.
Only the summand for the chosen mark needs a strict Jensen inequality. -/
theorem strict_at_mark {marks : Finset ℝ} {a b m t : ℝ} (member : m ∈ marks)
    (left : a < m) (right : m < b) (inside : 0 < t) (before : t < 1)
    (time : (1-t)*a + t*b = m) :
    floor marks m < (1-t)*floor marks a + t*floor marks b := by
  have nonneg : 0 ≤ 1-t := by linarith
  have each (j : ℝ) : max (m-j) 0 ≤ (1-t)*max (a-j) 0 + t*max (b-j) 0 := by
    apply max_le
    · calc
        m-j = (1-t)*(a-j)+t*(b-j) := by rw [← time]; ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) nonneg)
          (mul_le_mul_of_nonneg_left (le_max_left ..) inside.le)
    · exact add_nonneg (mul_nonneg nonneg (le_max_right ..)) (mul_nonneg inside.le (le_max_right ..))
  have strict : max (m-m) 0 < (1-t)*max (a-m) 0 + t*max (b-m) 0 := by
    simpa [max_eq_right (sub_nonpos.mpr left.le), max_eq_left (sub_nonneg.mpr right.le)] using
      mul_pos inside (sub_pos.mpr right)
  have hsum := Finset.sum_lt_sum (s := marks) (fun j _ => each j) ⟨m, member, strict⟩
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  unfold floor
  linarith

/-- §2. At a qualifying point some coordinate must touch its floor. If all
floors were strict, the restricted kernel would contain every direction. -/
theorem exists_floor_contact {Γ : Type u} [Fintype Γ] {h : ℕ} [DecidableEq (Fin 3 × Word Γ h)]
    {marks : Finset ℝ} {p : Point (Fin 3 × Word Γ h)}
    (qual : Qualifies (roots Γ h) (row marks) p) :
    ∃ i, p.2 i = floor marks p.1 := by
  classical
  obtain ⟨U, finiteU, feasible, serves, dim⟩ := qual
  let _ := finiteU
  by_contra noContact
  have allStrict (i) : floor marks p.1 < p.2 i :=
    lt_of_le_of_ne ((feasible_iff _ _).mp feasible i) (fun he => noContact ⟨i,he.symm⟩)
  have empty : IsEmpty (tightSupported (row marks) U p) := ⟨by
    rintro ⟨r, _, eq⟩
    rw [row_slack, sub_eq_zero] at eq
    exact (allStrict r.1).not_ge (eq.trans_le (arm_le_floor (marksThrough_subset ..) _))⟩
  have allDirections : restrictedKernel (row marks) U p = ⊤ :=
    top_le_iff.mp (le_iInf fun r => (empty.false r).elim)
  rw [allDirections, finrank_top, Module.finrank_pi] at dim
  have many := three_retained serves
  omega

/-- §2, the initial system. No single qualifying affine piece crosses a marked
episode. At the interpolated parameter with time m a coordinate must touch
the floor, but endpoint feasibility places every coordinate strictly above it. -/
theorem no_qualifying_chord {Γ : Type u} [Fintype Γ] {h : ℕ} [DecidableEq (Fin 3 × Word Γ h)]
    {marks : Finset ℝ} {m : ℝ} (member : m ∈ marks) {p q : Point (Fin 3 × Word Γ h)}
    (left : p.1 < m) (right : m < q.1) :
    ¬ segment ℝ p q ⊆ {x | Qualifies (roots Γ h) (row marks) x} := by
  intro chord
  obtain ⟨_, _, hp, _, _⟩ := chord (left_mem_segment ℝ p q)
  obtain ⟨_, _, hq, _, _⟩ := chord (right_mem_segment ℝ p q)
  let t := (m-p.1)/(q.1-p.1)
  have den : 0 < q.1-p.1 := sub_pos.mpr (left.trans right)
  have ht : 0 < t := div_pos (sub_pos.mpr left) den
  have ht' : t < 1 := (div_lt_one den).mpr (by linarith)
  have teq : t*(q.1-p.1) = m-p.1 := div_mul_cancel₀ _ den.ne'
  have time : (1-t)*p.1 + t*q.1 = m := by linarith only [teq]
  have belongs : lineMap p q t ∈ segment ℝ p q :=
    lineMap_mem_segment ℝ p q ⟨ht.le, ht'.le⟩
  obtain ⟨i, contact⟩ := exists_floor_contact (chord belongs)
  have strict := strict_at_mark member left right ht ht' time
  rw [fst_lineMap, lineMap_apply_ring, time, snd_lineMap, lineMap_apply_module] at contact
  change (1-t)*p.2 i + t*q.2 i = _ at contact
  have endBound := add_le_add
    (mul_le_mul_of_nonneg_left ((feasible_iff _ _).mp hp i) (by linarith : 0 ≤ 1-t))
    (mul_le_mul_of_nonneg_left ((feasible_iff _ _).mp hq i) ht.le)
  linarith only [contact, endBound, strict]

end HirschJournal.InitialFloor
