import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The ordered-pair bound in Appendix A.3

Orient a disjoint pair by the earliest key in a topological order. The witness
prefix of that cut either misses the other cut or transfers coverage to a key
from which the earliest key cannot be charged. The fixed-key mass bounds then
control the weighted sum over ordered pairs.
-/

open scoped BigOperators
open Classical

noncomputable section

attribute [local instance 10000] Classical.propDecidable

namespace JournalAppendix

/-- A finite weighted union bound. -/
private theorem weighted_union {α β : Type} (s : Finset α) (t : Finset β)
    (weight : α → ℝ) (nonnegative : ∀ a ∈ s, 0 ≤ weight a) (P : β → α → Prop) :
    ∑ a ∈ s.filter (fun a => ∃ b ∈ t, P b a), weight a ≤
      ∑ b ∈ t, ∑ a ∈ s.filter (P b), weight a := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a ha
  by_cases hx : ∃ b ∈ t, P b a
  · obtain ⟨b, hb, hP⟩ := hx
    rw [ite_eq_left ⟨b, hb, hP⟩]
    simpa [hP] using (Finset.single_le_sum
      (s := t) (f := fun b => if P b a then weight a else 0)
      (fun i _ => by split <;> simp [nonnegative a ha]) hb)
  · rw [ite_eq_right hx]
    exact Finset.sum_nonneg fun i _ => by split <;> simp [nonnegative a ha]

/-- For disjoint cuts `B` and `D`, suppose `z ∈ B` lies no later than any key
of `D` in the topological order. The witness prefix of `B` either misses `D`,
giving child coverage, or charges a key `y ∈ D` from which `B.erase z` covers. -/
private theorem coverageFromEarlierCut {V : Type} (rank : V → ℕ) (test : V → Set (List V))
    (later : ∀ start path, path ∈ test start → ∀ key ∈ path, rank start < rank key)
    {B D : Finset V} {z : V} (hz : z ∈ B) (earlier : ∀ y ∈ D, rank z ≤ rank y)
    (prefixCharges : List V) {childCover : Prop}
    (missTransfer : (∀ y ∈ prefixCharges, y ∉ D) → childCover)
    (hitTransfer : ∀ y ∈ prefixCharges, y ∈ D → ∀ path ∈ test y, ∃ g ∈ path, g ∈ B) :
    childCover ∨ ∃ y ∈ D, ∃ z ∈ B, ∀ path ∈ test y, ∃ g ∈ path, g ∈ B.erase z := by
  by_cases hits : ∃ y ∈ prefixCharges, y ∈ D
  · obtain ⟨y, hy, hyD⟩ := hits
    refine Or.inr ⟨y, hyD, z, hz, ?_⟩
    intro path hp
    obtain ⟨g, hg, hgB⟩ := hitTransfer y hy hyD path hp
    refine ⟨g, hg, Finset.mem_erase.mpr ⟨?_, hgB⟩⟩
    intro same
    subst g
    exact (earlier y hyD).not_gt (later y path hp z hg)
  · exact Or.inl (missTransfer fun y hy hyD => hits ⟨y, hy, hyD⟩)

/-- Appendix A.3. In a single western child and size class, bound the mass
using the shared-key estimate and both orientations of the disjoint-pair
estimates. The parameter `rank` is the topological rank of a key. -/
theorem westernGroupWeight {V : Type} (cuts : Finset (Finset V)) (weight : Finset V → ℝ)
    (rank : V → ℕ) (test : V → Set (List V)) (witness : Finset V → List V)
    (westKey : Finset V → V) (area child : Set V) (childTest : V → Set (List V))
    (K : ℕ) (perKey childBound properBound : ℝ)
    (nonnegative : ∀ B ∈ cuts, 0 ≤ weight B)
    (size : ∀ B ∈ cuts, B.card ≤ K)
    (key_nonnegative : 0 ≤ perKey) (child_nonnegative : 0 ≤ childBound)
    (proper_nonnegative : 0 ≤ properBound)
    (westKey_mem : ∀ B ∈ cuts, westKey B ∈ B ∧ westKey B ∈ child)
    (contained : ∀ B ∈ cuts, ∀ y ∈ B, y ∈ area)
    (rank_charge : ∀ start path, path ∈ test start → ∀ key ∈ path, rank start < rank key)
    (miss_transfer : ∀ B ∈ cuts, ∀ D ∈ cuts,
      (∀ y ∈ witness B, y ∉ D) →
      (∀ path ∈ childTest (westKey B), ∃ g ∈ path, g ∈ D.filter (· ∈ child)))
    (hit_transfer : ∀ B ∈ cuts, ∀ D ∈ cuts, Disjoint B D → ∀ y ∈ witness B, y ∈ D →
      ∀ path ∈ test y, ∃ g ∈ path, g ∈ B)
    (key_mass : ∀ key, ∑ B ∈ cuts.filter (key ∈ ·), weight B ≤ perKey)
    (child_mass : ∀ u ∈ child, ∑ D ∈ cuts.filter (fun D =>
      ∀ path ∈ childTest u, ∃ g ∈ path, g ∈ D.filter (· ∈ child)), weight D ≤ childBound)
    (proper_mass : ∀ y ∈ area, ∑ B ∈ cuts.filter (fun B => ∃ z ∈ B,
      ∀ path ∈ test y, ∃ g ∈ path, g ∈ B.erase z), weight B ≤ properBound) :
    ∑ B ∈ cuts, weight B ≤ (K : ℝ) * perKey + 2 * childBound + 2 * K * properBound := by
  let m := ∑ B ∈ cuts, weight B
  let meet := fun B D : Finset V => ∃ y ∈ B, y ∈ D
  let miss := fun B D : Finset V =>
    ∀ path ∈ childTest (westKey B), ∃ g ∈ path, g ∈ D.filter (· ∈ child)
  let proper := fun B D : Finset V => ∃ y ∈ D, ∃ z ∈ B,
    ∀ path ∈ test y, ∃ g ∈ path, g ∈ B.erase z
  have pairCases (B : Finset V) (hB : B ∈ cuts) (D : Finset V) (hD : D ∈ cuts) :
      meet B D ∨ (miss B D ∨ proper B D) ∨ (miss D B ∨ proper D B) := by
    by_cases shared : meet B D
    · exact Or.inl shared
    have disjoint : Disjoint B D := Finset.disjoint_left.mpr fun y hy hyD => shared ⟨y, hy, hyD⟩
    have nonempty : (B ∪ D).Nonempty :=
      ⟨westKey B, Finset.mem_union_left D (westKey_mem B hB).1⟩
    obtain ⟨z, hz, earliest⟩ := (B ∪ D).exists_min_image rank nonempty
    rcases Finset.mem_union.mp hz with hzB | hzD
    · exact Or.inr (Or.inl (coverageFromEarlierCut rank test rank_charge hzB
        (fun y hy => earliest y (Finset.mem_union_right B hy)) (witness B)
        (miss_transfer B hB D hD) (hit_transfer B hB D hD disjoint)))
    · exact Or.inr (Or.inr (coverageFromEarlierCut rank test rank_charge hzD
        (fun y hy => earliest y (Finset.mem_union_left D hy)) (witness D)
        (miss_transfer D hD B hB) (hit_transfer D hD B hB disjoint.symm)))
  let pairMass := fun (P : Finset V → Finset V → Prop) =>
    ∑ B ∈ cuts, ∑ D ∈ cuts, if P B D then weight B * weight D else 0
  have pairSymm (P : Finset V → Finset V → Prop) : pairMass (fun B D => P D B) = pairMass P := by
    unfold pairMass
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have rows (P : Finset V → Finset V → Prop) {b : ℝ}
      (row : ∀ B ∈ cuts, ∑ D ∈ cuts.filter (P B), weight D ≤ b) : pairMass P ≤ m * b := by
    unfold pairMass m
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro B hB
    calc
      _ = weight B * ∑ D ∈ cuts.filter (P B), weight D := by
        rw [Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro D _
        split <;> simp_all
      _ ≤ _ := mul_le_mul_of_nonneg_left (row B hB) (nonnegative B hB)
  have meetRows : pairMass meet ≤ m * (K * perKey) := by
    apply rows
    intro B hB
    calc
      _ ≤ ∑ y ∈ B, ∑ D ∈ cuts.filter (y ∈ ·), weight D :=
        weighted_union cuts B weight nonnegative (fun y D => y ∈ D)
      _ ≤ (K : ℝ) * perKey := by
        refine (Finset.sum_le_sum fun y _ => key_mass y).trans ?_
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size B hB)) key_nonnegative
  have missRows : pairMass miss ≤ m * childBound :=
    rows miss (fun B hB => child_mass (westKey B) (westKey_mem B hB).2)
  -- In the proper-subset case, fix the cut containing the hit key `y`.
  have properRows : pairMass proper ≤ m * (K * properBound) := by
    rw [← pairSymm proper]
    apply rows
    intro D hD
    calc
      _ ≤ ∑ y ∈ D, ∑ B ∈ cuts.filter (fun B => ∃ z ∈ B,
          ∀ path ∈ test y, ∃ g ∈ path, g ∈ B.erase z), weight B :=
        weighted_union cuts D weight nonnegative (fun y B => ∃ z ∈ B,
          ∀ path ∈ test y, ∃ g ∈ path, g ∈ B.erase z)
      _ ≤ (K : ℝ) * properBound := by
        refine (Finset.sum_le_sum fun y hy => proper_mass y (contained D hD y hy)).trans ?_
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size D hD)) proper_nonnegative
  have total : m * m ≤ pairMass meet + 2 * pairMass miss + 2 * pairMass proper := by
    calc
      _ = ∑ B ∈ cuts, ∑ D ∈ cuts, weight B * weight D := by
        simp only [m, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun D _ => mul_comm _ _
      _ ≤ ∑ B ∈ cuts, ∑ D ∈ cuts,
          ((if meet B D then weight B * weight D else 0) +
          (if miss B D then weight B * weight D else 0) +
          (if miss D B then weight B * weight D else 0) +
          (if proper B D then weight B * weight D else 0) +
          (if proper D B then weight B * weight D else 0)) := by
        apply Finset.sum_le_sum
        intro B hB
        apply Finset.sum_le_sum
        intro D hD
        have hp := mul_nonneg (nonnegative B hB) (nonnegative D hD)
        have hi (P : Prop) : 0 ≤ if P then weight B * weight D else 0 := by
          split
          · exact hp
          · exact le_rfl
        rcases pairCases B hB D hD with h | (h | h) | (h | h) <;>
          rw [ite_eq_left h] <;>
          linarith only [hi (meet B D), hi (miss B D), hi (miss D B),
            hi (proper B D), hi (proper D B)]
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        change pairMass meet + pairMass miss + pairMass (fun B D => miss D B) +
          pairMass proper + pairMass (fun B D => proper D B) = _
        rw [pairSymm miss, pairSymm proper]
        ring
  have nonneg : 0 ≤ m := Finset.sum_nonneg nonnegative
  change m ≤ _
  rcases nonneg.eq_or_lt with zero | pos
  · rw [← zero]
    positivity
  · apply le_of_mul_le_mul_left _ pos
    calc
      m * m ≤ pairMass meet + 2 * pairMass miss + 2 * pairMass proper := total
      _ ≤ m * (K * perKey) + 2 * (m * childBound) + 2 * (m * (K * properBound)) := by gcongr
      _ = _ := by ring

end JournalAppendix
