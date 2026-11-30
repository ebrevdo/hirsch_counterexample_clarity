import HirschJournal.GateLocality
import HirschJournal.FreshChildren

/-!
# Appendix A.1. The actual old open sets in a merger

The finite recursive evaluator supplies the dependence on each child's
own draws. Child bounds can therefore be passed to the uniform merged
old-coverage bound, including in a fixed-values probability law.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} [Fintype V] {slots h : ℕ} (G : Board V slots)

theorem numbered_child_area {a : ℕ} (positive : 0 < a) {stage group s j : ℕ}
    (inside : s ∈ childArea (group*a*a^stage) (a^stage) j) :
    mergerArea a stage s = childArea (group*a*a^stage) (a^stage) j := by
  let w := a^stage
  let k := group*a
  have wp : 0 < w := pow_pos positive _
  have low : (k+j)*w ≤ s := by
    rw [Nat.add_mul]
    exact inside.1
  have high : s < (k+j+1)*w := by
    rw [Nat.add_assoc,Nat.add_mul]
    exact inside.2
  have lb := (Nat.le_div_iff_mul_le wp).mpr low
  have ub := (Nat.div_lt_iff_lt_mul wp).mpr high
  have eq : s/w = k+j := by omega
  change Set.Ico ((s/w)*w) ((s/w+1)*w) = Set.Ico (k*w+j*w) (k*w+(j+1)*w)
  rw [eq,Nat.add_assoc,Nat.add_mul,Nat.add_mul]

theorem child_location {w n left s : ℕ} (wp : 0 < w) (inside : s ∈ Set.Ico left (left+n*w)) :
    ∃ j < n, s ∈ childArea left w j := by
  let u := s-left
  have h₀ : left ≤ s := inside.1
  have h₁ : s < left+n*w := inside.2
  have bound : u < n*w := by dsimp [u]; omega
  let j := u/w
  refine ⟨j,(Nat.div_lt_iff_lt_mul wp).mpr bound,?_⟩
  have lo := Nat.div_mul_le_self u w
  have hi := (Nat.div_lt_iff_lt_mul wp).mp (Nat.lt_succ_self j)
  have eq : left+u = s := Nat.add_sub_of_le h₀
  exact ⟨(Nat.add_le_add_left lo left).trans_eq eq,
    eq ▸ Nat.add_lt_add_left hi left⟩

/-- The west merger bound for the evaluator's actual open set. This works
unchanged in a product with any chosen coordinates replaced by fixed draws. -/
theorem actual_merged_coverage (law : G.RankLaw (h:=h)) (coords : Finset G.Pin)
    (fixed : G.RankDraw h) {a : ℕ} (positive : 0 < a) (stage group β : ℕ)
    (old : GateFrame (h:=h) G) (reads : G.KeyLocal (fun g => mergerArea a stage (G.site g)) old.opened)
    (keep : V → Prop) {t : ℝ} (nonnegative : 0 ≤ t)
    (childBound : ∀ u, G.site u ∈ Set.Ico (group*a*a^stage) (group*a*a^stage + a*a^stage) →
      (law.fixedLaw coords fixed).prob (fun x => G.covers (mergerArea a stage (G.site u)) old.live β u
        ((old.opened x).filter keep)) ≤ t)
    (u : V) (inside : G.site u ∈ Set.Ico (group*a*a^stage) (group*a*a^stage + a*a^stage)) :
    (law.fixedLaw coords fixed).prob (fun x => G.covers (Set.Ico (group*a*a^stage) (group*a*a^stage+a*a^stage))
      old.live (β+3) u ((old.opened x).filter keep)) ≤ (a : ℝ)*t := by
  let left := group*a*a^stage
  let width := a^stage
  let q := law.fixedLaw coords fixed
  let opened := fun j x => (old.opened x).filter (fun g => keep g ∧ G.site g ∈ childArea left width j)
  let draws := fun j => G.pinsIn (childArea left width j)
  have wp : 0 < width := pow_pos positive _
  have separated (i j : ℕ) (lt : i < j) (_ : j < a) : Disjoint (draws i) (draws j) := by
    apply Finset.disjoint_left.mpr
    intro pin hi hj
    have h₀ : G.pinSite pin ∈ childArea left width i := G.mem_pinsIn.mp hi
    have h₁ : G.pinSite pin ∈ childArea left width j := G.mem_pinsIn.mp hj
    have high := h₀.2
    have low := h₁.1
    have order := Nat.add_le_add_left (Nat.mul_le_mul_right width (Nat.succ_le_iff.mpr lt)) left
    exact high.not_ge (order.trans low)
  have localOpen (j : ℕ) (_ : j < a) (x y : G.RankDraw h) (same : ∀ i ∈ draws j, x i = y i) : opened j x = opened j y := by
    ext g
    by_cases home : G.site g ∈ childArea left width j
    · have eq := numbered_child_area positive home
      have rr : g ∈ old.opened x ↔ g ∈ old.opened y :=
        reads g x y (fun i hi => same i (by
          change i ∈ G.pinsIn (childArea (group*a*a^stage) (a^stage) j)
          rw [← eq]
          exact hi))
      simp only [opened,Finset.mem_filter,rr]
    · simp [opened,home]
  have localKeys (j : ℕ) (_ : j < a) (x : G.RankDraw h) (g : V) (hg : g ∈ opened j x) :
      G.site g ∈ childArea left width j := (Finset.mem_filter.mp hg).2.2
  have child (j : ℕ) (jlt : j < a) (g : V) (hIn : G.site g ∈ childArea left width j) :
      q.prob (fun x => G.covers (childArea left width j) old.live β g (opened j x)) ≤ t := by
    have parent : G.site g ∈ Set.Ico left (left+a*width) := by
      exact ⟨(Nat.le_add_right ..).trans hIn.1,hIn.2.trans_le (Nat.add_le_add_left
        (Nat.mul_le_mul_right width (Nat.succ_le_iff.mpr jlt)) left)⟩
    have eq := numbered_child_area positive hIn
    have cc := childBound g parent
    rw [eq] at cc
    apply (q.prob_mono ?_).trans cc
    intro x hx
    apply (G.cover_same (S:=opened j x) (T:=(old.opened x).filter keep) ?_).mp hx
    intro v home
    simp [opened,home]
  have bound := G.merged_coverage q old.live left width a β wp draws opened separated localOpen localKeys
    nonnegative child u inside
  apply (q.prob_mono ?_).trans bound
  intro x cover
  apply (G.cover_same (S:=(old.opened x).filter keep) (T:=(Finset.range a).biUnion (fun j => opened j x)) ?_).mp cover
  intro g hParent
  constructor
  · intro hg
    obtain ⟨j,hj,hchild⟩ := child_location wp hParent
    have ⟨hopen,kept⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,Finset.mem_filter.mpr ⟨hopen,kept,hchild⟩⟩
  · rintro h
    obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp h
    have ⟨hopen,kept,_⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hopen,kept⟩

/-- The actual merged block can be addressed directly by the start's site. -/
theorem actual_merged_block (law : G.RankLaw (h:=h)) (coords : Finset G.Pin) (fixed : G.RankDraw h)
    {a : ℕ} (positive : 0 < a) (stage β : ℕ)
    (old : GateFrame (h:=h) G) (reads : G.KeyLocal (fun g => mergerArea a stage (G.site g)) old.opened)
    (keep : V → Prop) {t : ℝ} (nonnegative : 0 ≤ t)
    (childBound : ∀ u, (law.fixedLaw coords fixed).prob (fun x =>
      G.covers (mergerArea a stage (G.site u)) old.live β u ((old.opened x).filter keep)) ≤ t)
    (u : V) : (law.fixedLaw coords fixed).prob (fun x =>
      G.covers (mergerArea a (stage+1) (G.site u)) old.live (β+3) u ((old.opened x).filter keep)) ≤ (a:ℝ)*t := by
  let j := G.site u / a^(stage+1)
  have eq : mergerArea a (stage+1) (G.site u) = Set.Ico (j*a*a^stage) (j*a*a^stage+a*a^stage) := by
    change Set.Ico (j*a^(stage+1)) ((j+1)*a^(stage+1)) = _
    rw [pow_succ]
    congr 1 <;> ring
  have inside : G.site u ∈ mergerArea a (stage+1) (G.site u) := mergerArea_self positive _ _
  rw [eq] at inside ⊢
  exact G.actual_merged_coverage law coords fixed positive stage j β old reads keep nonnegative (fun k _ => childBound k) u inside

end HirschJournal.Marking.Board
