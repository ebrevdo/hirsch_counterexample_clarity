import HirschJournal.AdvanceCoverage
import HirschJournal.GateNumbers

/-!
# Appendix A.1–A.4. Uniform coverage for every evaluated merger

The board uses the explicit finite rank table. The previous-round bound
is proved by induction for every start and every fixed-and-ignored site.
The cut choice can be instantiated by the slot-based selector without
changing the probability estimates.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2 HirschJournal.GateParameters

variable {V : Type} [Fintype V] {slots : ℕ} (G : Board V slots)
variable (C B : ℕ)

private theorem reciprocal_pos (large : 2 ≤ B) : 0 < (B : ℝ)⁻¹ :=
  inv_pos.mpr (by exact_mod_cast (Nat.zero_lt_two.trans_le large))

private theorem reciprocal_le_one (large : 2 ≤ B) : (B : ℝ)⁻¹ ≤ 1 :=
  (inv_le_one₀ (inv_pos.mp (reciprocal_pos B large))).mpr (by exact_mod_cast ((by norm_num : 1≤2).trans large))

private theorem permit_pos (large : 2 ≤ B) : 0 < target (C:=C) (B:ℝ)⁻¹ 0 := pow_pos (reciprocal_pos B large) _
private theorem permit_le (large : 2 ≤ B) : target (C:=C) (B:ℝ)⁻¹ 0 ≤ 1 :=
  pow_le_one₀ (reciprocal_pos B large).le (reciprocal_le_one B large)

/-- The common bin grid for all ranks at all stages of this scale. -/
def manuscriptGrid (large : 2 ≤ B) : RankGrid (rounds C) :=
  rankGrid C (B:ℝ)⁻¹ (reciprocal_pos B large).le (reciprocal_le_one B large)

theorem manuscriptGrid_pos (large : 2 ≤ B) (r : ℕ) (hr : r ≤ rounds C) : 0 < (manuscriptGrid C B large).below r :=
  cutoff_pos C (reciprocal_pos B large) hr

/-- The common rank/permission law, with the specific success cutoff of a
stage. The bin masses do not depend on this cutoff. -/
def manuscriptRankLaw (large : 2 ≤ B) (r : ℕ) (hr : r ≤ rounds C) : G.RankLaw (h:=rounds C) :=
  G.atCutoff (manuscriptGrid C B large) (permit_pos C B large) (permit_le C B large)
    (manuscriptGrid_pos C B large) r hr

/-- The state of the actual manuscript evaluator at a fixed structural
outcome. -/
def manuscriptFrame (large : 2 ≤ B) (bounded : ∀ g, G.layer g < 3*(width C B)^rounds C)
    (select : CutSelector V slots) (bits : Fin (rounds C) → Option V → Bool) (i : ℕ) (ok : i < rounds C) :
    GateFrame (h:=rounds C) G :=
  G.evaluate (manuscriptGrid C B large) (permit_pos C B large) (permit_le C B large) (manuscriptGrid_pos C B large) bounded
    (width C B) (cutSize C) (budget C) (alpha (C:=C) (B:ℝ)⁻¹) (target (C:=C) (B:ℝ)⁻¹) select bits i ok

private theorem single_block (a s : ℕ) : mergerArea a 0 s = {s} := by
  ext j
  simp only [mergerArea,pow_zero,Nat.div_one,Nat.mul_one,Set.mem_Ico,Set.mem_singleton_iff]
  omega

attribute [local instance 10000] Classical.propDecidable

/-- Appendix A.1–A.4. Every evaluated test has the stated coverage
probability, uniformly under arbitrary fixed draws at one ignored site. -/
theorem manuscript_coverage (large : 2 ≤ B) (Cpos : 0 < C)
    (scale : ∀ j < rounds C, (B:ℝ)⁻¹ * roundCoefficient C j ≤ 1/32)
    (bounded : ∀ g, G.layer g < 3*(width C B)^rounds C)
    (select : CutSelector V slots) (bits : Fin (rounds C) → Option V → Bool) (i : ℕ) (ok : i < rounds C) :
    let frame := G.manuscriptFrame C B large bounded select bits i ok
    let law := G.manuscriptRankLaw C B large (i+1) (Nat.succ_le_iff.mpr ok)
    ∀ except fixed u, (law.fixedLaw (G.ignoredPins except) fixed).prob (fun x =>
      G.directionCover (mergerArea (width C B) i (G.site u)) frame.live frame.direction (budget C i) u
        ((frame.opened x).filter (G.allowedKey except))) ≤ target (C:=C) (B:ℝ)⁻¹ i := by
  let z := (B:ℝ)⁻¹
  let a := width C B
  let K := cutSize C
  let H := rounds C
  let grid := manuscriptGrid C B large
  let permit := target (C:=C) z 0
  let pp : 0 < permit := permit_pos C B large
  let pl : permit ≤ 1 := permit_le C B large
  let cp := manuscriptGrid_pos C B large
  let α := alpha (C:=C) z
  let t := target (C:=C) z
  let β := budget C
  have ap : 0 < a := by unfold a width; exact pow_pos (Nat.zero_lt_two.trans_le large) _
  have zp := reciprocal_pos B large
  have zl := reciprocal_le_one B large
  induction i with
  | zero =>
    intro frame law except fixed u
    have h := one_site_base (u:=u) law G.interior (G.ignoredPins except) fixed (G.allowedKey except) (G.ignored_permission_outside except)
    have odds : law.odds (.inr (G.siteName u)) = permit := by
      change (∑ b : Bool, if b = true then (if b = true then permit else 1-permit) else 0) = permit
      simp [Fintype.univ_bool]
    rw [single_block]
    exact h.trans_eq odds
  | succ i ih =>
    let r := i+1
    let before : i < H := Nat.lt_of_succ_lt ok
    let next : r+1 ≤ H := Nat.succ_le_iff.mpr ok
    let old := G.manuscriptFrame C B large bounded select bits i before
    let early := G.manuscriptRankLaw C B large r ok.le
    let eps : ℝ := ((a:ℕ):ℝ)⁻¹^2
    let areaOf := fun u => mergerArea a r (G.site u)
    have hard := enough_for_merger (i:=r) Cpos large (Nat.succ_pos i) ok (scale r ok)
    have mergedEq : merged (C:=C) z r = (a:ℝ)*t i := by
      simpa only [r,Nat.add_sub_cancel] using merged_as_product Cpos large (i:=r) ok.le
    have rCut : grid.below r = current (C:=C) z r := cutoff_inside C (Nat.succ_pos i) ok.le
    have zCut : grid.below (r+1)/grid.below r = thinning (C:=C) z := cutoff_ratio C zp (Nat.succ_pos i) next
    have rowBudget : cutBudget (cutBudget (β i+3) (β i+3) K) (β i+3) K+13 ≤ β r := by
      have eq : cutBudget (cutBudget (β i+3) (β i+3) K) (β i+3) K+13 = β r := by
        simp only [β,K,r,budget,cutBudget]
        ring
      exact eq.le
    have posAlpha : ∀ j k, 0 < α j k := fun _ _ => pow_pos zp _
    have mono : ∀ j, Monotone (α j) := fun j => alpha_monotone C zp.le zl j
    have localKeys := G.evaluate_local bounded grid pp pl cp ap K β α mono t select bits i before
    have observed (x y : G.RankDraw H) (hc : G.rankObservation r x = G.rankObservation r y) : old.opened x = old.opened y :=
      G.evaluate_observation grid pp pl cp bounded a K β α t select bits i before hc
    have raw (x : G.RankDraw H) (g : V) (hg : g ∈ old.opened x) :
        early.succeeds (.inl g) (x (.inl g)) ∧ early.succeeds (.inr (G.siteName g)) (x (.inr (G.siteName g))) :=
      G.evaluate_raw grid pp pl cp bounded a K β α t select bits i before x g hg
    have joint (u : V) := fun S card possible =>
      G.actual_joint_passage grid pp pl cp bounded a K β α t select bits r (Nat.succ_pos i) ok (areaOf u)
        (fun j _ => mono j) (fun j _ => posAlpha j)
        (fun j _ k hk => (screening_cube C z hk).le) hard.jointThreshold S card (hard.jointTotal V S card) possible
    have coverage := G.advance_bound (r:=r) grid pp pl (next.trans (Nat.le_succ _)) (cp (r+1) next)
      bounded ap i (β i) K (β r) (pow_dvd_pow a before.le) (pow_dvd_pow a ok.le) rowBudget old (α r) (mono r)
      (posAlpha r _).le select (bits ⟨i,before⟩) localKeys observed (tOld:=t i) (tNext:=t r) (ε:=eps)
      (pow_nonneg zp.le _) (by simpa only [r,Nat.add_sub_cancel] using hard.prevSmall)
      (mergedEq ▸ hard.mergedSmall) (sq_nonneg _)
    refine coverage raw joint (ih before) ?_ ?_ ?_ ?_ ?_
    · rw [rCut]
      have h := hard.extShort
      change extensionCap (β (r-1)+3) (β (r-1)+3) K (current (C:=C) z r) permit (α r (2*K)) ≤ eps at h
      simpa only [r,Nat.add_sub_cancel] using h
    · rw [rCut]
      have h := hard.extLong
      change extensionCap (cutBudget (β (r-1)+3) (β (r-1)+3) K) (β (r-1)+3) K
        (current (C:=C) z r) permit (α r (2*K)) ≤ eps at h
      simpa only [r,Nat.add_sub_cancel] using h
    · have term : 0 ≤ t r := pow_nonneg zp.le _
      have zrate : 0 ≤ grid.below (r+1)/grid.below r := div_nonneg (cp _ next).le (cp _ ok.le).le
      exact add_nonneg (div_nonneg term (by norm_num))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg zrate _)) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg zp.le _)))
    · rw [rCut,← mergedEq]
      simpa only [r,Nat.add_sub_cancel,cutWeightConstant,a,K,eps,z,t] using hard.discard
    · rw [zCut,rCut,← mergedEq]
      simpa only [r,Nat.add_sub_cancel,roundSearchCount,roundLonger,roundBase,β,a,K,eps,z,t] using hard.coverage

end HirschJournal.Marking.Board
