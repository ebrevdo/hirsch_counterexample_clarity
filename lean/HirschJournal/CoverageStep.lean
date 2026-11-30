import HirschJournal.WestRound
import HirschJournal.BlockCoverage
import HirschJournal.IgnoredSite

/-!
# Appendix A.1–A.4. Coverage induction for a west-oriented update

This is the coverage induction at a general round with its deterministic
plan, all fixed-site experiments, and exact child and parent intervals.
The earlier screens are supplied by the evaluated history.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} [Fintype V] {slots h : ℕ} (G : Board V slots)
  (grid : RankGrid h) {permit : ℝ} (permitPos : 0 < permit) (permitLe : permit ≤ 1)
  {r : ℕ} (later : r+1 ≤ h+1) (positive : 0 < grid.below (r+1))

/-- Child coverage implies coverage of the actual west-oriented update at
the stated numerical target. The result is uniform in the ignored site. -/
theorem west_update_bound {a : ℕ} (aPos : 0 < a) (i β K R : ℕ) (budget : cutBudget (cutBudget (β+3) (β+3) K) (β+3) K+13 ≤ R)
    (old : GateFrame (h:=h) G) (α : ℕ → ℝ) (mono : Monotone α) (non : 0 ≤ α (2*K))
    (select : CutSelector V slots) (bits : Option V → Bool)
    (localKeys : G.KeyLocal (fun g => mergerArea a i (G.site g)) old.opened)
    (observed : ∀ x y, G.rankObservation r x = G.rankObservation r y → old.opened x = old.opened y)
    {tOld tNext ε : ℝ} (tNon : 0 ≤ tOld) (tSmall : tOld ≤ 1/4) (UNon : (a:ℝ)*tOld ≤ 1/4)
    (epsNon : 0 ≤ ε) :
    let early := grid.law (fun _ : G.Site => permit) (fun _ => permitPos) (fun _ => permitLe)
      r ((Nat.le_succ _).trans later) (positive.trans_le (grid.decreasing (Nat.le_succ _)))
    let late := grid.law (fun _ : G.Site => permit) (fun _ => permitPos) (fun _ => permitLe) (r+1) later positive
    let b := β+3
    let longer := cutBudget b b K
    let p := grid.below r
    let ζ := grid.below (r+1)/p
    let U := (a:ℝ)*tOld
    let rare := rarityCap a K ε p tOld U
    let M := 2*(searchCount b b K)*U
    let shortErr := (searchCount b b K)*ζ^K*U
    let longErr := (searchCount longer b K)*ζ^K*U
    let threshold := tNext/4
    let areaOf := fun g => mergerArea a (i+1) (G.site g)
    (∀ x g, g ∈ old.opened x → early.succeeds (.inl g) (x (.inl g)) ∧ early.succeeds (.inr (G.siteName g)) (x (.inr (G.siteName g)))) →
    (∀ u, let pass := screened early (areaOf u) old.live old.opened b (2*K) α
      ∀ B, B.card ≤ K → (∃ x, passes pass B x) → early.weight (cutPins G.siteName B)/2 ≤ early.prob (passes pass B)) →
    (∀ except fixed u, (early.fixedLaw (G.ignoredPins except) fixed).prob (fun x =>
      G.covers (mergerArea a i (G.site u)) old.live β u ((old.opened x).filter (G.allowedKey except))) ≤ tOld) →
    extensionCap b b K p permit (α (2*K)) ≤ ε → extensionCap longer b K p permit (α (2*K)) ≤ ε →
    0 ≤ threshold + longErr → rare+16*((2:ℝ)^(2*K)-1)*ε*U < threshold →
    2*p + max (threshold+longErr) (shortErr+rare+K*p*M) ≤ tNext →
    let next := G.westAdvance early late old.live old.opened areaOf b K α threshold bits select
    ∀ except fixed u, (early.fixedLaw (G.ignoredPins except) fixed).prob (fun x =>
      G.directionCover (areaOf u) next.live next.direction R u ((next.opened x).filter (G.allowedKey except))) ≤ tNext := by
  intro early late b longer p ζ U rare M shortErr longErr threshold areaOf raw joint child extShort extLong positivity discard numeric next
    except fixed u
  let area := areaOf u
  let w := a^i
  let group := G.site u / (a^(i+1))
  let left := group*a*w
  let lo (j : Fin a) := left+j.val*w
  let hi (j : Fin a) := left+(j.val+1)*w
  let coords := G.ignoredPins except
  let keep := G.allowedKey except
  have inside : G.site u ∈ area := mergerArea_self aPos (i+1) (G.site u)
  have wp : 0 < w := pow_pos aPos _
  have interval : area = Set.Ico left (left+a*w) := by
    change Set.Ico (group*a^(i+1)) ((group+1)*a^(i+1)) = _
    rw [pow_succ]
    unfold left
    congr 1 <;> ring
  have located (g : V) (inside : G.site g ∈ area) : ∃ j : Fin a, G.site g ∈ Set.Ico (lo j) (hi j) := by
    rw [interval] at inside
    obtain ⟨j,hj,hs⟩ := child_location wp inside
    exact ⟨⟨j,hj⟩,hs⟩
  let idx (g : V) : Fin a := if hs : G.site g ∈ area then (located g hs).choose else ⟨0,aPos⟩
  have siteIdx (g : V) (hs : G.site g ∈ area) : G.site g ∈ Set.Ico (lo (idx g)) (hi (idx g)) := by
    rw [show idx g = (located g hs).choose from dite_eq_left hs]
    exact (located g hs).choose_spec
  have childrenInside (j : Fin a) : Set.Ico (lo j) (hi j) ⊆ area := by
    rw [interval]
    intro k hk
    exact ⟨(Nat.le_add_right ..).trans hk.1,
      hk.2.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right w (Nat.succ_le_iff.mpr j.isLt)) left)⟩
  have childrenOrder (j k : Fin a) (less : j < k) : hi j ≤ lo k :=
    Nat.add_le_add_left (Nat.mul_le_mul_right w (Nat.succ_le_iff.mpr less)) left
  have oldCover (except : Option G.Site) (fixed : G.RankDraw h) (g : V) (inArea : G.site g ∈ area) :
      (early.fixedLaw (G.ignoredPins except) fixed).prob (fun x => G.covers area old.live b g
        ((old.opened x).filter (G.allowedKey except))) ≤ U := by
    rw [interval] at inArea ⊢
    exact G.actual_merged_coverage early (G.ignoredPins except) fixed aPos i group β old localKeys
      (G.allowedKey except) tNon (fun k _ => child except fixed k) g inArea
  have full (S : Finset V) : S.filter (G.allowedKey none) = S := Finset.filter_eq_self.mpr (fun g _ => by
    intro equality
    cases equality)
  have childOld (k : V) : early.prob (fun x => G.covers (mergerArea a i (G.site k)) old.live β k (old.opened x)) ≤ tOld := by
    have e := child none fixed k
    simpa only [ignoredPins,early.fixedLaw_empty_prob,full] using e
  have priorMerge (g : V) (inArea : G.site g ∈ area) : early.prob (fun x => G.covers area old.live b g (old.opened x)) ≤ U := by
    have e := oldCover none fixed g inArea
    simpa only [ignoredPins,early.fixedLaw_empty_prob,full] using e
  have childCover (j : Fin a) (g : V) (mem : G.site g ∈ Set.Ico (lo j) (hi j)) :
      early.prob (fun x => G.covers (Set.Ico (lo j) (hi j)) old.live β g (old.opened x)) ≤ tOld := by
    have eq : mergerArea a i (G.site g) = Set.Ico (lo j) (hi j) := numbered_child_area aPos mem
    simpa only [eq] using childOld g
  have pPos : 0 < p := positive.trans_le (grid.decreasing (Nat.le_succ _))
  have rate (g : V) : early.odds (.inl g) ≤ p := (grid.rank_cdf r ((Nat.le_succ _).trans later)).le
  have siteRate (j : G.Site) : early.odds (.inr j) ≤ permit := by
    change (∑ bit : Bool, if bit = true then (if bit = true then permit else 1-permit) else 0) ≤ permit
    simp [Fintype.univ_bool]
  have shortWeights := west_cut_estimates (G:=G) (area:=area) (live:=old.live)
    early old.opened (K:=K) le_rfl lo hi idx siteIdx childrenInside childrenOrder α mono non extShort
    epsNon pPos.le permitPos.le tNon (mul_nonneg (by positivity) tNon) tSmall UNon rate siteRate raw childCover priorMerge (joint u)
  have longWeights := west_cut_estimates (G:=G) (area:=area) (live:=old.live)
    early old.opened (K:=K) (show b ≤ longer from Nat.le_add_right ..) lo hi idx siteIdx childrenInside childrenOrder α mono non extLong
    epsNon pPos.le permitPos.le tNon (mul_nonneg (by positivity) tNon) tSmall UNon rate siteRate raw childCover priorMerge (joint u)
  let obs := fun o => if ex : ∃ x, G.rankObservation r x = o then old.opened ex.choose else ∅
  have obsEq : obs ∘ G.rankObservation r = old.opened := by
    funext x
    have ex : ∃ y, G.rankObservation r y = G.rankObservation r x := ⟨x,rfl⟩
    rw [show (obs ∘ G.rankObservation r) x = old.opened ex.choose from dite_eq_left ex]
    exact observed _ _ ex.choose_spec
  have estimate := west_coverage_actual (G:=G) (area:=area) (live:=old.live) grid permitPos permitLe later positive
    (b:=b) (K:=K) (R:=R) budget α obs coords fixed keep (G.ignored_rank_outside except)
    (G.ignored_cut_outside except) (M:=M) (rare:=rare) (errorShort:=shortErr) (target:=tNext)
    UNon epsNon positivity select
  simp only [obsEq] at estimate
  have final := estimate raw (joint u) priorMerge (oldCover except fixed)
    (fun g h => (shortWeights g h).1) (fun g h T _ => (longWeights g h).2.1 T)
    (fun g h => (shortWeights g h).2.2) (fun g h => (longWeights g h).2.2)
    le_rfl le_rfl discard numeric bits u inside
  apply le_trans _ final
  apply (early.fixedLaw coords fixed).prob_mono
  intro x h
  exact (G.west_block_coverage aPos (i+1) b K R early late old α threshold bits select keep u x).mp h

end HirschJournal.Marking.Board
