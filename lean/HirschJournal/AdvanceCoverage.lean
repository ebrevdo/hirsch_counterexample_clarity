import HirschJournal.CoverageStep
import HirschJournal.GateMirror

/-!
# Appendix A.1–A.4. A coverage step in either geographical direction

All preceding-round probabilities are stated for the actual geographic
tests and their fixed-site experiments. Reflection reduces the preceding
east branch to the proved west update, without changing the cut or site
law on which its estimates depend.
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

/-- The old test direction is part of the previous evaluated frame. Both
branches use the one selected plan and the next fair directional coin. -/
theorem advance_bound {count a : ℕ} (bound : ∀ g, G.layer g < 3*count) (aPos : 0 < a) (i β K R : ℕ)
    (olderFits : a^i ∣ count) (newerFits : a^(i+1) ∣ count)
    (budget : cutBudget (cutBudget (β+3) (β+3) K) (β+3) K+13 ≤ R)
    (old : GateFrame (h:=h) G) (α : ℕ → ℝ) (mono : Monotone α) (non : 0 ≤ α (2*K))
    (select : CutSelector V slots) (bits : Option V → Bool)
    (localKeys : G.KeyLocal (fun g => mergerArea a i (G.site g)) old.opened)
    (observed : ∀ x y, G.rankObservation r x = G.rankObservation r y → old.opened x = old.opened y)
    {tOld tNext ε : ℝ} (tNon : 0 ≤ tOld) (tSmall : tOld ≤ 1/4) (Usmall : (a:ℝ)*tOld ≤ 1/4)
    (epsNon : 0 ≤ ε) :
    let rle := (Nat.le_succ r).trans later
    let rPos := positive.trans_le (grid.decreasing (Nat.le_succ r))
    let early := G.rateLaw grid permitPos permitLe rle rPos
    let late := G.rateLaw grid permitPos permitLe later positive
    let early' := (G.reflect bound).rateLaw grid permitPos permitLe rle rPos
    let late' := (G.reflect bound).rateLaw grid permitPos permitLe later positive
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
    (∀ u,
      let pass := fun x => (old.opened x).filter fun g => early.screen (G.orientedBad bound old (areaOf u) b g) (2*K) α x
      ∀ B, B.card ≤ K → (∃ x, passes pass B x) → early.weight (cutPins G.siteName B)/2 ≤ early.prob (passes pass B)) →
    (∀ except fixed u, (early.fixedLaw (G.ignoredPins except) fixed).prob (fun x =>
      G.directionCover (mergerArea a i (G.site u)) old.live old.direction β u
        ((old.opened x).filter (G.allowedKey except))) ≤ tOld) →
    extensionCap b b K p permit (α (2*K)) ≤ ε → extensionCap longer b K p permit (α (2*K)) ≤ ε →
    0 ≤ threshold + longErr → rare+16*((2:ℝ)^(2*K)-1)*ε*U < threshold →
    2*p + max (threshold+longErr) (shortErr+rare+K*p*M) ≤ tNext →
    let next := G.advance bound early late early' late' old areaOf b K α threshold bits select
    ∀ except fixed u, (late.fixedLaw (G.ignoredPins except) fixed).prob (fun x =>
      G.directionCover (areaOf u) next.live next.direction R u ((next.opened x).filter (G.allowedKey except))) ≤ tNext := by
  intro rle rPos early late early' late' b longer p ζ U rare M shortErr longErr threshold areaOf raw joint child extShort extLong
    errorPos discard numeric next except fixed u
  let origLaw (E : G.RankDraw h → Prop) := (early.fixedLaw (G.ignoredPins except) fixed).prob E
  have sameMass (E : G.RankDraw h → Prop) : (late.fixedLaw (G.ignoredPins except) fixed).prob E = origLaw E := rfl
  rw [sameMass]
  by_cases dir : old.direction = false
  · have normalized (u : V) : (fun x => (old.opened x).filter fun g => early.screen
        (G.orientedBad bound old (areaOf u) b g) (2*K) α x) = screened early (areaOf u) old.live old.opened b (2*K) α := by
      funext x
      ext g
      have eq : G.orientedBad bound old (areaOf u) b g = blocked (areaOf u) old.live old.opened b g := by
        funext y
        exact ite_eq_left dir
      simp only [Finset.mem_filter,screened,eq]
    have jointWest (u : V) := joint u
    simp only [normalized] at jointWest
    have oldBound := child
    rw [dir] at oldBound
    have h := G.west_update_bound grid permitPos permitLe later positive aPos i β K R budget old α mono non select bits
      localKeys observed tNon tSmall Usmall epsNon raw jointWest oldBound extShort extLong errorPos discard numeric except fixed u
    have eq : next = G.westAdvance early late old.live old.opened areaOf b K α threshold bits select := ite_eq_left dir
    rw [eq]
    exact h
  · let B := G.reflect bound
    let em := G.mirrorDraw (h:=h) bound
    let old' : GateFrame (h:=h) B := ⟨false,old.live,old.opened ∘ em.symm⟩
    let areaOf' := fun g => mergerArea a (i+1) (B.site g)
    let except' := except.map (G.mirrorSites bound)
    let next' := B.westAdvance early' late' old'.live old'.opened areaOf' b K α threshold (reflectCoin bits) select
    have dirTrue : old.direction = true := Bool.eq_true_of_not_eq_false dir
    have local' : B.KeyLocal (fun g => mergerArea a i (B.site g)) old'.opened := by
      intro g x y used
      change ∀ p ∈ (G.reflect bound).pinsIn (mergerArea a i ((G.reflect bound).site g)), x p = y p at used
      rw [← G.mirror_merger_area aPos bound i olderFits g] at used
      exact localKeys g _ _ (G.originalAgreement bound (mergerArea a i (G.site g)) used)
    have observe' (x y : B.RankDraw h) (eq : B.rankObservation r x = B.rankObservation r y) : old'.opened x = old'.opened y :=
      observed _ _ (G.mirrored_observations bound r eq)
    have raw' (x : B.RankDraw h) (g : V) (openKey : g ∈ old'.opened x) :
        early'.succeeds (.inl g) (x (.inl g)) ∧ early'.succeeds (.inr (B.siteName g)) (x (.inr (B.siteName g))) := by
      have present := raw (em.symm x) g openKey
      have rank := (G.mirrorLaw_success bound grid permitPos permitLe rle rPos (em.symm x) (.inl g)).mp present.1
      have perm := (G.mirrorLaw_success bound grid permitPos permitLe rle rPos (em.symm x) (.inr (G.siteName g))).mp present.2
      have eqRank : G.mirrorPins bound (.inl g) = .inl g := rfl
      have eqPerm : G.mirrorPins bound (.inr (G.siteName g)) = .inr (B.siteName g) := congrArg Sum.inr (G.mirrorSiteName bound g)
      change early'.succeeds _ (em (em.symm x) _) at rank perm
      rw [eqRank,Equiv.apply_symm_apply] at rank
      rw [eqPerm,Equiv.apply_symm_apply] at perm
      exact ⟨rank,perm⟩
    have joint' (u : V) :
        let pass := screened early' (areaOf' u) old'.live old'.opened b (2*K) α
        ∀ C, C.card ≤ K → (∃ x, passes pass C x) → early'.weight (cutPins B.siteName C)/2 ≤ early'.prob (passes pass C) := by
      intro pass
      apply G.mirrored_joint_passage bound grid permitPos permitLe rle rPos _ pass _ (joint u)
      intro x
      have areaEq : areaOf' u = mirrorArea count (areaOf u) := (G.mirror_merger_area aPos bound (i+1) newerFits u).symm
      ext g
      let E := blocked (mirrorArea count (areaOf u)) old.live (old.opened ∘ em.symm) b g
      have badEq : G.orientedBad bound old (areaOf u) b g = fun y => E (em y) := by
        funext y
        exact ite_eq_right dir
      have cancel : em.symm (G.mirrorDraw bound x) = x := em.symm_apply_apply x
      simp only [pass,screened,areaEq,old',Finset.mem_filter,Function.comp_apply,cancel,badEq]
      exact and_congr_right (fun _ => (G.mirrorLaw_screen bound grid permitPos permitLe rle rPos E (2*K) α x).symm)
    have child' (except : Option B.Site) (fixed : B.RankDraw h) (g : V) :
        (early'.fixedLaw (B.ignoredPins except) fixed).prob (fun x => B.covers (mergerArea a i (B.site g)) old'.live β g
          ((old'.opened x).filter (B.allowedKey except))) ≤ tOld := by
      let j := except.map (G.mirrorSites bound).symm
      have ej : j.map (G.mirrorSites bound) = except := by cases except <;> simp [j]
      have eq := G.mirrored_coverage_probability bound grid permitPos permitLe rle rPos (area:=mergerArea a i (G.site g))
        old.live old.direction β g old.opened j (em.symm fixed)
      have cancel : G.mirrorDraw bound (em.symm fixed) = fixed := em.apply_symm_apply fixed
      simp only [ej,cancel,G.mirror_merger_area aPos bound i olderFits g,dirTrue,Bool.not_true] at eq
      have prior := child j (em.symm fixed) g
      rw [dirTrue] at prior
      exact eq.symm.le.trans prior
    have h := B.west_update_bound grid permitPos permitLe later positive aPos i β K R budget old' α mono non select (reflectCoin bits)
      local' observe' tNon tSmall Usmall epsNon raw' joint' child' extShort extLong errorPos discard numeric except' (em fixed) u
    have areas : (fun v => mirrorArea count (areaOf v)) = areaOf' := funext (fun v => G.mirror_merger_area aPos bound (i+1) newerFits v)
    have result : next = ⟨bits none,next'.live,next'.opened ∘ em⟩ := by
      dsimp only [next,advance]
      rw [ite_eq_right dir,areas]
    rw [result]
    have prob := G.mirrored_coverage_probability bound grid permitPos permitLe rle rPos (area:=areaOf u)
      next'.live (bits none) R u (next'.opened ∘ em) except fixed
    have cancel (x : B.RankDraw _) : em ((G.mirrorDraw bound).symm x) = x := em.apply_symm_apply x
    have areaEq : mirrorArea count (areaOf u) = areaOf' u := congrFun areas u
    simp only [Function.comp_apply,cancel,areaEq] at prob
    change (early.fixedLaw (G.ignoredPins except) fixed).prob (fun x =>
      G.directionCover (areaOf u) next'.live (bits none) R u ((next'.opened (em x)).filter (G.allowedKey except))) ≤ tNext
    exact prob.le.trans h

end HirschJournal.Marking.Board
