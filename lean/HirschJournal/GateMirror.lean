import HirschJournal.IgnoredSite
import HirschJournal.GatePassage

/-!
# Appendix A.1–A.4. Transport of the complete induction hypotheses

A mirrored update uses the same keys and a permutation of permissions.
The conditional and unconditional hypotheses stay true when the old
geographical direction is normalized to west.
-/

noncomputable section
open Classical

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} [Fintype V] {slots h : ℕ} (G : Board V slots) {count : ℕ}
  (bound : ∀ u, G.layer u < 3*count)

theorem mirrored_observations (r : ℕ) {x y : (G.reflect bound).RankDraw h}
    (same : (G.reflect bound).rankObservation r x = (G.reflect bound).rankObservation r y) :
    G.rankObservation r ((G.mirrorDraw bound).symm x) = G.rankObservation r ((G.mirrorDraw bound).symm y) := by
  funext i
  cases i with
  | inl g => exact congrFun same (.inl g)
  | inr j => exact congrFun same (.inr (G.mirrorSites bound j))

variable (grid : RankGrid h) {permit : ℝ} (permitPos : 0 < permit) (permitLe : permit ≤ 1)
  {r : ℕ} (le : r ≤ h+1) (rPos : 0 < grid.below r)

/-- The induction's directional fixed-site coverage event has the same
probability on the mirrored board. -/
theorem mirrored_coverage_probability {area : Set ℕ} (live : V → Prop) (d : Bool) (b : ℕ) (u : V)
    (openKeys : G.RankDraw h → Finset V) (except : Option G.Site) (fixed : G.RankDraw h) :
    let q := G.rateLaw grid permitPos permitLe le rPos
    let q' := (G.reflect bound).rateLaw grid permitPos permitLe le rPos
    let e := G.mirrorDraw (h:=h) bound
    let except' := except.map (G.mirrorSites bound)
    (q.fixedLaw (G.ignoredPins except) fixed).prob (fun x =>
      G.directionCover area live d b u ((openKeys x).filter (G.allowedKey except))) =
    (q'.fixedLaw ((G.reflect bound).ignoredPins except') (e fixed)).prob (fun x =>
      (G.reflect bound).directionCover (mirrorArea count area) live (!d) b u
        ((openKeys (e.symm x)).filter ((G.reflect bound).allowedKey except'))) := by
  intro q q' e except'
  have eqKeys (x : G.RankDraw h) : ((openKeys (e.symm (e x))).filter ((G.reflect bound).allowedKey except')) =
      ((openKeys x).filter (G.allowedKey except)) := by
    rw [Equiv.symm_apply_apply]
    ext g
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => G.allowedKey_mirror bound except g)
  have same : (fun x => G.directionCover area live d b u ((openKeys x).filter (G.allowedKey except))) =
      fun x => (G.reflect bound).directionCover (mirrorArea count area) live (!d) b u
        ((openKeys (e.symm (e x))).filter ((G.reflect bound).allowedKey except')) := by
    funext x
    rw [eqKeys]
    exact propext (G.directionCover_reflect bound live b _)
  rw [same]
  have eq := G.mirror_fixed_prob bound grid permitPos permitLe le rPos (G.ignoredPins except) fixed
    (fun x => (G.reflect bound).directionCover (mirrorArea count area) live (!d) b u
      ((openKeys (e.symm x)).filter ((G.reflect bound).allowedKey except')))
  rw [G.ignoredPins_mirror bound] at eq
  exact eq

/-- A jointly possible set of keys has the same weight and the same
passage probability under the sample permutation. -/
theorem mirrored_joint_passage {K : ℕ} (original : G.RankDraw h → Finset V)
    (reflected : (G.reflect bound).RankDraw h → Finset V)
    (same : ∀ x, reflected (G.mirrorDraw bound x) = original x)
    (joint : ∀ B, B.card ≤ K → (∃ x, passes original B x) →
      (G.rateLaw grid permitPos permitLe le rPos).weight (cutPins G.siteName B)/2 ≤
        (G.rateLaw grid permitPos permitLe le rPos).prob (passes original B)) :
    ∀ B, B.card ≤ K → (∃ x, passes reflected B x) →
      ((G.reflect bound).rateLaw grid permitPos permitLe le rPos).weight (cutPins (G.reflect bound).siteName B)/2 ≤
        ((G.reflect bound).rateLaw grid permitPos permitLe le rPos).prob (passes reflected B) := by
  intro B card possible
  obtain ⟨x,hx⟩ := possible
  have atOriginal : passes original B ((G.mirrorDraw bound).symm x) := by
    unfold passes at *
    rw [← same,Equiv.apply_symm_apply]
    exact hx
  have h := joint B card ⟨_,atOriginal⟩
  have eqW := G.mirrorLaw_weight bound grid permitPos permitLe le rPos (cutPins G.siteName B)
  rw [G.cutPins_mirror bound] at eqW
  rw [eqW] at h
  have eqE : passes original B = fun x => passes reflected B (G.mirrorDraw bound x) := by
    funext x
    unfold passes
    rw [same]
  rw [eqE,G.mirrorLaw_prob_to bound grid permitPos permitLe le rPos] at h
  exact h

variable (cutPos : ∀ j ≤ h, 0 < grid.below j) (a K : ℕ) (β : ℕ → ℕ) (α : ℕ → ℕ → ℝ)
  (t : ℕ → ℝ) (select : CutSelector V slots) (bits : Fin h → Option V → Bool)

/-- The original-coordinate screen is literally the west screen in the
branch in which the preceding direction was west. -/
theorem screenedFrame_west (ok : r < h) (area : Set ℕ) :
    let old := G.evaluate grid permitPos permitLe cutPos bound a K β α t select bits (r-1) ((Nat.sub_le ..).trans_lt ok)
    old.direction = false →
      G.screenedFrame grid permitPos permitLe cutPos bound a K β α t select bits r ok area =
      screened (G.atCutoff grid permitPos permitLe cutPos r ok.le) area old.live old.opened (β (r-1)+3) (2*K) (α r) := by
  intro old dir
  funext x
  ext g
  have event : G.orientedBad bound old area (β (r-1)+3) g = blocked area old.live old.opened (β (r-1)+3) g := by
    funext y
    exact ite_eq_left dir
  change g ∈ (old.opened x).filter (fun g => (G.atCutoff grid permitPos permitLe cutPos r ok.le).screen
    (G.orientedBad bound old area (β (r-1)+3) g) (2*K) (α r) x) ↔ _
  simp only [Finset.mem_filter,screened,event]

/-- The original-coordinate screen is the mirrored west screen in the
branch in which the preceding direction was east. -/
theorem screenedFrame_east (ok : r < h) (area : Set ℕ) (x : G.RankDraw h) :
    let old := G.evaluate grid permitPos permitLe cutPos bound a K β α t select bits (r-1) ((Nat.sub_le ..).trans_lt ok)
    old.direction ≠ false →
      screened ((G.reflect bound).atCutoff grid permitPos permitLe cutPos r ok.le) (mirrorArea count area) old.live
          (old.opened ∘ (G.mirrorDraw bound).symm) (β (r-1)+3) (2*K) (α r) (G.mirrorDraw bound x) =
        G.screenedFrame grid permitPos permitLe cutPos bound a K β α t select bits r ok area x := by
  intro old dir
  ext g
  let E := blocked (mirrorArea count area) old.live (old.opened ∘ (G.mirrorDraw bound).symm) (β (r-1)+3) g
  have event : G.orientedBad bound old area (β (r-1)+3) g = fun y => E (G.mirrorDraw bound y) := by
    funext y
    exact ite_eq_right dir
  simp only [screened,screenedFrame,Finset.mem_filter,Function.comp_apply,Equiv.symm_apply_apply]
  change (g ∈ old.opened x ∧ ((G.reflect bound).atCutoff grid permitPos permitLe cutPos r ok.le).screen E (2*K) (α r)
    (G.mirrorDraw bound x)) ↔ g ∈ old.opened x ∧
    (G.atCutoff grid permitPos permitLe cutPos r ok.le).screen (G.orientedBad bound old area (β (r-1)+3) g) (2*K) (α r) x
  rw [event]
  exact and_congr_right (fun _ => (G.mirrorLaw_screen bound grid permitPos permitLe (ok.le.trans (Nat.le_succ _))
    (cutPos r ok.le) E (2*K) (α r) x).symm)

end HirschJournal.Marking.Board
