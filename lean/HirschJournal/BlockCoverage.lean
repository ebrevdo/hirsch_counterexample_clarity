import HirschJournal.GateInduction

/-!
# Appendix A.4. Local block coverage agrees with the evaluated round

All sources of a test stay inside its block. The witness giving any
charge has the same site as the source. Consequently the actual per-block
update and the single-block test use the same flags and the same keys.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} {slots : ℕ} {G : Board V slots}

/-- Identical liveness on a block gives identical charges on all tests there. -/
theorem Walk.charges_congr {area : Set ℕ} {x y : V} {path : List (Step V)}
    (walk : G.Walk area x path y) {first second : V → Prop}
    (same : ∀ g, G.site g ∈ area → (first g ↔ second g)) : G.charges first path = G.charges second path := by
  induction walk with
  | stop => rfl
  | @next m tail last inside valid walk ih =>
    have flag : G.flagged first m.source m.direction ↔ G.flagged second m.source m.direction := by
      have hsite (k : Fin slots) (g : V) (h : G.candidate m.source m.direction k = some g) : G.site g ∈ area := by
        rw [show G.site g = G.site m.source from congrArg (· / 3) (G.candidate_shape h).2.1]
        exact inside
      constructor
      · rintro ⟨k,g,entry,live⟩
        exact ⟨k,g,entry,(same g (hsite k g entry)).mp live⟩
      · rintro ⟨k,g,entry,live⟩
        exact ⟨k,g,entry,(same g (hsite k g entry)).mpr live⟩
    have eq : G.charge first m = G.charge second m := if_congr flag rfl rfl
    unfold charges at *
    simp only [List.filterMap_cons,eq,ih]

/-- Coverage depends only on liveness and the open keys inside the test block. -/
theorem directionCover_congr {area : Set ℕ} {first second : V → Prop} {dir : Bool} {b : ℕ} {u : V}
    {S T : Finset V} (sameLive : ∀ g, G.site g ∈ area → (first g ↔ second g))
    (sameKeys : ∀ g, G.site g ∈ area → (g ∈ S ↔ g ∈ T)) :
    G.directionCover area first dir b u S ↔ G.directionCover area second dir b u T := by
  have one {first second : V → Prop} {S T : Finset V}
      (sameLive : ∀ g, G.site g ∈ area → (first g ↔ second g))
      (into : ∀ g, G.site g ∈ area → g ∈ S → g ∈ T)
      (h : G.directionCover area first dir b u S) : G.directionCover area second dir b u T := by
    intro path hs
    have copy := hs
    obtain ⟨mid,last,pre,paid,rfl,hpre,hpaid,exit,cost⟩ := copy
    have walk := hpre.walk.append hpaid
    obtain ⟨g,hg,openKey⟩ := h _ hs
    exact ⟨g,walk.charges_congr sameLive ▸ hg,into g (walk.charge_inside hg) openKey⟩
  exact ⟨one sameLive (fun g hg => (sameKeys g hg).mp),
    one (fun g hg => (sameLive g hg).symm) (fun g hg => (sameKeys g hg).mpr)⟩

variable [Fintype V] {h : ℕ} (G)

attribute [local instance 10000] Classical.propDecidable

/-- The block passed to the local coverage proof is the actual block used
by the evaluator for every source or charged key of the test. -/
theorem west_block_coverage {a : ℕ} (positive : 0 < a) (i b K R : ℕ)
    (early late : G.RankLaw (h:=h)) (old : GateFrame (h:=h) G)
    (α : ℕ → ℝ) (threshold : ℝ) (bits : Option V → Bool) (select : CutSelector V slots)
    (keep : V → Prop) (u : V) (x : G.RankDraw h) :
    let areaOf := fun g => mergerArea a i (G.site g)
    let area := areaOf u
    let next := G.westAdvance early late old.live old.opened areaOf b K α threshold bits select
    G.directionCover area next.live next.direction R u ((next.opened x).filter keep) ↔
      G.directionCover area (after (G.westPlan early old.live old.opened area b K α threshold select) bits) (bits none) R u
        ((screened early area old.live old.opened b (2*K) α x).filter (fun g => keep g ∧ late.succeeds (.inl g) (x (.inl g)))) := by
  intro areaOf area next
  apply directionCover_congr
  · intro g inside
    have equal : areaOf g = area := mergerArea_eq positive inside
    change after (G.westPlan early old.live old.opened (areaOf g) b K α threshold select) bits g ↔ _
    rw [equal]
  · intro g inside
    have equal : areaOf g = area := mergerArea_eq positive inside
    simp only [next,westAdvance,screened,Finset.mem_filter,equal]
    tauto

end HirschJournal.Marking.Board
