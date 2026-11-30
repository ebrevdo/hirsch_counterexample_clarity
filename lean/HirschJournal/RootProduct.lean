import HirschJournal.ChildDescent

/-!
# The initial vertex invariant on disjoint scheduler roots

A restricted vertex of the union of root rows gives each root its own
restricted vertex under the corresponding raises. This pays the
starting condition of the request-list induction in §4.5.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler

variable {A C : Type} [Fintype A]

/-- The disjoint product of the installed root subtrees. -/
def rootProduct (root : A → ChildSlice C) : ChildSlice C where
  Coord := Σ a, (root a).Coord
  Class := Σ a, (root a).Class
  Row := Σ a, (root a).Row
  output k c := ((root k.1).output k.2 c).comp (Blocks.projection k.1)
  offset k c := (root k.1).offset k.2 c
  normal r := ((root r.1).normal r.2).comp (Blocks.projection r.1)
  bound r := (root r.1).bound r.2
  outputPositive k c v hv := (root k.1).outputPositive k.2 c _ (fun i => hv ⟨k.1,i⟩)
  ordinaryPositive r v hv := (root r.1).ordinaryPositive r.2 _ (fun i => hv ⟨r.1,i⟩)
  outputFloor k c := by
    obtain ⟨r, hr, hb⟩ := (root k.1).outputFloor k.2 c
    refine ⟨⟨k.1,r⟩, ?_, hb⟩
    rw [hr]

/-- Each disjoint root inherits feasibility and the no-motion property
with its own raised red floors. -/
theorem root_of_product (root : A → ChildSlice C)
    (U : Set (Σ a, (root a).Coord)) (point : (Σ a, (root a).Coord) → ℝ)
    (raise : (Σ a, (root a).Class) → C → ℝ)
    (feasible : (rootProduct root).RaisedFeasible U point raise)
    (vertex : (rootProduct root).RaisedNoMotion U point raise) (a : A) :
    let keep : Set (root a).Coord := {i | (⟨a,i⟩ : Σ a, (root a).Coord) ∈ U}
    let p := Blocks.projection a point
    let aRoot (k : (root a).Class) (c : C) := raise ⟨a,k⟩ c
    (root a).RaisedFeasible keep p aRoot ∧ (root a).RaisedNoMotion keep p aRoot := by
  classical
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro r hr
    exact feasible.1 ⟨a,r⟩ ((Blocks.supported_composed_projection (X := fun b => (root b).Coord) (U := U) ((root a).normal r)).mpr hr)
  · intro k c hkeep
    exact feasible.2 ⟨a,k⟩ c
      ((Blocks.supported_composed_projection (X := fun b => (root b).Coord) (U := U) ((root a).output k c)).mpr hkeep)
  · intro d hout hOld hNew
    have hzero : Blocks.extension (X := fun b => (root b).Coord) a d = 0 := by
      apply vertex (Blocks.extension (X := fun b => (root b).Coord) a d) (Blocks.extension_zero_outside (U := U) hout)
      · rintro ⟨b,r⟩ hr
        change (root b).normal r (Blocks.projection b (Blocks.extension (X := fun b => (root b).Coord) a d)) = 0
        by_cases he : b = a
        · subst b
          rw [Blocks.projection_extension_self]
          exact hOld r ⟨(Blocks.supported_composed_projection (X := fun b => (root b).Coord) (U := U) ((root a).normal r)).mp hr.1, hr.2⟩
        · rw [Blocks.projection_extension_other he, map_zero]
      · rintro ⟨b,k⟩ c hs he
        change (root b).output k c (Blocks.projection b (Blocks.extension (X := fun b => (root b).Coord) a d)) = 0
        by_cases hb : b = a
        · subst b
          rw [Blocks.projection_extension_self]
          exact hNew k c ((Blocks.supported_composed_projection (X := fun b => (root b).Coord) (U := U) ((root a).output k c)).mp hs) he
        · rw [Blocks.projection_extension_other hb, map_zero]
    have h := congrArg (Blocks.projection (X := fun b => (root b).Coord) a) hzero
    simpa only [Blocks.projection_extension_self, map_zero] using h

end HirschJournal.Scheduler
