import HirschJournal.ModuleRows
import Mathlib.Tactic.Ring

/-!
# Exact scheduler-coordinate motions

The unit motions vary one physical link coordinate. The simultaneous
large-label motion varies only W in the physical chart. Its effects on
the derived p, F, and G entries are thereby automatic.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler

variable {L C D K T S B : Type}

/-- Scalar indicator used in the normal values of unit motions. -/
def indicator {X : Type} (x y : X) : ℝ := by
  classical
  exact if x = y then 1 else 0

theorem indicator_eq (X : Type) (x : X) : indicator x x = 1 := by
  simp [indicator]

theorem indicator_ne {X : Type} {x y : X} (h : x ≠ y) : indicator x y = 0 := by
  simp [indicator, h]

/-- Change exactly one physical coordinate by one. -/
def unit (j : Coord L C D) : Space L C D := fun k => indicator k j

theorem unit_apply (j k : Coord L C D) : unit j k = indicator k j := rfl

theorem unit_ne_zero (j : Coord L C D) : unit j ≠ 0 := by
  intro h
  have h' := congrFun h j
  simp [unit_apply, indicator] at h'

theorem unit_supported {U : Set (Coord L C D)} {j : Coord L C D} (hj : j ∈ U) :
    ∀ i ∉ U, unit j i = 0 := by
  intro i hi
  have hne : i ≠ j := fun he => hi (he.symm ▸ hj)
  simp [unit_apply, indicator, hne]

/-- Vary W at each label by the amount specified by the direction. -/
def wMotion (direction : L → ℝ) : Space L C D
  | .inl i => direction i
  | .inr _ => 0

namespace ModuleData

variable [Fintype L] (data : ModuleData L C D K T S B)

theorem retained_of_unit {U : Set (Coord L C D)} {j : Coord L C D} {r : Row L C K T S B}
    (hr : data.Retained U r) (hn : data.normal r (unit j) ≠ 0) : j ∈ U := by
  classical
  by_contra hj
  exact hn (hr _ (fun i hi => unit_supported (U := Uᶜ) hj i (by simpa using hi)))

theorem retained_single {U : Set (Coord L C D)} {j : Coord L C D} {r : Row L C K T S B}
    (hj : j ∈ U) (hn : data.normal r = LinearMap.proj j) : data.Retained U r := by
  intro v hv
  rw [hn]
  exact hv j hj

/-- The actual row velocities when the F-W coordinate moves. -/
theorem f_unit_normal (i : L) (c : C) (row : Row L C K T S B) :
    data.normal row (unit (fCoord i c)) =
      match row with
      | .fLink j d | .fFloor j d => indicator (j,d) (i,c)
      | .fPair j p => indicator (j,p.val.1) (i,c) + indicator (j,p.val.2) (i,c)
      | _ => 0 := by
  classical
  have hchild : childProjection (unit (fCoord i c : Coord L C D)) = 0 := by
    funext x
    simp [childProjection, childCoord, fCoord, unit_apply, indicator]
  simp only [fCoord] at hchild
  cases row <;>
    simp [normal, W, P, F, G, propagated, hchild, wCoord, pCoord, fCoord, gCoord,
      unit_apply, indicator, LinearMap.sum_apply, smul_eq_mul]

/-- The actual row velocities when the G-p/2 coordinate moves. -/
theorem g_unit_normal (i : L) (c : C) (row : Row L C K T S B) :
    data.normal row (unit (gCoord i c)) =
      match row with
      | .gLink j d | .gFloor j d => indicator (j,d) (i,c)
      | .gPair j p => indicator (j,p.val.1) (i,c) + indicator (j,p.val.2) (i,c)
      | _ => 0 := by
  classical
  have hchild : childProjection (unit (gCoord i c : Coord L C D)) = 0 := by
    funext x
    simp [childProjection, childCoord, gCoord, unit_apply, indicator]
  simp only [gCoord] at hchild
  cases row <;>
    simp [normal, W, P, F, G, propagated, hchild, wCoord, pCoord, fCoord, gCoord,
      unit_apply, indicator, LinearMap.sum_apply, smul_eq_mul]

/-- The row velocities when p-W moves. This keeps the G link fixed while
changing G by half as much as p. -/
theorem p_unit_normal (i : L) (row : Row L C K T S B) :
    data.normal row (unit (pCoord i)) =
      match row with
      | .pFloor j | .pLink j => indicator j i
      | .gFloor j _ => indicator j i / 2
      | .gPair j _ => indicator j i
      | .yFloor k _ => indicator (data.attach k) i
      | .yPair k _ => 2 * indicator (data.attach k) i
      | .price t => data.testWeight t i
      | _ => 0 := by
  classical
  have hchild : childProjection (unit (pCoord i : Coord L C D)) = 0 := by
    funext x
    simp [childProjection, childCoord, pCoord, unit_apply, indicator]
  simp only [pCoord] at hchild
  cases row <;>
    simp [normal, W, P, F, G, propagated, hchild, wCoord, pCoord, fCoord, gCoord,
      unit_apply, indicator, LinearMap.sum_apply, smul_eq_mul, mul_ite] <;> split_ifs <;> ring

/-- The row velocities when only the W coordinates move.
The three kinds of links do not change. -/
theorem w_motion_normal (zDir : L → ℝ) (row : Row L C K T S B) :
    data.normal row (wMotion zDir) =
      match row with
      | .wFloor i | .pFloor i | .fFloor i _ => zDir i
      | .fPair i _ => 2 * zDir i
      | .gFloor i _ => zDir i / 2
      | .gPair i _ => zDir i
      | .yFloor k _ => zDir (data.attach k)
      | .yPair k _ => 2 * zDir (data.attach k)
      | .price t => ∑ i, data.testWeight t i * zDir i
      | .signal t => ∑ i, data.signalWeight t i * zDir i
      | _ => 0 := by
  have hchild : childProjection (wMotion zDir : Space L C D) = 0 := by
    funext x
    simp [childProjection, childCoord, wMotion]
  cases row <;>
    simp [normal, W, P, F, G, propagated, hchild, wCoord, pCoord, fCoord, gCoord,
      wMotion, LinearMap.sum_apply, smul_eq_mul] <;> ring

/-- At a vertex, the retained F-W coordinate must see a tight link, floor,
or pair. -/
theorem f_unit_tight {U : Set (Coord L C D)} {point : Space L C D}
    (hvertex : data.NoMotion U point) {i : L} {c : C} (hret : fCoord i c ∈ U) :
    data.Tight U point (.fLink i c) ∨ data.Tight U point (.fFloor i c) ∨
      ∃ p : ColorPair C, (p.val.1 = c ∨ p.val.2 = c) ∧ data.Tight U point (.fPair i p) := by
  classical
  by_contra! h
  apply unit_ne_zero (fCoord i c)
  apply hvertex _ (unit_supported hret)
  intro r hr
  rw [data.f_unit_normal]
  cases r <;> try rfl
  case fLink j d =>
    by_cases hcoord : (j,d) = (i,c)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hcoord
      exact False.elim (h.1 hr)
    · exact indicator_ne hcoord
  case fFloor j d =>
    by_cases hcoord : (j,d) = (i,c)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hcoord
      exact False.elim (h.2.1 hr)
    · exact indicator_ne hcoord
  case fPair j p =>
    have hz (d : C) (hd : d = p.val.1 ∨ d = p.val.2) : indicator (j,d) (i,c) = 0 := by
      by_cases hcoord : (j,d) = (i,c)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hcoord
        exact False.elim (h.2.2 p (hd.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)) hr)
      · exact indicator_ne hcoord
    simp [hz p.val.1 (Or.inl rfl), hz p.val.2 (Or.inr rfl)]

/-- At a vertex, the retained G-p/2 coordinate must see a tight link, floor,
or pair. -/
theorem g_unit_tight {U : Set (Coord L C D)} {point : Space L C D}
    (hvertex : data.NoMotion U point) {i : L} {c : C} (hret : gCoord i c ∈ U) :
    data.Tight U point (.gLink i c) ∨ data.Tight U point (.gFloor i c) ∨
      ∃ p : ColorPair C, (p.val.1 = c ∨ p.val.2 = c) ∧ data.Tight U point (.gPair i p) := by
  classical
  by_contra! h
  apply unit_ne_zero (gCoord i c)
  apply hvertex _ (unit_supported hret)
  intro r hr
  rw [data.g_unit_normal]
  cases r <;> try rfl
  case gLink j d =>
    by_cases hcoord : (j,d) = (i,c)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hcoord
      exact False.elim (h.1 hr)
    · exact indicator_ne hcoord
  case gFloor j d =>
    by_cases hcoord : (j,d) = (i,c)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hcoord
      exact False.elim (h.2.1 hr)
    · exact indicator_ne hcoord
  case gPair j p =>
    have hz (d : C) (hd : d = p.val.1 ∨ d = p.val.2) : indicator (j,d) (i,c) = 0 := by
      by_cases hcoord : (j,d) = (i,c)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hcoord
        exact False.elim (h.2.2 p (hd.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)) hr)
      · exact indicator_ne hcoord
    simp [hz p.val.1 (Or.inl rfl), hz p.val.2 (Or.inr rfl)]

end ModuleData

end HirschJournal.Scheduler
