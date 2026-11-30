import HirschJournal.HierarchyGap

/-!
# The raised vertex of a selected child

This combines the actual parent and child row constructions. Every
supported inherited row and output floor is retained by the parent.
At a positive selected price, the new child floors are feasible,
within the specified allowance, and their equalities transfer.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler

namespace ChildSlice

variable {C : Type} (slice : ChildSlice C)

/-- The extra inequalities placed on the installed zero-floor child. -/
def RaisedFeasible (U : Set slice.Coord) (p : slice.Coord → ℝ)
    (raise : slice.Class → C → ℝ) : Prop :=
  slice.FeasibleOn U p ∧ ∀ k c, Supported U (slice.output k c) →
    raise k c ≤ slice.output k c p + slice.offset k c

def RaisedNoMotion (U : Set slice.Coord) (p : slice.Coord → ℝ)
    (raise : slice.Class → C → ℝ) : Prop :=
  ∀ d : slice.Coord → ℝ, (∀ i ∉ U, d i = 0) →
    (∀ r, slice.TightOn U p r → slice.normal r d = 0) →
    (∀ k c, Supported U (slice.output k c) →
      slice.output k c p + slice.offset k c = raise k c → slice.output k c d = 0) → d = 0

end ChildSlice

namespace ParentSlice

variable {L C A T S : Type} [Fintype L]
variable (parent : ParentSlice L C T S) (child : A → ChildSlice C) (attached : A → L)
variable (raise : Classes (L := L) child → C → ℝ)

local notation "M" => parent.install child attached raise

abbrev keepSet (U : Set (Coord L C (ChildCoords child))) (a : A) : Set (child a).Coord :=
  {j | childCoord (⟨a,j⟩ : ChildCoords child) ∈ U}

abbrev childPoint (p : Space L C (ChildCoords child)) (a : A) : (child a).Coord → ℝ :=
  Blocks.projection a (childProjection p)

private theorem inherit_support {U : Set (Coord L C (ChildCoords child))} (a : A)
    {r : (child a).Row} (ret : Supported (keepSet child U a) ((child a).normal r)) :
    (M).Retained U (.child ⟨a,r⟩) := by
  intro v hv
  change (child a).normal r (childPoint child v a) = 0
  exact ret _ (fun j hj => hv _ hj)

private theorem y_support {U : Set (Coord L C (ChildCoords child))} (a : A)
    (k : (child a).Class) (c : C)
    (w : wCoord (attached a) ∈ U) (p : pCoord (attached a) ∈ U)
    (ret : Supported (keepSet child U a) ((child a).output k c)) :
    (M).Retained U (.yFloor ⟨a,k⟩ c) := by
  intro v hv
  have hz := ret (childPoint child v a) (fun j hj => hv _ hj)
  change P (attached a) v + parent.ε * ((child a).output k c) (childPoint child v a) = 0
  simp [P, W, hv _ w, hv _ p, hz]

private theorem child_support_of_y {U : Set (Coord L C (ChildCoords child))} (a : A)
    (k : (child a).Class) (c : C) (eps : 0 < parent.ε)
    (ret : (M).Retained U (.yFloor ⟨a,k⟩ c)) :
    Supported (keepSet child U a) ((child a).output k c) := by
  classical
  intro d hd
  let v : Space L C (ChildCoords child) := childMotion (Blocks.extension a d)
  have hzero : ∀ i ∈ U, v i = 0 := by
    rintro (_ | i) hi
    · rfl
    rcases i with _ | i
    · rfl
    rcases i with _ | i
    · rfl
    rcases i with _ | i
    · rfl
    change Blocks.extension a d i = 0
    let keep : Set (ChildCoords child) := {j | childCoord j ∈ U}
    change i ∈ keep at hi
    exact Blocks.extension_zero_outside (U := keepᶜ) (d := d)
      (fun j hj => hd _ (Set.notMem_compl_iff.mp hj)) i (Set.notMem_compl_iff.mpr hi)
  have he := ret v hzero
  have hrows := (M).child_motion_normal (Blocks.extension a d) (.yFloor ⟨a,k⟩ c)
  change (M).normal (.yFloor ⟨a,k⟩ c) v =
    parent.ε * (child a).output k c
      (Blocks.projection (X := fun b => (child b).Coord) a (Blocks.extension a d)) at hrows
  rw [he, Blocks.projection_extension_self] at hrows
  exact (mul_eq_zero.mp hrows.symm).resolve_left eps.ne'

/-- The actual block child retains the complete geometric invariant after
the parent's selected positive descent. -/
theorem descends_to_child {U : Set (Coord L C (ChildCoords child))}
    {p : Space L C (ChildCoords child)}
    (feasible : (M).Feasible U p) (vertex : (M).NoMotion U p)
    (a : A) (wKeep : wCoord (attached a) ∈ U) (pKeep : pCoord (attached a) ∈ U)
    (eps : 0 < parent.ε) (lambda : 0 < parent.lambda) (lambdaSmall : parent.lambda < parent.δ / 4)
    (δpos : 0 < parent.δ) (raises : ∀ k c, 0 ≤ raise (.inr k) c ∧ raise (.inr k) c ≤ (M).eta)
    (pairs : (child a).PairGap (16 * parent.δ))
    (θpos : 0 < (M).theta p (attached a)) (θupper : (M).theta p (attached a) ≤ parent.δ) :
    let Uchild := keepSet child U a
    let pchild := childPoint child p a
    let aChild (k : (child a).Class) (c : C) :=
      (M).theta p (attached a) + raise (.inr ⟨a,k⟩) c / parent.ε
    (∀ k c, 0 < aChild k c ∧ aChild k c ≤ 2 * parent.δ) ∧
    (child a).RaisedFeasible Uchild pchild aChild ∧
    (child a).RaisedNoMotion Uchild pchild aChild ∧
    (∀ k c, Supported Uchild ((child a).output k c) →
      ((child a).output k c pchild + (child a).offset k c = aChild k c ↔
        (M).Tight U p (.yFloor ⟨a,k⟩ c))) := by
  let Uchild := keepSet child U a
  let pchild := childPoint child p a
  let aChild (k : (child a).Class) (c : C) :=
    (M).theta p (attached a) + raise (.inr ⟨a,k⟩) c / parent.ε
  have hold : (child a).FeasibleOn Uchild pchild := by
    intro r hr
    exact feasible (.child ⟨a,r⟩) (parent.inherit_support child attached raise a hr)
  have hinherited (k : (child a).Class) (c : C)
      (ret : Supported Uchild ((child a).output k c)) :=
    (M).child_inherited_floor feasible (k := ⟨a,k⟩) (c := c) eps lambda lambdaSmall θpos θupper
      (raises ⟨a,k⟩ c) (parent.y_support child attached raise a k c wKeep pKeep ret)
  refine ⟨?_, ⟨hold, fun k c ret => (hinherited k c ret).2.2.1⟩, ?_,
    fun k c ret => (hinherited k c ret).2.2.2⟩
  · intro k c
    have h := (M).child_raise_transfers (point := p) (k := ⟨a,k⟩) (c := c)
      eps lambda lambdaSmall θpos θupper (raises ⟨a,k⟩ c)
    exact ⟨h.1, h.2.1⟩
  · intro d hout hOld hRaised
    refine Blocks.child_block_direction_zero M (fun a => (child a).output)
      (fun a => (child a).normal) (fun _ _ _ => rfl) (fun _ _ => rfl)
      vertex a eps lambda lambdaSmall δpos θpos θupper (fun _ => rfl) raises ?_ d hout ?_ ?_
    · intro k pair retained
      have fp := (M).y_pair_retained_floors pair eps.le
        (parent.installed_child_positive child attached raise ⟨a,k⟩) retained
      exact pairs Uchild pchild hold k pair
        (parent.child_support_of_y child attached raise a k _ eps fp.1)
        (parent.child_support_of_y child attached raise a k _ eps fp.2)
    · intro r hr
      exact hOld r ⟨by
        apply (Blocks.supported_composed_projection (X := fun a => (child a).Coord)
          (a := a) (U := {j : ChildCoords child | childCoord j ∈ U}) ((child a).normal r)).mp
        intro y hy
        have h := hr.1 (childMotion y) (by
          rintro (_ | i) hi
          · rfl
          rcases i with _ | i
          · rfl
          rcases i with _ | i
          · rfl
          rcases i with _ | i
          · rfl
          exact hy _ hi)
        exact h,
        hr.2⟩
    · intro k c hr he
      exact hRaised k c (parent.child_support_of_y child attached raise a k c eps hr) he

variable [Fintype C] [Fintype A] [Fintype T] [Fintype S]

/-- The old zero floors together with a raised floor have exactly the
native raised model's no-motion property. Inherited rows have the same
normals and bounds. This feeds the geometric descent into the next
positive-height module without a new extremality assumption. -/
theorem raised_child_model {U : Set (Coord L C (ChildCoords child))}
    {point : Space L C (ChildCoords child)}
    (eps : 0 ≤ parent.ε) (price : ∀ t i, 0 ≤ parent.testWeight t i)
    (signal : ∀ t i, 0 ≤ parent.signalWeight t i)
    (raiseNonnegative : ∀ k c, 0 ≤ raise k c)
    (feasible : (parent.toChildSlice child attached (fun _ _ => 0) (fun _ _ => le_rfl)
      eps price signal).RaisedFeasible U point raise)
    (vertex : (parent.toChildSlice child attached (fun _ _ => 0) (fun _ _ => le_rfl)
      eps price signal).RaisedNoMotion U point raise) :
    (M).Feasible U point ∧ (M).NoMotion U point := by
  let old := parent.install child attached (fun _ _ => 0)
  have normalEq (r : Row L C (ChildClasses child) T S (ChildRows child)) :
      old.normal r = (M).normal r := by cases r <;> rfl
  have retEq (r : Row L C (ChildClasses child) T S (ChildRows child)) :
      old.Retained U r ↔ (M).Retained U r := by
    unfold ModuleData.Retained
    rw [normalEq]
  have oldFeasible (r : Row L C (ChildClasses child) T S (ChildRows child))
      (hr : (M).Retained U r) : old.bound r ≤ (M).normal r point := by
    rw [← normalEq]
    exact feasible.1 r ((retEq r).mpr hr)
  have hFeasible : (M).Feasible U point := by
    intro r hr
    have ho := oldFeasible r hr
    cases r <;> try exact ho
    case fFloor i c =>
      have h := feasible.2 (.inl (i,false)) c hr
      change raise (.inl (i,false)) c ≤ F i c point + 0 at h
      change raise (.inl (i,false)) c ≤ F i c point
      simpa only [add_zero] using h
    case gFloor i c =>
      have h := feasible.2 (.inl (i,true)) c hr
      change raise (.inl (i,true)) c ≤ G i c point + 0 at h
      change raise (.inl (i,true)) c ≤ G i c point
      simpa only [add_zero] using h
    case yFloor k c =>
      have h := feasible.2 (.inr k) c hr
      change raise (.inr k) c ≤ (M).propagated k c point + (M).yOffset k c at h
      exact sub_le_iff_le_add.mpr h
  refine ⟨hFeasible, fun d hout hTight => ?_⟩
  apply vertex d hout
  · intro r hr
    have hr' : (M).Retained U r := (retEq r).mp hr.1
    have heq : (M).normal r point = old.bound r := by
      exact (congrArg (fun f : Space L C (ChildCoords child) →ₗ[ℝ] ℝ => f point) (normalEq r)).symm.trans hr.2
    have hle : (M).bound r ≤ old.bound r := heq ▸ hFeasible r hr'
    have hge : old.bound r ≤ (M).bound r := by
      cases r <;> try exact le_rfl
      case fFloor i c => exact raiseNonnegative (.inl (i,false)) c
      case gFloor i c => exact raiseNonnegative (.inl (i,true)) c
      case yFloor k c =>
        change 0 - (M).yOffset k c ≤ raise (.inr k) c - (M).yOffset k c
        exact sub_le_sub_right (raiseNonnegative (.inr k) c) _
    have he := hTight r ⟨hr', heq.trans (le_antisymm hge hle)⟩
    exact (congrArg (fun f : Space L C (ChildCoords child) →ₗ[ℝ] ℝ => f d) (normalEq r)).trans he
  · rintro (⟨i, part⟩ | k) c hr he
    · cases part
      · apply hTight (.fFloor i c) ⟨hr, ?_⟩
        change F i c point + 0 = _ at he
        change F i c point = raise (.inl (i,false)) c
        simpa only [add_zero] using he
      · apply hTight (.gFloor i c) ⟨hr, ?_⟩
        change G i c point + 0 = _ at he
        change G i c point = raise (.inl (i,true)) c
        simpa only [add_zero] using he
    · apply hTight (.yFloor k c) ⟨hr, ?_⟩
      exact eq_sub_of_add_eq he

end ParentSlice

end HirschJournal.Scheduler
