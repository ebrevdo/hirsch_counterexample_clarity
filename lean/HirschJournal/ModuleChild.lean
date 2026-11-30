import HirschJournal.ModuleChoice

/-!
# Passing the vertex to an installed child

A child-only direction has no parent components. The inherited raised
floors match the retained parent floors and all propagated pair rows at
the selected label are strict. This is the last local step of §4.3.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler

variable {L C D : Type}

/-- Embed a motion of the installed children with all local coordinates fixed. -/
def childMotion (d : D → ℝ) : Space L C D
  | .inl _ | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr (.inl _))) => 0
  | .inr (.inr (.inr (.inr i))) => d i

@[simp] theorem childProjection_childMotion (d : D → ℝ) :
    childProjection (childMotion d : Space L C D) = d := rfl

namespace ModuleData

variable {K T S B : Type} [Fintype L] (data : ModuleData L C D K T S B)

theorem child_motion_normal (d : D → ℝ) (r : Row L C K T S B) :
    data.normal r (childMotion d) =
      match r with
      | .yFloor k c => data.ε * data.output k c d
      | .yPair k p => data.ε * (data.output k p.val.1 d + data.output k p.val.2 d)
      | .child r => data.childNormal r d
      | _ => 0 := by
  cases r <;>
    simp [normal, propagated, W, P, F, G, wCoord, pCoord, fCoord, gCoord,
      childMotion, LinearMap.sum_apply, mul_add]

/-- A motion of one child preserving its inherited rows and raised floors
would contradict extremality of the parent. The parameter belongs records
the output classes of that child. Other outputs see zero velocity. -/
theorem child_motion_zero_of_parent {U : Set (Coord L C D)} {point : Space L C D}
    (hv : data.NoMotion U point) {i : L}
    (hε : 0 < data.ε) (hLambda : 0 < data.lambda) (hΛ : data.lambda < data.δ / 4)
    (hδ : 0 < data.δ) (hθ : 0 < data.theta point i) (hθupper : data.theta point i ≤ data.δ)
    (belongs : K → Prop) (attached : ∀ k, belongs k → data.attach k = i)
    (hraise : ∀ k c, 0 ≤ data.yRaise k c ∧ data.yRaise k c ≤ data.eta)
    (hchildPair : ∀ k p, belongs k → data.Retained U (.yPair k p) →
      16 * data.δ ≤ data.childValue point k p.val.1 + data.childValue point k p.val.2)
    (d : D → ℝ) (hout : ∀ j, childCoord j ∉ U → d j = 0)
    (hforeign : ∀ k c, ¬belongs k → data.output k c d = 0)
    (hChild : ∀ r, data.Tight U point (.child r) → data.childNormal r d = 0)
    (hRaiseMotion : ∀ k c, belongs k → data.Retained U (.yFloor k c) →
      data.childValue point k c = data.theta point i + data.yRaise k c / data.ε →
      data.output k c d = 0) : d = 0 := by
  classical
  have hzero : (childMotion d : Space L C D) = 0 := by
    apply hv
    · rintro (j | j) hj
      · rfl
      rcases j with j | j
      · rfl
      rcases j with j | j
      · rfl
      rcases j with j | j
      · rfl
      exact hout j hj
    intro r hr
    rw [data.child_motion_normal]
    cases r <;> try rfl
    case yFloor k c =>
      change data.ε * data.output k c d = 0
      by_cases hk : belongs k
      · have hfloor : data.Y point k c = data.yRaise k c := by
          have he : data.propagated k c point = data.yRaise k c - data.yOffset k c := hr.2
          unfold Y
          linarith
        have hθ' : 0 < data.theta point (data.attach k) := by rwa [attached k hk]
        have hθupper' : data.theta point (data.attach k) ≤ data.δ := by rwa [attached k hk]
        have hchild := (data.child_raise_transfers hε hLambda hΛ hθ' hθupper' (hraise k c)).2.2.2.mp hfloor
        rw [attached k hk] at hchild
        rw [hRaiseMotion k c hk hr.1 hchild, mul_zero]
      · rw [hforeign k c hk, mul_zero]
    case yPair k p =>
      change data.ε * (data.output k p.val.1 d + data.output k p.val.2 d) = 0
      by_cases hk : belongs k
      · have hup : data.theta point (data.attach k) ≤ data.δ := by rwa [attached k hk]
        have hlt := data.propagated_pair_strict p hε hΛ hδ hup (hchildPair k p hk hr.1)
        have he : data.propagated k p.val.1 point + data.propagated k p.val.2 point =
            data.eta - data.yOffset k p.val.1 - data.yOffset k p.val.2 := hr.2
        unfold Y at hlt
        linarith
      · rw [hforeign k _ hk, hforeign k _ hk, add_zero, mul_zero]
    case child r =>
      exact hChild r hr
  funext j
  exact congrFun hzero (childCoord j : Coord L C D)

/-- The raised output inequalities of the retained child are feasible and
an equality transfers in either direction. -/
theorem child_inherited_floor {U : Set (Coord L C D)} {point : Space L C D}
    (hf : data.Feasible U point) {k : K} {c : C}
    (hε : 0 < data.ε) (hLambda : 0 < data.lambda) (hΛ : data.lambda < data.δ / 4)
    (hθ : 0 < data.theta point (data.attach k))
    (hθupper : data.theta point (data.attach k) ≤ data.δ)
    (hraise : 0 ≤ data.yRaise k c ∧ data.yRaise k c ≤ data.eta)
    (hret : data.Retained U (.yFloor k c)) :
    let a := data.theta point (data.attach k) + data.yRaise k c / data.ε
    0 < a ∧ a ≤ 2 * data.δ ∧ a ≤ data.childValue point k c ∧
      (data.childValue point k c = a ↔ data.Tight U point (.yFloor k c)) := by
  obtain ⟨hpos, hup, hflo, heq⟩ := data.child_raise_transfers hε hLambda hΛ hθ hθupper hraise
  have hp := hf (.yFloor k c) hret
  change data.yRaise k c - data.yOffset k c ≤ data.propagated k c point at hp
  refine ⟨hpos, hup, hflo.mp (by unfold Y; linarith), ?_⟩
  rw [← heq]
  constructor
  · intro h
    exact ⟨hret, by unfold Y at h; exact eq_sub_of_add_eq h⟩
  · intro h
    have hh : data.propagated k c point = data.yRaise k c - data.yOffset k c := h.2
    unfold Y
    linarith

end ModuleData

end HirschJournal.Scheduler
