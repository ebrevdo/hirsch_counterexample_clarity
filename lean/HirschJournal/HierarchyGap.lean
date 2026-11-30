import HirschJournal.PhysicalHierarchy

/-!
# Pair gaps and the leaf motion in the recursive scheduler

The gap holds on any restriction supporting the two output forms.
For positive height it is an ordinary row. For leaves it is a
consequence of the two affine arms of each ordinary floor.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler

namespace ChildSlice

variable {C : Type} (slice : ChildSlice C)

def FeasibleOn (U : Set slice.Coord) (point : slice.Coord → ℝ) : Prop :=
  ∀ r, Supported U (slice.normal r) → slice.bound r ≤ slice.normal r point

def TightOn (U : Set slice.Coord) (point : slice.Coord → ℝ) (r : slice.Row) : Prop :=
  Supported U (slice.normal r) ∧ slice.normal r point = slice.bound r

def NoMotion (U : Set slice.Coord) (point : slice.Coord → ℝ) : Prop :=
  ∀ v : slice.Coord → ℝ, (∀ i ∉ U, v i = 0) →
    (∀ r, slice.TightOn U point r → slice.normal r v = 0) → v = 0

def PairGap (gap : ℝ) : Prop :=
  ∀ U point, slice.FeasibleOn U point → ∀ k (pair : ColorPair C),
    Supported U (slice.output k pair.val.1) →
    Supported U (slice.output k pair.val.2) →
    gap ≤ slice.output k pair.val.1 point + slice.offset k pair.val.1 +
      (slice.output k pair.val.2 point + slice.offset k pair.val.2)

end ChildSlice

private theorem supported_add {I : Type} {U : Set I} {a b : (I → ℝ) →ₗ[ℝ] ℝ}
    (ha : Supported U a) (hb : Supported U b) : Supported U (a+b) := by
  intro v h
  change a v + b v = 0
  rw [ha v h, hb v h, zero_add]

namespace ParentSlice

variable {L C A T S : Type} [Fintype L] [Fintype C] [Fintype A] [Fintype T] [Fintype S]
variable (parent : ParentSlice L C T S) (child : A → ChildSlice C) (attached : A → L)

/-- Both direct classes and all propagated classes have their ordinary
pair rows in the actual recursively built positive-height module. -/
theorem assembled_pair_gap (raise : Classes (L := L) child → C → ℝ)
    (raiseNonnegative : ∀ k c, 0 ≤ raise k c)
    (eps : 0 ≤ parent.ε) (price : ∀ t i, 0 ≤ parent.testWeight t i)
    (signal : ∀ t i, 0 ≤ parent.signalWeight t i) :
    (parent.toChildSlice child attached raise raiseNonnegative eps price signal).PairGap
      (parent.ε * parent.lambda / 4) := by
  intro U p hf k pair hleft hright
  let data := parent.install child attached raise
  have hs := supported_add hleft hright
  rcases k with ⟨i,part⟩ | k
  · cases part
    · have hi := hf (.fPair i pair) hs
      change data.eta ≤ F i pair.val.1 p + F i pair.val.2 p at hi
      change data.eta ≤ F i pair.val.1 p + 0 + (F i pair.val.2 p + 0)
      simpa only [add_zero] using hi
    · have hi := hf (.gPair i pair) hs
      change data.eta ≤ G i pair.val.1 p + G i pair.val.2 p at hi
      change data.eta ≤ G i pair.val.1 p + 0 + (G i pair.val.2 p + 0)
      simpa only [add_zero] using hi
  · have hi := hf (.yPair k pair) hs
    change data.eta - data.yOffset k pair.val.1 - data.yOffset k pair.val.2 ≤
      data.propagated k pair.val.1 p + data.propagated k pair.val.2 p at hi
    change data.eta ≤ data.propagated k pair.val.1 p + data.yOffset k pair.val.1 +
      (data.propagated k pair.val.2 p + data.yOffset k pair.val.2)
    linarith

end ParentSlice

theorem leafSlice_pair_gap {C : Type} [Fintype C] {time slope : ℝ}
    (probeAt raise : C → ℝ) (hRaise : ∀ c, 0 ≤ raise c)
    (slopeNonnegative : 0 ≤ slope)
    (separated : ∀ c d, c ≠ d → 3 < slope * |probeAt c - probeAt d|) :
    (leafSlice time slope probeAt raise hRaise).PairGap 1 := by
  intro U p hf k pair hleft hright
  have lower (c : C) (hc : Supported U (LinearMap.proj c)) :
      slope * |time - probeAt c| - 1 ≤ p c := by
    have hp := hf (c, some false) hc
    have hn := hf (c, some true) hc
    change slope * (time - probeAt c) - 1 ≤ p c at hp
    change slope * (probeAt c - time) - 1 ≤ p c at hn
    by_cases h : probeAt c ≤ time
    · simpa [abs_of_nonneg (sub_nonneg.mpr h)] using hp
    · have he : |time - probeAt c| = probeAt c - time := by
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)), neg_sub]
      rwa [he]
  have h := leaf_pair_gap slopeNonnegative (separated _ _ pair.property)
    (lower _ hleft) (lower _ hright)
  change 1 ≤ p pair.val.1 + 0 + (p pair.val.2 + 0)
  simpa only [add_zero] using h.le

/-- The terminal request is served by an actual equality at the probed
leaf output, using the last geometric invariant in no-motion form. -/
theorem leafSlice_tight {C : Type} [Fintype C] {slope : ℝ}
    (probeAt raise : C → ℝ) (hRaise : ∀ c, 0 ≤ raise c)
    {probe : C} {U : Set C} {p : C → ℝ} (kept : probe ∈ U)
    (hf : (leafSlice (probeAt probe) slope probeAt raise hRaise).FeasibleOn U p)
    (hv : (leafSlice (probeAt probe) slope probeAt raise hRaise).NoMotion U p) :
    p probe = raise probe := by
  classical
  let slice := leafSlice (probeAt probe) slope probeAt raise hRaise
  have hflo : raise probe ≤ p probe := hf (probe, none) (fun v h => h probe kept)
  refine le_antisymm ?_ hflo
  by_contra! h
  let motion (c : C) : ℝ := if c = probe then 1 else 0
  have hOutside : ∀ c : C, c ∉ U → motion c = 0 := by
    intro c hc
    have he : c ≠ probe := fun h => hc (h.symm ▸ kept)
    simp [motion, he]
  have h0 : motion = 0 := hv motion hOutside (by
      intro r hr
      obtain ⟨c, r⟩ := r
      change motion c = 0
      by_cases he : c = probe
      · subst c
        have ht := hr.2
        cases r with
        | none =>
          change p probe = raise probe at ht
          exact False.elim (h.ne' ht)
        | some part =>
          have hh : p probe = -1 := by
            cases part <;> (
              change p probe = slope * (probeAt probe - probeAt probe) - 1 at ht
              simpa using ht)
          linarith [hRaise probe]
      · simp [motion, he])
  have he := congrFun h0 probe
  simp [motion] at he

end HirschJournal.Scheduler
