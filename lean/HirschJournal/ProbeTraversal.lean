import HirschJournal.NodeAlternative
import HirschJournal.NativeRepresentative
import HirschJournal.SchedulerInterface

/-!
# The attachment invariant on probe subtrees

A vertex witness remembers the available raises and how every supported
tight output exhibits its originating client. At the selected price,
the child-floor identities transport this witness to every subtree of
that attachment.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha T S : Type} [DecidableEq Client]
variable [Fintype L] [Fintype C] [Fintype T] [Fintype S]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C Alpha → LevelSlice L C T S)
variable (U : Set (Declared (entries ms))) (point : Declared (entries ms) → ℝ)
variable (probe : C) (tight : Set Client)

local notation "Native" => nativeSlice fallback ms time slope probes load
local notation "Names" => declaredNames fallback ms time slope probes load
local notation "Route" => classRoute fallback ms time slope probes load

/-- The data carried by the geometric induction are actual raised slice
conditions. Output origin is independent of the route by which service
reached the attachment. -/
def Live (height : ℕ) (m : ModulePlacement Client L C Alpha)
    (hm : m ∈ ms) (hh : m.2.height = height) (allowance : ℝ) : Prop :=
  let slice := (Native) height m
  let native := point ∘ (Names) hm hh
  let keep := (Names) hm hh ⁻¹' U
  ∃ raise : slice.Class → C → ℝ,
    (∀ k c, 0 ≤ raise k c ∧ raise k c ≤ allowance) ∧
    slice.RaisedFeasible keep native raise ∧ slice.RaisedNoMotion keep native raise ∧
    ∀ k, Supported keep (slice.output k probe) →
      slice.output k probe native + slice.offset k probe = raise k probe →
        ((Route) height m k).client ∈ tight

variable {fallback ms time slope probes load U point probe tight}

/-- A tight output of the current native module witnesses its own client
when the class is one of its direct classes. -/
theorem direct_from_live {height : ℕ}
    {m : ModulePlacement Client L C Alpha} {hm : m ∈ ms} {hh : m.2.height = height}
    {allowance : ℝ} {k : ((Native) height m).Class}
    (witness : Live fallback ms time slope probes load U point probe tight height m hm hh allowance)
    (direct : ((Route) height m k).client = m.1)
    (everyRaise : ∀ raise : ((Native) height m).Class → C → ℝ,
      (∀ k c, 0 ≤ raise k c ∧ raise k c ≤ allowance) →
      ((Native) height m).RaisedFeasible ((Names) hm hh ⁻¹' U) (point ∘ (Names) hm hh) raise →
      ((Native) height m).RaisedNoMotion ((Names) hm hh ⁻¹' U) (point ∘ (Names) hm hh) raise →
      Supported ((Names) hm hh ⁻¹' U) (((Native) height m).output k probe) ∧
      ((Native) height m).output k probe (point ∘ (Names) hm hh) + ((Native) height m).offset k probe =
        raise k probe) :
    m.1 ∈ tight := by
  obtain ⟨raise,hraise,hfeas,hvertex,showTight⟩ := witness
  obtain ⟨hs,he⟩ := everyRaise raise hraise hfeas hvertex
  exact direct ▸ showTight k hs he

/-- Transport tight-output service to a selected actual attached
child using the checked raised floor identity. -/
theorem inherited_live {height : ℕ}
    {m : ModulePlacement Client L C Alpha} {hm : m ∈ ms} {hh : m.2.height = height+1}
    (j : Fin (children ms m.1 height).length)
    (childMember : (children ms m.1 height).get j ∈ ms)
    (childHeight : ((children ms m.1 height).get j).2.height = height)
    (raise : ((Native) (height+1) m).Class → C → ℝ)
    (transferParent : ∀ k, Supported ((Names) hm hh ⁻¹' U) (((Native) (height+1) m).output k probe) →
      ((Native) (height+1) m).output k probe (point ∘ (Names) hm hh) +
        ((Native) (height+1) m).offset k probe = raise k probe →
        ((Route) (height+1) m k).client ∈ tight)
    (allowance : ℝ)
    (newRaise : ((Native) height ((children ms m.1 height).get j)).Class → C → ℝ)
    (bounds : ∀ k c, 0 ≤ newRaise k c ∧ newRaise k c ≤ allowance)
    (feas : ((Native) height ((children ms m.1 height).get j)).RaisedFeasible
      ((Names) childMember childHeight ⁻¹' U) (point ∘ (Names) childMember childHeight) newRaise)
    (vertex : ((Native) height ((children ms m.1 height).get j)).RaisedNoMotion
      ((Names) childMember childHeight ⁻¹' U) (point ∘ (Names) childMember childHeight) newRaise)
    (identifies : ∀ k,
      Supported ((Names) childMember childHeight ⁻¹' U)
        (((Native) height ((children ms m.1 height).get j)).output k probe) →
      ((Native) height ((children ms m.1 height).get j)).output k probe
          (point ∘ (Names) childMember childHeight) +
        ((Native) height ((children ms m.1 height).get j)).offset k probe = newRaise k probe →
      Supported ((Names) hm hh ⁻¹' U) (((Native) (height+1) m).output (.inr ⟨j,k⟩) probe) ∧
      ((Native) (height+1) m).output (.inr ⟨j,k⟩) probe (point ∘ (Names) hm hh) +
        ((Native) (height+1) m).offset (.inr ⟨j,k⟩) probe = raise (.inr ⟨j,k⟩) probe) :
    Live fallback ms time slope probes load U point probe tight height
      ((children ms m.1 height).get j) childMember childHeight allowance := by
  refine ⟨newRaise,bounds,feas,vertex,fun k hs he => ?_⟩
  obtain ⟨hSupport,hFloor⟩ := identifies k hs he
  exact transferParent (.inr ⟨j,k⟩) hSupport hFloor

/-- At a leaf the inherited raised model immediately gives a tight
native output of the probed color. -/
theorem live_leaf_client {m : ModulePlacement Client L C Alpha} {hm : m ∈ ms}
    {hh : m.2.height = 0} {allowance : ℝ}
    (probeTime : time = probes probe)
    (present : (m.1, Slot.leaf probe) ∈ declaredIn (entries ms) '' U)
    (witness : Live fallback ms time slope probes load U point probe tight 0 m hm hh allowance) :
    m.1 ∈ tight := by
  classical
  obtain ⟨raise,hranges,hfeas,hvertex,htransfer⟩ := witness
  let n := (Native) 0 m
  let keep : Set C := (Names) hm hh ⁻¹' U
  let p : C → ℝ := point ∘ (Names) hm hh
  have hkeep : probe ∈ keep := by
    obtain ⟨v,hv,he⟩ := present
    have same : v = (Names) hm hh probe := Subtype.ext he
    change (Names) hm hh probe ∈ U
    rw [← same]
    exact hv
  have hSupport : Supported keep (n.output () probe) := fun v hv => hv probe hkeep
  have hlo : raise () probe ≤ p probe := by
    have he : raise () probe ≤ p probe + 0 := hfeas.2 () probe hSupport
    linarith
  have hEq : p probe = raise () probe := by
    refine le_antisymm ?_ hlo
    by_contra! h
    let motion (c : C) : ℝ := if c = probe then 1 else 0
    have hOut : ∀ c ∉ keep, motion c = 0 := by
      intro c hc
      simp [motion, show c ≠ probe from fun e => hc (e.symm ▸ hkeep)]
    have hZero : motion = 0 := hvertex motion hOut (by
      rintro ⟨c,label⟩ hs
      change motion c = 0
      by_cases hc : c = probe
      · subst c
        have ht := hs.2
        cases label with
        | none =>
          change p probe = 0 at ht
          linarith [(hranges () probe).1]
        | some b =>
          cases b
          · change p probe = slope * (time - probes probe) - 1 at ht
            rw [probeTime, sub_self, mul_zero, zero_sub] at ht
            linarith [(hranges () probe).1]
          · change p probe = slope * (probes probe - time) - 1 at ht
            rw [probeTime, sub_self, mul_zero, zero_sub] at ht
            linarith [(hranges () probe).1]
      · simp [motion,hc]) (by
      rintro ⟨⟩ c hc hs
      change motion c = 0
      by_cases hc' : c = probe
      · subst c
        have h' : p probe + 0 = raise () probe := hs
        linarith
      · simp [motion,hc'])
    have he := congrFun hZero probe
    simp [motion] at he
  apply htransfer ()
  · exact hSupport
  · change p probe + 0 = raise () probe
    linarith

end HirschJournal.Scheduler.Layout
