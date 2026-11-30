import HirschJournal.ProbeTraversal

/-!
# The complete positive-height attachment step

This instantiates the checked local vertex proof with the actual module
of the request hierarchy, then transports every attached child's
new raised vertex and physical output witness.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler

/-- Numerical parameters of one native positive-height slice. Each
field is a scalar choice or an established numerical-state conclusion. -/
structure PositiveParameters {L C D K T S B Site Bundle : Type} [Fintype L]
    (data : ModuleData L C D K T S B) where
  states : Set (L → ℝ)
  finite : states.Finite
  nonempty : states.Nonempty
  entries : ∀ s ∈ states, ∀ i, s i = 0 ∨ 1 ≤ s i
  signalRows : Set.range data.signalWeight = (Signal.testBody states).extremePoints ℝ
  level : 0 < data.signalLevel
  baseline : 0 ≤ data.baseline
  eps : 0 < data.ε
  lam : 0 < data.lambda
  lamSmall : data.lambda < data.δ / 4
  δ : 0 < data.δ
  shift : 0 ≤ data.childShift
  Kpos : 0 < data.K₀
  μscale : 3 * data.mu ≤ 1/2
  ηscale : data.eta ≤ 1/2
  Gscale : data.ε * data.lambda + data.eta ≤ 1/4
  etaMu : data.eta ≤ data.mu
  basisScale : data.BasisScale finite nonempty entries level baseline
  prices : ModuleData.PriceScheme data states Site Bundle

namespace Layout

variable {Client L C Alpha T S Site Bundle : Type} [DecidableEq Client]
variable [Fintype L] [Fintype C] [Fintype T] [Fintype S]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C Alpha → LevelSlice L C T S)
variable (U : Set (Declared (entries ms))) (point : Declared (entries ms) → ℝ)
variable (probe : C) (tight : Set Client)

local notation "Native" => nativeSlice fallback ms time slope probes load
local notation "Names" => declaredNames fallback ms time slope probes load
local notation "Route" => classRoute fallback ms time slope probes load

abbrev kids (m : ModulePlacement Client L C Alpha) (height : ℕ) :=
  Fin (children ms m.1 height).length

def childAt (m : ModulePlacement Client L C Alpha) (height : ℕ) (j : kids ms m height) :=
  (children ms m.1 height).get j

def childLabel (m : ModulePlacement Client L C Alpha) (height : ℕ) (j : kids ms m height) : L :=
  ((childAt ms m height j).2.parent.map Prod.snd).getD fallback

abbrev childSlice (m : ModulePlacement Client L C Alpha) (height : ℕ) (j : kids ms m height) :=
  (Native) height (childAt ms m height j)

omit [Fintype L] [Fintype C] in
theorem child_at_mem (m : ModulePlacement Client L C Alpha) (height : ℕ) (j : kids ms m height) :
    childAt ms m height j ∈ ms :=
  (mem_children_iff.mp (List.get_mem (children ms m.1 height) j)).1

omit [Fintype L] [Fintype C] in
theorem child_at_height (m : ModulePlacement Client L C Alpha) (height : ℕ) (j : kids ms m height) :
    (childAt ms m height j).2.height = height :=
  (mem_children_iff.mp (List.get_mem (children ms m.1 height) j)).2.1

abbrev nodeData (m : ModulePlacement Client L C Alpha) (height : ℕ)
    (raise : ((Native) (height+1) m).Class → C → ℝ) :=
  (load m).data.install (childSlice fallback ms time slope probes load m height)
    (childLabel fallback ms m height) raise

/-- Every child at the selected label inherits an actual live witness. -/
theorem positive_live_step {height : ℕ}
    {m : ModulePlacement Client L C Alpha}
    (hm : m ∈ ms) (hh : m.2.height = height+1)
    (probeColor : (load m).data.color = probe)
    (numbers : ∀ raise, PositiveParameters (Site := Site) (Bundle := Bundle)
      (nodeData fallback ms time slope probes load m height raise))
    (pairs : ∀ j : kids ms m height, (childSlice fallback ms time slope probes load m height j).PairGap
      (16 * (load m).data.δ))
    (allowance : ModulePlacement Client L C Alpha → ℝ)
    (childAllowed : ∀ j : kids ms m height, 2 * (load m).data.δ ≤ allowance (childAt ms m height j))
    (presentC : CommonPresent (declaredIn (entries ms) '' U) m.2 m.1)
    (presentP : ColorPresent (declaredIn (entries ms) '' U) m.2 m.1 probe)
    (current : Live fallback ms time slope probes load U point probe tight (height+1) m hm hh
      ((load m).data.ε * (load m).data.lambda / 4)) :
    m.1 ∈ tight ∨ ∃ label, ∀ j : kids ms m height, childLabel fallback ms m height j = label →
      Live fallback ms time slope probes load U point probe tight height (childAt ms m height j)
        (child_at_mem ms m height j) (child_at_height ms m height j) (allowance (childAt ms m height j)) := by
  obtain ⟨raise,ranges,hfeas,hvertex,exhibit⟩ := current
  let P := (load m).data
  let child := childSlice fallback ms time slope probes load m height
  let attached := childLabel fallback ms m height
  let data := nodeData fallback ms time slope probes load m height raise
  let nums := numbers raise
  let keep : Set ((Native) (height+1) m).Coord := ((Names) hm hh) ⁻¹' U
  let y : ((Native) (height+1) m).Coord → ℝ := point ∘ (Names) hm hh
  have hmodel : data.Feasible keep y ∧ data.NoMotion keep y :=
    P.raised_child_model child attached raise (load m).epsNonnegative
      (load m).priceNonnegative (load m).signalNonnegative (fun k c => (ranges k c).1)
      hfeas hvertex
  have hkeep (v : ((Native) (height+1) m).Coord)
      (h : (declaredIn (entries ms)) ((Names) hm hh v) ∈ declaredIn (entries ms) '' U) :
      v ∈ keep := by
    obtain ⟨v',hv',he⟩ := h
    have heq := (declaredIn (entries ms)).injective he
    change (Names) hm hh v ∈ U
    rwa [← heq]
  have hhpos : 0 < m.2.height := by omega
  have Wkeep (i : L) : wCoord i ∈ keep := hkeep _ (presentC i false hhpos)
  have Pkeep (i : L) : pCoord i ∈ keep := hkeep _ (presentC i true hhpos)
  have Fkeep (i : L) : fCoord i (load m).data.color ∈ keep := by
    rw [probeColor]
    apply hkeep
    change (m.1, Slot.color i false probe) ∈ declaredIn (entries ms) '' U
    simpa [Placement.colorSlot, hh] using presentP i false
  have Gkeep (i : L) : gCoord i (load m).data.color ∈ keep := by
    rw [probeColor]
    apply hkeep
    change (m.1, Slot.color i true probe) ∈ declaredIn (entries ms) '' U
    simpa [Placement.colorSlot, hh] using presentP i true
  rcases P.node_vertex_alternative child attached raise nums.finite nums.nonempty nums.entries
    nums.signalRows nums.level nums.baseline nums.eps nums.lam nums.lamSmall nums.δ nums.shift
    nums.Kpos nums.μscale nums.ηscale nums.Gscale nums.etaMu nums.basisScale nums.prices ranges pairs
    hmodel.1 hmodel.2 Wkeep Pkeep Fkeep Gkeep with ⟨i, hF | hG⟩ | ⟨label,hθ,hup,allChildren⟩
  · left
    rw [probeColor] at hF
    apply exhibit (.inl (i,false)) hF.1
    change F i probe y + 0 = raise (.inl (i,false)) probe
    exact (add_zero _).trans hF.2
  · left
    rw [probeColor] at hG
    apply exhibit (.inl (i,true)) hG.1
    change G i probe y + 0 = raise (.inl (i,true)) probe
    exact (add_zero _).trans hG.2
  · right
    refine ⟨label, fun j hj => ?_⟩
    obtain ⟨bounds,feasible,vertex,transfer⟩ := allChildren j hj
    let aChild (k : (child j).Class) (c : C) :=
      data.theta y label + raise (.inr ⟨j,k⟩) c / P.ε
    apply inherited_live (fallback := fallback) (j := j)
      (child_at_mem ms m height j) (child_at_height ms m height j) raise exhibit
      (allowance (childAt ms m height j)) aChild
      (fun k c => ⟨(bounds k c).1.le, (bounds k c).2.trans (childAllowed j)⟩)
    · exact feasible
    · exact vertex
    · intro k hs he
      have h := (transfer k probe hs).mp he
      refine ⟨h.1, ?_⟩
      change data.propagated ⟨j,k⟩ probe y + data.yOffset ⟨j,k⟩ probe = raise (.inr ⟨j,k⟩) probe
      have eq : data.propagated ⟨j,k⟩ probe y =
        raise (.inr ⟨j,k⟩) probe - data.yOffset ⟨j,k⟩ probe := h.2
      linarith

end Layout

end HirschJournal.Scheduler
