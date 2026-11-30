import HirschJournal.ChildDescent

/-!
# The positive-height vertex alternative with its actual children

From the prescribed numerical states and physical parent rows, a retained
positive-height module either gives a tight direct output or gives every
child at one selected label its raised vertex and inherited floor identities.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.ParentSlice

variable {L C A T S Site Bundle : Type} [Fintype L]
variable (parent : ParentSlice L C T S) (child : A → ChildSlice C) (attached : A → L)
variable (raise : Classes (L := L) child → C → ℝ)

local notation "M" => parent.install child attached raise

/-- The local geometric invariant of §4.5 propagates to every attached
subtree at the selected label. -/
theorem node_vertex_alternative
    {states : Set (L → ℝ)} (finite : states.Finite) (nonempty : states.Nonempty)
    (entries : ∀ s ∈ states, ∀ i, s i = 0 ∨ 1 ≤ s i)
    (signalRows : Set.range parent.signalWeight = (Signal.testBody states).extremePoints ℝ)
    (level : 0 < parent.signalLevel) (baseline : 0 ≤ parent.baseline)
    (eps : 0 < parent.ε) (lam : 0 < parent.lambda) (lamSmall : parent.lambda < parent.δ / 4)
    (δ : 0 < parent.δ) (shift : 0 ≤ parent.childShift) (Kpos : 0 < parent.K₀)
    (μscale : 3 * (M).mu ≤ 1/2) (ηscale : (M).eta ≤ 1/2)
    (Gscale : parent.ε * parent.lambda + (M).eta ≤ 1/4)
    (etaMu : (M).eta ≤ (M).mu)
    (basisScale : (M).BasisScale finite nonempty entries level baseline)
    (prices : ModuleData.PriceScheme (M) states Site Bundle)
    (raises : ∀ k c, 0 ≤ raise k c ∧ raise k c ≤ (M).eta)
    (pairGaps : ∀ a, (child a).PairGap (16 * parent.δ))
    {U : Set (Coord L C (ChildCoords child))} {point : Space L C (ChildCoords child)}
    (feasible : (M).Feasible U point) (vertex : (M).NoMotion U point)
    (keepW : ∀ i, wCoord i ∈ U) (keepP : ∀ i, pCoord i ∈ U)
    (keepF : ∀ i, fCoord i parent.color ∈ U) (keepG : ∀ i, gCoord i parent.color ∈ U) :
    (∃ i, (M).Tight U point (.fFloor i parent.color) ∨
      (M).Tight U point (.gFloor i parent.color)) ∨
    ∃ label, 0 < (M).theta point label ∧ (M).theta point label ≤ parent.δ ∧
      ∀ a, attached a = label →
        let Uchild := keepSet child U a
        let pchild := childPoint child point a
        let aChild (k : (child a).Class) (c : C) :=
          (M).theta point label + raise (.inr ⟨a,k⟩) c / parent.ε
        (∀ k c, 0 < aChild k c ∧ aChild k c ≤ 2 * parent.δ) ∧
        (child a).RaisedFeasible Uchild pchild aChild ∧
        (child a).RaisedNoMotion Uchild pchild aChild ∧
        ∀ k c, Supported Uchild ((child a).output k c) →
          ((child a).output k c pchild + (child a).offset k c = aChild k c ↔
            (M).Tight U point (.yFloor ⟨a,k⟩ c)) := by
  rcases (M).local_vertex_alternative finite nonempty entries signalRows level baseline
    eps lam δ shift Kpos μscale ηscale Gscale etaMu basisScale prices feasible vertex
    keepW keepP keepF keepG (fun i c => raises (.inl (i,false)) c)
    (fun i c => raises (.inl (i,true)) c) (fun k c => (raises (.inr k) c).2)
    (parent.installed_child_positive child attached raise)
    (parent.installed_child_floor child attached raise)
    with immediate | ⟨label, _, pos, upper⟩
  · exact Or.inl immediate
  · refine Or.inr ⟨label,pos,upper,fun a ha => ?_⟩
    subst label
    exact parent.descends_to_child child attached raise feasible vertex a (keepW _) (keepP _)
      eps lam lamSmall δ (fun k c => raises (.inr k) c) (pairGaps a) pos upper

end HirschJournal.Scheduler.ParentSlice
