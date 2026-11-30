import HirschJournal.ModuleParameterScale
import HirschJournal.PositiveProbe

/-!
# The numerical states as actual vertex-alternative data (§§4–5)

The module uses the exact coefficient vertices of the numerical
samples and the normalized star tests assigned to that site.
-/

noncomputable section

namespace HirschJournal.Scheduler.Numerics.ProbeData

open NativeStates

variable {Site Index C A : Type} [Fintype Site] [Fintype Index]
variable {r alphabet : ℕ} {code : SiteCode Site r alphabet}
variable (p : ProbeData (Index := Index) code C)
variable (child : A → ChildSlice C) (attached : A → Label Index r alphabet)
variable (raise : ParentSlice.Classes (L := Label Index r alphabet) child → C → ℝ) {ε : ℝ}

/-- The actual installed child module meets all numerical hypotheses
of the probe vertex alternative for every scale below its threshold. -/
def positive_parameters_with {S : Type} (signal : S → SignalTests p.samples)
    (surjective : Function.Surjective signal) (scale : p.ScaleConditionsWith signal child attached raise ε) :
    PositiveParameters (Site := Site) (Bundle := Site × Index)
      ((p.parentWith signal ε).install child attached raise) where
  states := ↑p.samples
  finite := p.samples.finite_toSet
  nonempty := by simpa using p.nonempty
  entries := by simpa using p.separated
  signalRows := by
    change Set.range (Subtype.val ∘ signal) = _
    ext c
    constructor
    · rintro ⟨s,rfl⟩
      exact (signal s).property
    · intro hc
      obtain ⟨s,he⟩ := surjective ⟨c,hc⟩
      exact ⟨s,congrArg Subtype.val he⟩
  level := p.levelPos
  baseline := p.baselineNonneg
  eps := scale.positive
  lam := p.lambdaPos
  lamSmall := p.lambdaSmall
  δ := p.δpos
  shift := p.shiftNonneg
  Kpos := p.Kpos
  μscale := scale.mu
  ηscale := scale.eta
  Gscale := scale.link
  etaMu := scale.etaMu
  basisScale := scale.basis
  prices := p.installedPricesWith signal child attached raise scale.tests

/-- Use the exact indexing by the coefficient vertices. -/
def positive_parameters (scale : p.ScaleConditions child attached raise ε) :
    PositiveParameters (Site := Site) (Bundle := Site × Index) ((p.parent ε).install child attached raise) :=
  p.positive_parameters_with child attached raise id Function.surjective_id scale

end HirschJournal.Scheduler.Numerics.ProbeData
