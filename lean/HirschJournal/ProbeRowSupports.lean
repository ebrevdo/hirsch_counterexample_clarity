import HirschJournal.RowOwnership
import HirschJournal.NativeRepresentative

/-!
# Support under the declared physical chart

Injective coordinate names preserve exactly which rows belong to a
restriction. This is the bridge from the installed affine rows to the
native geometric invariant used at a probe.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler

variable {I J : Type} [Fintype I] [Fintype J]

/-- Renaming a linear row by an embedding preserves the complete support
test, in both directions. -/
theorem supported_reading_iff (f : (J → ℝ) →ₗ[ℝ] ℝ) (e : J ↪ I) {U : Set I}
    (nonneg : ∀ v, 0 ≤ v → 0 ≤ f v) :
    Localization.supports (coefficient (f.comp
      (LinearMap.pi fun j => LinearMap.proj (e j)))) U ↔ Supported (e ⁻¹' U) f := by
  let g : (I → ℝ) →ₗ[ℝ] ℝ := f.comp (LinearMap.pi fun j => LinearMap.proj (e j))
  constructor
  · intro h d hd
    let d' := Coordinate.extend e d
    have hzero : Set.EqOn d' 0 U := by
      intro i hi
      by_cases he : ∃ j, e j = i
      · obtain ⟨j,rfl⟩ := he
        change Coordinate.extend e d (e j) = 0
        rw [Coordinate.extend_at]
        exact hd j hi
      · exact Coordinate.extend_outside e d he
    have hn i : 0 ≤ coefficient g i := coefficient_nonnegative g
      (fun v hv => nonneg (v ∘ e) (fun j => hv (e j))) i
    have he := Localization.evaluate_congr_on_support hn h hzero
    rw [evaluate_coefficient, evaluate_coefficient, map_zero] at he
    change f (d' ∘ e) = 0 at he
    have heq : d' ∘ e = d := funext (Coordinate.extend_at e d)
    rwa [heq] at he
  · intro h
    apply Layout.supported_of_affine_reading g f e 0 0 _ h
    intro v
    change f (v ∘ e) = f (v ∘ e - 0) + 0
    rw [sub_zero, add_zero]

namespace Layout

variable {Client L C Alpha T S : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype S]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C Alpha → LevelSlice L C T S)

/-- A native subtree row is supported exactly when its installed actual
declared-coordinate normal is supported. -/
theorem physicalNormal_retained_iff (distinct : (ms.map Prod.fst).Nodup)
    {height : ℕ} {m : ModulePlacement Client L C Alpha} (hm : m ∈ ms)
    (hh : m.2.height = height) (r : (nativeSlice fallback ms time slope probes load height m).Row)
    (U : Set (Declared (entries ms))) :
    Localization.supports (coefficient (physicalNormal fallback ms time slope probes load hm hh r)) U ↔
      Supported ((declaredNames fallback ms time slope probes load hm hh) ⁻¹' U)
        ((nativeSlice fallback ms time slope probes load height m).normal r) :=
  supported_reading_iff _ (declaredEmbedding fallback ms time slope probes load distinct hm hh)
    ((nativeSlice fallback ms time slope probes load height m).ordinaryPositive r)

end Layout

end HirschJournal.Scheduler
