import HirschJournal.OneChord
import HirschJournal.FixedNormals

/-!
# Resource-window velocity lift

The §3 resource motion uses a grouped lift from `FixedNormals`. This file
checks the linear injection and both types of outer row equations. The
probe basis, its viable set of represented clients, and the statement
that each supported tight outer row has the specified expansion form are
inputs. The proof uses the manuscript's restricted kernel.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.FixedNormals

variable {C ι : Type*}

/-- Assign the requested velocity to every representative of a retained
client of the selected color. All other client-color pairs stay fixed. -/
def clientVelocity (color : C) (U : Set ι) (ε : ℝ) :
    (U → ℝ) →ₗ[ℝ] (C × ι → ℝ) := by
  classical
  exact LinearMap.pi fun group =>
    if group.1 = color then
      if h : group.2 ∈ U then ε • LinearMap.proj ⟨group.2, h⟩ else 0
    else 0

theorem clientVelocity_selected (color : C) (U : Set ι) (ε : ℝ)
    (z : U → ℝ) (i : U) :
    clientVelocity color U ε z (color, i.val) = ε * z i := by
  classical
  simp [clientVelocity, i.property, smul_eq_mul]

theorem clientVelocity_other (color : C) (U : Set ι) (ε : ℝ)
    (z : U → ℝ) (q : C × ι) (hq : q.1 ≠ color) :
    clientVelocity color U ε z q = 0 := by
  classical
  simp [clientVelocity, hq]

/-- §3, “Transferring the kernel bound.” The common kernel on the viable
client set embeds into the kernel of the tight supported outer rows.

Every retained client has a tight represented output at the probe.
A tight outer equation either uses ordinary rows or representatives of
other colors, or it uses a tight supported input row through its selected
resource representatives. The latter equation contains the factor
`ε⁻¹` from reading the resource entries. -/
theorem resource_kernel_le {R X A Y I : Type*} [Fintype R] [Fintype ι]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [Module.Finite ℝ Y]
    (normal : R → X →ₗ[ℝ] ℝ) (group : R → Option (C × ι)) (probeTight : Set R)
    (lift : (C × ι → ℝ) →ₗ[ℝ] X)
    (hlift : ∀ r ∈ probeTight, ∀ v, normal r (lift v) = (group r).elim 0 v)
    (color : C) (U : Set ι) [Fintype U] {ε : ℝ} (hε : 0 < ε)
    (represented : ∀ i : U, ∃ r ∈ probeTight, group r = some (color, i.val))
    (input : I → BlockingRow ι) (reading : Point ι)
    (outerNormal : A → Y →ₗ[ℝ] ℝ) (embed : X →ₗ[ℝ] Y) (hinjective : Function.Injective embed)
    (rows : ∀ a,
      (∃ weight : R → ℝ, (outerNormal a).comp embed = ∑ r, weight r • normal r ∧
        ∀ r, weight r ≠ 0 → r ∈ probeTight ∧
          (group r = none ∨ ∃ q, group r = some q ∧ q.1 ≠ color)) ∨
      (∃ i ∈ tightSupported input U reading, ∃ chosen : U → R,
        (outerNormal a).comp embed =
          ε⁻¹ • ∑ c : U, (input i).coefficients c.val • normal (chosen c) ∧
        ∀ c : U, (input i).coefficients c.val ≠ 0 →
          chosen c ∈ probeTight ∧ group (chosen c) = some (color, c.val))) :
    Module.finrank ℝ (restrictedKernel input U reading) ≤
      Module.finrank ℝ ↥(⨅ a, LinearMap.ker (outerNormal a)) := by
  classical
  let velocity := clientVelocity color U ε
  let delta := lift.comp velocity
  let move := embed.comp delta
  let inner := restrictedKernel input U reading
  let outer := ⨅ a, LinearMap.ker (outerNormal a)
  have hlive (r : R) (i : U) (hr : r ∈ probeTight)
      (hg : group r = some (color, i.val)) (z : U → ℝ) :
      normal r (delta z) = ε * z i := by
    change normal r (lift (velocity z)) = _
    rw [hlift r hr, hg]
    exact clientVelocity_selected color U ε z i
  have hquiet (r : R) (hr : r ∈ probeTight)
      (hg : group r = none ∨ ∃ q, group r = some q ∧ q.1 ≠ color) (z : U → ℝ) :
      normal r (delta z) = 0 := by
    change normal r (lift (velocity z)) = _
    rw [hlift r hr]
    rcases hg with hn | ⟨q, hq, hqColor⟩
    · rw [hn]
      rfl
    · rw [hq]
      exact clientVelocity_other color U ε z q hqColor
  have hmove (z : inner) : move z.val ∈ outer := by
    refine (Submodule.mem_iInf _).mpr fun a => LinearMap.mem_ker.mpr ?_
    change ((outerNormal a).comp embed) (delta z.val) = 0
    rcases rows a with ⟨weight, heq, hweight⟩ | ⟨i, hi, chosen, heq, hchosen⟩
    · rw [heq, LinearMap.sum_apply]
      apply Finset.sum_eq_zero
      intro r _
      by_cases hw : weight r = 0
      · simp [hw]
      · obtain ⟨hactive, hgroup⟩ := hweight r hw
        simp [hquiet r hactive hgroup z.val]
    · have hkernel : (input i).normalOn U z.val = 0 :=
        LinearMap.mem_ker.mp
          ((iInf_le (fun j : tightSupported input U reading => LinearMap.ker ((input j).normalOn U))
            ⟨i, hi⟩) z.property)
      have hsum : ∑ c : U, (input i).coefficients c.val * z.val c = 0 := by
        simpa [BlockingRow.normalOn, LinearMap.sum_apply, smul_eq_mul] using hkernel
      rw [heq]
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
      have hterm (c : U) : (input i).coefficients c.val * normal (chosen c) (delta z.val) =
          ε * ((input i).coefficients c.val * z.val c) := by
        by_cases hcoeff : (input i).coefficients c.val = 0
        · simp [hcoeff]
        · obtain ⟨hactive, hgroup⟩ := hchosen c hcoeff
          rw [hlive (chosen c) c hactive hgroup]
          ring
      simp_rw [hterm, ← Finset.mul_sum, hsum, mul_zero]
  let injection := (move.domRestrict inner).codRestrict outer hmove
  have hinj : Function.Injective injection := by
    intro x y hxy
    have hembed : embed (delta x.val) = embed (delta y.val) := congrArg Subtype.val hxy
    have heq := hinjective hembed
    apply Subtype.ext
    funext i
    obtain ⟨r, hr, hg⟩ := represented i
    have hz := congrArg (normal r) heq
    rw [hlive r i hr hg, hlive r i hr hg] at hz
    exact mul_left_cancel₀ hε.ne' hz
  exact LinearMap.finrank_le_finrank_of_injective hinj

end HirschJournal.FixedNormals
