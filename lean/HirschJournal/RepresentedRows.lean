import HirschJournal.CompleteResource

/-!
# Projection to the represented clients (§3)

Rows whose entire support is represented descend to the projected coordinates.
Their weights and slacks are exactly preserved. At a retained set of represented
clients, restriction of a full velocity to its represented coordinates
embeds the full tight-row kernel into the projected one.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.BlockingRow

variable {I J : Type} (r : BlockingRow I) (e : J ↪ I)

/-- A row in the projection is precisely an original row whose entire positive
support occurs among the represented clients. -/
def onRepresented (supported : r.SupportedOn (range e)) : BlockingRow J where
  coefficients i := r.coefficients (e i)
  nonneg_coefficients _ := r.nonneg_coefficients _
  exists_pos_coefficient := by
    obtain ⟨i,hi⟩ := r.exists_pos_coefficient
    obtain ⟨j,hj⟩ := supported i hi
    exact ⟨j,hj ▸ hi⟩
  bound := r.bound

theorem reinstall (supp : r.SupportedOn (range e)) : ((r.onRepresented e supp).embed e) = r := by
  classical
  have coeff : Coordinate.extend e (fun j => r.coefficients (e j)) = r.coefficients := by
    funext i
    by_cases inside : i ∈ range e
    · obtain ⟨j,rfl⟩ := inside
      simp
    · rw [Coordinate.extend_outside e _ inside]
      exact le_antisymm (r.nonneg_coefficients i) (le_of_not_gt fun hi => inside (supp i hi))
  cases r
  simp only [embed,onRepresented,BlockingRow.mk.injEq,and_true]
  exact coeff

variable [Fintype I] [Fintype J]

theorem onRepresented_slack (supp : r.SupportedOn (range e)) (p : Point I) :
    (r.onRepresented e supp).slack (p.1,p.2 ∘ e) = r.slack p := by
  rw [← slack_embed (r.onRepresented e supp) e p,r.reinstall e supp]

theorem onRepresented_weight (supp : r.SupportedOn (range e)) :
    (r.onRepresented e supp).totalWeight = r.totalWeight := by
  have eq := congrArg (fun b : BlockingRow I => b.coefficients) (r.reinstall e supp)
  change Coordinate.extend e (fun j => r.coefficients (e j)) = r.coefficients at eq
  have sums := Coordinate.sum_extend e (fun _ => (1 : ℝ)) (fun j => r.coefficients (e j))
  simp only [one_mul,eq] at sums
  exact sums.symm

end HirschJournal.BlockingRow

namespace HirschJournal

private def imageEquiv {I J : Type} (e : J ↪ I) (U : Set J) : U ≃ e '' U :=
  Equiv.ofBijective (fun j => (⟨e j.val,j.val,j.property,rfl⟩ : e '' U)) (by
    constructor
    · intro a b h
      exact Subtype.ext (e.injective (congrArg Subtype.val h))
    · rintro ⟨i,j,mem,eq⟩
      exact ⟨⟨j,mem⟩,Subtype.ext eq⟩)

/-- §3. The full resource has the same retained coordinates after identifying
each represented client with its original coordinate. Every tight equation of
the projected system is the corresponding original tight equation. -/
theorem kernel_on_represented {I J R : Type} [Fintype I] [Fintype J]
    (e : J ↪ I) (rows : R → BlockingRow I) (U : Set J) [Fintype U] [Fintype (e '' U)]
    (p : Point I) :
    Module.finrank ℝ (restrictedKernel rows (e '' U) p) ≤
      Module.finrank ℝ (restrictedKernel (fun r : {r // (rows r).SupportedOn (range e)} =>
        (rows r.val).onRepresented e r.property) U (p.1,p.2 ∘ e)) := by
  let idx := imageEquiv e U
  let pull : (e '' U → ℝ) →ₗ[ℝ] (U → ℝ) :=
    { toFun := fun v i => v (idx i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have inj : Function.Injective pull := by
    intro v w eq
    funext i
    obtain ⟨j,rfl⟩ := idx.surjective i
    exact congrFun eq j
  let project (r : {r // (rows r).SupportedOn (range e)}) := (rows r.val).onRepresented e r.property
  have maps (v) (hv : v ∈ restrictedKernel rows (e '' U) p) :
      pull v ∈ restrictedKernel project U (p.1,p.2 ∘ e) := by
    rw [restrictedKernel,Submodule.mem_iInf] at hv ⊢
    rintro ⟨r,supp,tight⟩
    have actual : r.val ∈ tightSupported rows (e '' U) p := by
      refine ⟨?_,((rows r.val).onRepresented_slack e r.property p).symm.trans tight⟩
      intro i hi
      obtain ⟨j,rfl⟩ := r.property i hi
      exact ⟨j,supp j hi,rfl⟩
    have eq := hv ⟨r,actual⟩
    change (rows r.val).normalOn (e '' U) v = 0 at eq
    change (project r).normalOn U (pull v) = 0
    rw [← eq]
    simp only [BlockingRow.normalOn,LinearMap.sum_apply,LinearMap.proj_apply,
      LinearMap.smul_apply,smul_eq_mul]
    exact Fintype.sum_equiv idx _ _ (fun _ => rfl)
  let lift := (pull.domRestrict (restrictedKernel rows (e '' U) p)).codRestrict
    (restrictedKernel project U (p.1,p.2 ∘ e)) (fun v => maps v.val v.property)
  exact LinearMap.finrank_le_finrank_of_injective (f := lift)
    fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))

end HirschJournal
