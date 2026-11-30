import HirschJournal.OneChord
import Mathlib.Data.Fintype.Sum

/-!
# Joining two systems with the same physical time (§§2, 3, 6)

The clock-resource driver and the physical input have disjoint transverse
coordinates. A qualifying point of their union projects to a qualifying point
of either component. The same transverse motion is extended by zero to prove
the dimension bound. This is why the physical component can be installed once.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal

universe u

namespace Coordinate

variable {I J : Type u}

/-- Extend a transverse velocity by zero off an embedded coordinate set. -/
def extend (e : I ↪ J) : (I → ℝ) →ₗ[ℝ] (J → ℝ) := by
  classical
  exact {
    toFun := fun v j => if h : ∃ i, e i = j then v h.choose else 0
    map_add' := by intro a b; funext j; dsimp; split <;> simp
    map_smul' := by intro a b; funext j; dsimp; split <;> simp }

@[simp] theorem extend_at (e : I ↪ J) (v : I → ℝ) (i : I) : extend e v (e i) = v i := by
  classical
  simp [extend]

theorem extend_outside (e : I ↪ J) (v : I → ℝ) {j : J} (out : ¬ ∃ i, e i = j) :
    extend e v j = 0 := by classical simp [extend, out]

/-- The action of any row on a zero-extended velocity uses only its entries
on the embedded coordinates. -/
theorem sum_extend [Fintype I] [Fintype J] (e : I ↪ J) (b : J → ℝ) (v : I → ℝ) :
    ∑ j, b j * extend e v j = ∑ i, b (e i) * v i := by
  classical
  let inside := Finset.univ.image e
  calc
    _ = ∑ j ∈ inside, b j * extend e v j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ inside)
      intro j _ out
      have missing : ¬ ∃ i, e i = j := fun ⟨i, hi⟩ => out (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      simp [extend_outside e v missing]
    _ = _ := by simp [inside, Finset.sum_image e.injective.injOn]

end Coordinate

namespace BlockingRow

variable {I J : Type u}

/-- §§2, 3. Install the same row on one block of transverse coordinates. -/
def embed (r : BlockingRow I) (e : I ↪ J) : BlockingRow J where
  coefficients := Coordinate.extend e r.coefficients
  nonneg_coefficients j := by
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h
      simpa using r.nonneg_coefficients i
    · simp [Coordinate.extend_outside e _ h]
  exists_pos_coefficient := by
    obtain ⟨i,hi⟩ := r.exists_pos_coefficient
    exact ⟨e i,by simpa using hi⟩
  bound := r.bound

theorem slack_embed [Fintype I] [Fintype J] (r : BlockingRow I) (e : I ↪ J) (p : Point J) :
    (r.embed e).slack p = r.slack (p.1,p.2 ∘ e) := by
  simp only [slack_eq_sum, embed, Function.comp_apply]
  congr 1
  simpa only [mul_comm] using Coordinate.sum_extend e p.2 r.coefficients

end BlockingRow

namespace Request

variable {I J Γ : Type u}

/-- Rename every node in a request when its coordinate block is embedded. -/
def rename (e : I → J) : {h : ℕ} → Request I Γ h → Request J Γ h
  | 0, i => e i
  | _ + 1, (i, children) => (e i, fun g => (children g).map (rename e))

theorem serves_rename (e : I → J) (U : Set J) : {h : ℕ} → (req : Request I Γ h) →
    (rename e req).Serves U ↔ req.Serves (e ⁻¹' U)
  | 0, _ => Iff.rfl
  | _ + 1, (i, children) => by
    change (e i ∈ U ∨ ∃ g, ∀ child ∈ (children g).map (rename e), child.Serves U) ↔ _
    constructor
    · rintro (hit | ⟨g, all⟩)
      · exact Or.inl hit
      · exact Or.inr ⟨g, fun child member => (serves_rename e U child).mp
          (all _ (List.mem_map_of_mem member))⟩
    · rintro (hit | ⟨g, all⟩)
      · exact Or.inl hit
      · refine Or.inr ⟨g, fun mapped mem => ?_⟩
        obtain ⟨child,member,rfl⟩ := List.mem_map.mp mem
        exact (serves_rename e U child).mpr (all _ member)

end Request

/-- §3. The qualifying projection argument applies to each disjoint component.
Every other installed row has zero coefficients on this component. -/
theorem qualifies_projection {allowance : ℕ} {I J Γ : Type u} {R S : Type*} [Fintype I] [Fintype J]
    (e : I ↪ J) {h : ℕ} {roots : List (Request I Γ h)} {outerRoots : List (Request J Γ h)}
    (inRoots : ∀ r ∈ roots, Request.rename e r ∈ outerRoots)
    (rows : R → BlockingRow I) (outerRows : S → BlockingRow J)
    (installed : ∀ r, ∃ s, outerRows s = (rows r).embed e)
    (separate : ∀ s, (∃ r, outerRows s = (rows r).embed e) ∨
      ∀ i, (outerRows s).coefficients (e i) = 0) {p : Point J}
    (qual : QualifiesAt allowance outerRoots outerRows p) : QualifiesAt allowance roots rows (p.1,p.2 ∘ e) := by
  classical
  obtain ⟨U, finiteU, feasible, viable, dim⟩ := qual
  let _ := finiteU
  let T := e ⁻¹' U
  let emb : T ↪ U := ⟨fun i => ⟨e i.val,i.property⟩, fun x y eq =>
    Subtype.ext (e.injective (congrArg Subtype.val eq))⟩
  have mapKernel {z : T → ℝ} (hz : z ∈ restrictedKernel rows T (p.1,p.2 ∘ e)) :
      Coordinate.extend emb z ∈ restrictedKernel outerRows U p := by
    rw [restrictedKernel, Submodule.mem_iInf] at hz ⊢
    intro s
    obtain ⟨s, support, active⟩ := s
    change (outerRows s).normalOn U (Coordinate.extend emb z) = 0
    simp only [BlockingRow.normalOn, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    rw [Coordinate.sum_extend]
    change ∑ i : T, (outerRows s).coefficients (e i.val) * z i = 0
    obtain ⟨r, equal⟩ | zero := separate s
    · have tight : r ∈ tightSupported rows T (p.1,p.2 ∘ e) := by
        refine ⟨fun i hi => support (e i) ?_, ?_⟩
        · simpa [equal,BlockingRow.embed] using hi
        · rwa [equal, BlockingRow.slack_embed] at active
      have vanishes := hz ⟨r,tight⟩
      change (rows r).normalOn T z = 0 at vanishes
      simpa [equal, BlockingRow.embed, BlockingRow.normalOn, LinearMap.sum_apply] using vanishes
    · simp [zero]
  let lift := ((Coordinate.extend emb).domRestrict
    (restrictedKernel rows T (p.1,p.2 ∘ e))).codRestrict (restrictedKernel outerRows U p)
    (fun z => mapKernel z.property)
  have inj : Function.Injective lift := by
    intro x y equal
    apply Subtype.ext
    funext i
    have val := congrFun (congrArg Subtype.val equal) (emb i)
    change Coordinate.extend emb x.val (emb i) = Coordinate.extend emb y.val (emb i) at val
    simpa using val
  refine ⟨T,inferInstance,fun r => ?_, fun req member => ?_, ?_⟩
  · obtain ⟨s,equal⟩ := installed r
    simpa only [equal, BlockingRow.slack_embed] using feasible s
  · exact (Request.serves_rename e U req).mp (viable _ (inRoots _ member))
  · exact (LinearMap.finrank_le_finrank_of_injective (f := lift) inj).trans dim

end HirschJournal
