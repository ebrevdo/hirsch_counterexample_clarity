import HirschJournal.ProductFaces
import HirschJournal.PrescribedSizes

/-!
# Relabelling coordinates in Appendix B

Joining two lists of coordinates realizes a Cartesian product in standard
coordinate space. Invertible linear changes preserve face dimensions, facet
counts and the allowed steps of a walk.
-/

noncomputable section

namespace HirschJournal.PrescribedSizes

open Set Module HirschNative

namespace CoordinateImage

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗ[ℝ] Y)

theorem extreme {P F : Set X} (hf : IsExtreme ℝ P F) : IsExtreme ℝ (e '' P) (e '' F) := by
  refine ⟨image_mono hf.subset, ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ ⟨a,b,ha,hb,hab,eq⟩
  apply mem_image_of_mem e
  apply hf.left_mem_of_mem_openSegment hx hy hz
  exact ⟨a,b,ha,hb,hab,e.injective (by simpa using eq)⟩

theorem dimension (F : Set X) :
    finrank ℝ (vectorSpan ℝ (e '' F)) = finrank ℝ (vectorSpan ℝ F) := by
  change finrank ℝ (vectorSpan ℝ (e.toLinearMap.toAffineMap '' F)) = _
  rw [← AffineMap.map_vectorSpan]
  exact e.finrank_map_eq _

theorem facet {F P : Set X} (hf : F ∈ Halfspaces.geometricFacets P) :
    e '' F ∈ Halfspaces.geometricFacets (e '' P) :=
  ⟨hf.1.image e,hf.2.1.linear_image e.toLinearMap,extreme e hf.2.2.1,by
    rw [dimension,dimension]; exact hf.2.2.2⟩

theorem facets (P : Set X) :
    Halfspaces.geometricFacets (e '' P) = (fun F => e '' F) '' Halfspaces.geometricFacets P := by
  ext F
  constructor
  · intro hf
    have h := facet e.symm hf
    exact ⟨e.symm '' F,by simpa [Set.image_image] using h,by simp [Set.image_image]⟩
  · rintro ⟨G,hg,rfl⟩
    exact facet e hg

theorem facet_count (P : Set X) :
    (Halfspaces.geometricFacets (e '' P)).ncard = (Halfspaces.geometricFacets P).ncard := by
  rw [facets,Set.ncard_image_of_injective _ e.injective.image_injective]

theorem incident_count (P : Set X) (p : X) :
    {F ∈ Halfspaces.geometricFacets (e '' P) | e p ∈ F}.ncard =
      {F ∈ Halfspaces.geometricFacets P | p ∈ F}.ncard := by
  have sets : {F ∈ Halfspaces.geometricFacets (e '' P) | e p ∈ F} =
      (fun F => e '' F) '' {F ∈ Halfspaces.geometricFacets P | p ∈ F} := by
    rw [facets]
    ext F
    constructor
    · rintro ⟨⟨G,hg,rfl⟩,hp⟩
      exact ⟨G,⟨hg,e.injective.mem_set_image.mp hp⟩,rfl⟩
    · rintro ⟨G,⟨hg,hp⟩,rfl⟩
      exact ⟨⟨G,hg,rfl⟩,mem_image_of_mem _ hp⟩
  rw [sets,Set.ncard_image_of_injective _ e.injective.image_injective]

/-- Express the same halfspaces in new coordinates. -/
def rows {R : Type} (A : Halfspaces X R) : Halfspaces Y R where
  normal i := (A.normal i).comp e.symm.toLinearMap
  bound := A.bound

theorem rows_body {R : Type} (A : Halfspaces X R) : (rows e A).body = e '' A.body := by
  ext y
  exact ⟨fun h => ⟨e.symm y,h,e.apply_symm_apply _⟩,fun ⟨x,hx,h⟩ => by
    subst y; simpa [rows,Halfspaces.body] using hx⟩

/-- Projecting or transporting a walk can collapse consecutive vertices.
Deleting repetitions gives a walk of at most the original length. -/
theorem walk_le {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} (f : α → β)
    (step : ∀ ⦃u v⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)) {u v}
    (w : G.Walk u v) : ∃ p : H.Walk (f u) (f v), p.length ≤ w.length := by
  induction w with
  | nil => exact ⟨.nil,Nat.le_refl 0⟩
  | cons edge _ ih =>
    obtain ⟨p,hp⟩ := ih
    rcases step edge with same | next
    · exact ⟨p.copy same.symm rfl,by simpa using hp.trans (Nat.le_succ _)⟩
    · exact ⟨.cons next p,by simpa using Nat.succ_le_succ hp⟩

end CoordinateImage
end HirschJournal.PrescribedSizes
