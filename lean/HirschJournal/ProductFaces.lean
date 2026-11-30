import HirschJournal.Cap

/-!
# Product faces in Appendix B

The two opposite corners of a rectangle have the same midpoint as the other
pair. This proves that an extreme convex subset of a product is a product of
faces, and controls the dimension of a projected face move.
-/

noncomputable section

namespace HirschJournal.ProductFaces

open Set Module HirschNative

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {P : Set X} {Q : Set Y} {F : Set (X × Y)}

/-- Appendix B, product padding. Extremality forces the two other
corners of any rectangle whose opposite corners are in the face. -/
theorem face_eq_prod (cv : Convex ℝ F) (face : IsExtreme ℝ (P ×ˢ Q) F) :
    F = (Prod.fst '' F) ×ˢ (Prod.snd '' F) := by
  apply subset_fst_image_prod_snd_image.antisymm
  rintro ⟨_,_⟩ ⟨⟨⟨x,v⟩,h₁,rfl⟩,⟨⟨u,y⟩,h₂,rfl⟩⟩
  have p := face.subset h₁
  have q := face.subset h₂
  let c := (1/2:ℝ) • (x,v) + (1/2:ℝ) • (u,y)
  have inF : c ∈ F := cv h₁ h₂ (by norm_num) (by norm_num) (by norm_num)
  apply face.left_mem_of_mem_openSegment (mk_mem_prod p.1 q.2) (mk_mem_prod q.1 p.2) inF
  refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
  dsimp [c]
  exact Prod.ext rfl (add_comm ..)

/-- The first projection of a face is extreme in its factor. -/
theorem extreme_fst (face : IsExtreme ℝ (P ×ˢ Q) F) : IsExtreme ℝ P (Prod.fst '' F) := by
  constructor
  · rintro x ⟨p,hp,rfl⟩
    exact (face.subset hp).1
  · rintro x hx u hu _ ⟨⟨z,y⟩,hz,rfl⟩ seg
    have hy := (face.subset hz).2
    have pair : (z,y) ∈ openSegment ℝ (x,y) (u,y) := by
      rw [← Prod.image_mk_openSegment_left]
      exact mem_image_of_mem _ seg
    exact ⟨(x,y),face.left_mem_of_mem_openSegment (mk_mem_prod hx hy) (mk_mem_prod hu hy) hz pair,rfl⟩

/-- Products add the affine dimensions of nonempty faces. -/
theorem dimension_add [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] (p : P.Nonempty) (q : Q.Nonempty) :
    finrank ℝ (vectorSpan ℝ (P ×ˢ Q)) = finrank ℝ (vectorSpan ℝ P) + finrank ℝ (vectorSpan ℝ Q) := by
  rw [vectorSpan_prod_eq p q, ((vectorSpan ℝ P).prodEquiv (vectorSpan ℝ Q)).finrank_eq,
    Module.finrank_prod]

/-- Appendix B, projecting an allowed face move. The first coordinates
of all its vertices lie on one face whose dimension is at most the original. -/
theorem projected_face [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (cv : Convex ℝ F) (face : IsExtreme ℝ (P ×ˢ Q) F) (nonempty : F.Nonempty) :
    Convex ℝ (Prod.fst '' F) ∧ IsExtreme ℝ P (Prod.fst '' F) ∧
      finrank ℝ (vectorSpan ℝ (Prod.fst '' F)) ≤ finrank ℝ (vectorSpan ℝ F) := by
  refine ⟨cv.linear_image (LinearMap.fst ℝ X Y), extreme_fst face, ?_⟩
  have dims := dimension_add (nonempty.image Prod.fst) (nonempty.image Prod.snd)
  rw [← face_eq_prod cv face] at dims
  omega

/-- A product of two extreme faces is extreme in the product. -/
theorem extreme_prod {A : Set X} {B : Set Y} (a : IsExtreme ℝ P A) (b : IsExtreme ℝ Q B) :
    IsExtreme ℝ (P ×ˢ Q) (A ×ˢ B) := by
  refine ⟨prod_mono a.subset b.subset, ?_⟩
  rintro p hp q hq z hz ⟨u,v,hu,hv,h,e⟩
  exact ⟨a.left_mem_of_mem_openSegment hp.1 hq.1 hz.1 ⟨u,v,hu,hv,h,congrArg Prod.fst e⟩,
    b.left_mem_of_mem_openSegment hp.2 hq.2 hz.2 ⟨u,v,hu,hv,h,congrArg Prod.snd e⟩⟩

variable {I J : Type}

/-- The product is defined by the rows of the two factors, acting on the
corresponding coordinate. -/
def rows (A : Halfspaces X I) (B : Halfspaces Y J) : Halfspaces (X × Y) (I ⊕ J) where
  normal := Sum.elim (fun i => (A.normal i).comp (LinearMap.fst ℝ X Y))
    (fun j => (B.normal j).comp (LinearMap.snd ℝ X Y))
  bound := Sum.elim A.bound B.bound

theorem body_eq (A : Halfspaces X I) (B : Halfspaces Y J) : (rows A B).body = A.body ×ˢ B.body := by
  ext p
  constructor
  · exact fun h => ⟨fun i => h (.inl i),fun j => h (.inr j)⟩
  · rintro h (i|j)
    · exact h.1 i
    · exact h.2 j

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

/-- Appendix B. A wall of the first factor is a facet of the product
exactly when it is a facet of the first factor. -/
theorem left_facet_iff {A : Halfspaces X I} {B : Halfspaces Y J} (hn : B.body.Nonempty)
    {G : Set X} : G ×ˢ B.body ∈ Halfspaces.geometricFacets (A.body ×ˢ B.body) ↔
      G ∈ Halfspaces.geometricFacets A.body := by
  constructor
  · rintro ⟨nonempty,cv,ex,dim⟩
    obtain ⟨hg,_⟩ := prod_nonempty_iff.mp nonempty
    have he := extreme_fst ex
    rw [fst_image_prod _ hn] at he
    have hc : Convex ℝ (Prod.fst '' (G ×ˢ B.body)) := cv.linear_image (LinearMap.fst ℝ X Y)
    rw [fst_image_prod _ hn] at hc
    rw [dimension_add hg hn,dimension_add (hg.mono he.subset) hn] at dim
    exact ⟨hg,hc,he,by omega⟩
  · rintro ⟨nonempty,cv,ex,dim⟩
    exact ⟨nonempty.prod hn,cv.prod B.convex_body,extreme_prod ex IsExtreme.rfl,by
      rw [dimension_add nonempty hn,dimension_add (nonempty.mono ex.subset) hn]; omega⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem extreme_snd (face : IsExtreme ℝ (P ×ˢ Q) F) : IsExtreme ℝ Q (Prod.snd '' F) := by
  constructor
  · rintro y ⟨p,hp,rfl⟩
    exact (face.subset hp).2
  · rintro y hy v hv _ ⟨⟨x,z⟩,hz,rfl⟩ seg
    have hx := (face.subset hz).1
    have pair : (x,z) ∈ openSegment ℝ (x,y) (x,v) := by
      rw [← Prod.image_mk_openSegment_right]
      exact mem_image_of_mem _ seg
    exact ⟨(x,y),face.left_mem_of_mem_openSegment (mk_mem_prod hx hy) (mk_mem_prod hx hv) hz pair,rfl⟩

theorem right_facet_iff {A : Halfspaces X I} {B : Halfspaces Y J} (hn : A.body.Nonempty)
    {G : Set Y} : A.body ×ˢ G ∈ Halfspaces.geometricFacets (A.body ×ˢ B.body) ↔
      G ∈ Halfspaces.geometricFacets B.body := by
  constructor
  · rintro ⟨nonempty,cv,ex,dim⟩
    obtain ⟨_,hg⟩ := prod_nonempty_iff.mp nonempty
    have he := extreme_snd ex
    rw [snd_image_prod hn] at he
    have hc : Convex ℝ (Prod.snd '' (A.body ×ˢ G)) := cv.linear_image (LinearMap.snd ℝ X Y)
    rw [snd_image_prod hn] at hc
    rw [dimension_add hn hg,dimension_add hn (hg.mono he.subset)] at dim
    exact ⟨hg,hc,he,by omega⟩
  · rintro ⟨nonempty,cv,ex,dim⟩
    exact ⟨hn.prod nonempty,A.convex_body.prod cv,extreme_prod IsExtreme.rfl ex,by
      rw [dimension_add hn nonempty,dimension_add hn (nonempty.mono ex.subset)]; omega⟩

/-- Appendix B, exact padding. Every geometric facet comes from precisely
one factor. A defining row of the product acts on that factor alone. -/
theorem facet_iff [Fintype I] [Fintype J] {A : Halfspaces X I} {B : Halfspaces Y J} (ha : A.body.Nonempty)
    (hb : B.body.Nonempty) : F ∈ Halfspaces.geometricFacets (A.body ×ˢ B.body) ↔
      (∃ G ∈ Halfspaces.geometricFacets A.body, F = G ×ˢ B.body) ∨
      (∃ H ∈ Halfspaces.geometricFacets B.body, F = A.body ×ˢ H) := by
  constructor
  · intro hf
    have h := hf
    rw [← body_eq A B] at h
    obtain ⟨i,eq⟩ := (rows A B).facet_is_row_hyperplane h
    rw [body_eq] at eq
    rcases i with i | i
    · let G := {x ∈ A.body | A.normal i x = A.bound i}
      have e : F = G ×ˢ B.body := eq.trans (by ext p; exact
        ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩)
      exact Or.inl ⟨G,(left_facet_iff hb).mp (e ▸ hf),e⟩
    · let H := {y ∈ B.body | B.normal i y = B.bound i}
      have e : F = A.body ×ˢ H := eq.trans (by ext p; exact
        ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩)
      exact Or.inr ⟨H,(right_facet_iff ha).mp (e ▸ hf),e⟩
  · rintro (⟨_,hg,rfl⟩ | ⟨_,hg,rfl⟩)
    · exact (left_facet_iff hb).mpr hg
    · exact (right_facet_iff ha).mpr hg

private theorem count_union {A : Halfspaces X I} {B : Halfspaces Y J} [Fintype I] [Fintype J]
    (ha : A.body.Nonempty) (hb : B.body.Nonempty) {L : Set (Set X)} {R : Set (Set Y)}
    (hl : L ⊆ Halfspaces.geometricFacets A.body) (hr : R ⊆ Halfspaces.geometricFacets B.body) :
    (((fun g => g ×ˢ B.body) '' L) ∪ ((fun h => A.body ×ˢ h) '' R)).ncard = L.ncard + R.ncard := by
  have disj : Disjoint ((fun g => g ×ˢ B.body) '' L) ((fun h => A.body ×ˢ h) '' R) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨g,hg,rfl⟩ ⟨h,hh,eq⟩
    have proper := (hl hg).2.2.2
    have e := congrArg (fun T : Set (X × Y) => Prod.fst '' T) eq
    simp only [fst_image_prod _ (hr hh).1,fst_image_prod _ hb] at e
    rw [← e] at proper
    omega
  have left : Function.Injective (fun g : Set X => g ×ˢ B.body) := by
    intro g g' eq
    simpa [fst_image_prod _ hb] using congrArg (fun T : Set (X × Y) => Prod.fst '' T) eq
  have right : Function.Injective (fun h : Set Y => A.body ×ˢ h) := by
    intro h h' eq
    simpa [snd_image_prod ha _] using congrArg (fun T : Set (X × Y) => Prod.snd '' T) eq
  rw [Set.ncard_union_eq disj ((A.finite_facets.subset hl).image _)
    ((B.finite_facets.subset hr).image _),Set.ncard_image_of_injective _ left,
    Set.ncard_image_of_injective _ right]

/-- The number of geometric facets of a product is the sum of the two
geometric facet counts, even when the descriptions contain redundant rows. -/
theorem facet_count [Fintype I] [Fintype J] {A : Halfspaces X I} {B : Halfspaces Y J}
    (ha : A.body.Nonempty) (hb : B.body.Nonempty) :
    (Halfspaces.geometricFacets (A.body ×ˢ B.body)).ncard =
      (Halfspaces.geometricFacets A.body).ncard + (Halfspaces.geometricFacets B.body).ncard := by
  have eq : Halfspaces.geometricFacets (A.body ×ˢ B.body) =
      ((fun g => g ×ˢ B.body) '' Halfspaces.geometricFacets A.body) ∪
      ((fun h => A.body ×ˢ h) '' Halfspaces.geometricFacets B.body) := by
    ext F
    simpa [mem_union,mem_image,eq_comm] using (facet_iff (F := F) ha hb)
  rw [eq]
  exact count_union ha hb Subset.rfl Subset.rfl

/-- At a product vertex, the incident geometric facets split by factor.
Their counts add, so a product of simple factors is simple. -/
theorem incident_count [Fintype I] [Fintype J] {A : Halfspaces X I} {B : Halfspaces Y J}
    {p : X} {q : Y} (hp : p ∈ A.body) (hq : q ∈ B.body) :
    {F ∈ Halfspaces.geometricFacets (A.body ×ˢ B.body) | (p,q) ∈ F}.ncard =
      {g ∈ Halfspaces.geometricFacets A.body | p ∈ g}.ncard +
      {h ∈ Halfspaces.geometricFacets B.body | q ∈ h}.ncard := by
  let L := {g ∈ Halfspaces.geometricFacets A.body | p ∈ g}
  let R := {h ∈ Halfspaces.geometricFacets B.body | q ∈ h}
  have eq : {F ∈ Halfspaces.geometricFacets (A.body ×ˢ B.body) | (p,q) ∈ F} =
      ((fun g => g ×ˢ B.body) '' L) ∪ ((fun h => A.body ×ˢ h) '' R) := by
    ext F
    constructor
    · rintro ⟨facet,contains⟩
      rcases (facet_iff ⟨p,hp⟩ ⟨q,hq⟩).mp facet with ⟨g,hg,rfl⟩ | ⟨h,hh,rfl⟩
      · exact Or.inl ⟨g,⟨hg,contains.1⟩,rfl⟩
      · exact Or.inr ⟨h,⟨hh,contains.2⟩,rfl⟩
    · rintro (⟨g,hg,rfl⟩ | ⟨h,hh,rfl⟩)
      · exact ⟨(left_facet_iff ⟨q,hq⟩).mpr hg.1,hg.2,hq⟩
      · exact ⟨(right_facet_iff ⟨p,hp⟩).mpr hh.1,hp,hh.2⟩
  rw [eq]
  exact count_union ⟨p,hp⟩ ⟨q,hq⟩ (fun _ h => h.1) (fun _ h => h.1)

end HirschJournal.ProductFaces
