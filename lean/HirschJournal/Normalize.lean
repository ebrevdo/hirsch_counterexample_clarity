import HirschJournal.Systems

/-!
# Reusing a system on the unit slab (§3)

Translate each transverse coordinate above its individual floor on the slab,
adjoin the zero floors, and divide each old row by its positive total weight.
Restricted certificates are preserved on the slab. The extra rows number at
most as many as the original rows because distinct coordinates need distinct
individual floors.
-/

noncomputable section

open Set AffineMap
open scoped BigOperators

namespace HirschJournal.BlockingRow

variable {I : Type} [Fintype I]

def totalWeight (r : BlockingRow I) := ∑ i, r.coefficients i

theorem totalWeight_pos (r : BlockingRow I) : 0 < r.totalWeight :=
  Finset.sum_pos' (fun i _ => r.nonneg_coefficients i)
    (by obtain ⟨i,hi⟩ := r.exists_pos_coefficient; exact ⟨i,Finset.mem_univ _,hi⟩)

/-- §3, the normalized copy of an old row in the coordinates y = z + shift. -/
def resituate (r : BlockingRow I) (shift : I → ℝ) : BlockingRow I where
  coefficients i := (r.totalWeight)⁻¹ * r.coefficients i
  nonneg_coefficients i := mul_nonneg (inv_pos.mpr r.totalWeight_pos).le (r.nonneg_coefficients i)
  exists_pos_coefficient := by
    obtain ⟨i,hi⟩ := r.exists_pos_coefficient
    exact ⟨i,mul_pos (inv_pos.mpr r.totalWeight_pos) hi⟩
  bound := r.totalWeight⁻¹ • (r.bound + AffineMap.const ℝ ℝ (r.normal shift))

theorem resituate_weight (r : BlockingRow I) (shift : I → ℝ) :
    (r.resituate shift).totalWeight = 1 := by
  change (∑ i, r.totalWeight⁻¹ * r.coefficients i) = 1
  rw [← Finset.mul_sum]
  exact inv_mul_cancel₀ r.totalWeight_pos.ne'

theorem resituate_normal (r : BlockingRow I) (shift : I → ℝ) :
    (r.resituate shift).normal = r.totalWeight⁻¹ • r.normal := by
  ext z
  simp [normal,resituate,Finset.mul_sum,mul_assoc]

theorem resituate_normalOn (r : BlockingRow I) (shift : I → ℝ) (U : Set I) [Fintype U] :
    (r.resituate shift).normalOn U = r.totalWeight⁻¹ • r.normalOn U := by
  ext z
  simp [normalOn,resituate,Finset.mul_sum,mul_assoc]

theorem resituate_slack (r : BlockingRow I) (shift : I → ℝ) (p : Point I) :
    (r.resituate shift).slack p = r.totalWeight⁻¹ * r.slack (p.1,p.2-shift) := by
  rw [slack,resituate_normal,slack, map_sub]
  change r.totalWeight⁻¹ * r.normal p.2 - r.totalWeight⁻¹*(r.bound p.1 + r.normal shift) =
    r.totalWeight⁻¹ * (r.normal p.2 - r.normal shift - r.bound p.1)
  ring

theorem resituate_supported (r : BlockingRow I) (shift : I → ℝ) (U : Set I) :
    (r.resituate shift).SupportedOn U ↔ r.SupportedOn U := by
  simp only [SupportedOn,resituate,mul_pos_iff_of_pos_left (inv_pos.mpr r.totalWeight_pos)]

/-- The additional whole-line floor at zero for one coordinate. -/
def zeroFloor (i : I) : BlockingRow I := by
  classical
  exact {
    coefficients := fun j => if i = j then 1 else 0
    nonneg_coefficients := fun _ => by split <;> norm_num
    exists_pos_coefficient := ⟨i,by simp⟩
    bound := 0 }

@[simp] theorem zeroFloor_normal (i : I) : (zeroFloor i).normal = LinearMap.proj i := by
  classical
  ext z
  simp [zeroFloor,normal]

@[simp] theorem zeroFloor_slack (i : I) (p : Point I) : (zeroFloor i).slack p = p.2 i := by
  rw [slack,zeroFloor_normal]
  exact sub_zero _

@[simp] theorem zeroFloor_weight (i : I) : (zeroFloor i).totalWeight = 1 := by
  classical simp [totalWeight,zeroFloor]

end HirschJournal.BlockingRow

namespace HirschJournal.System

variable {allowance : ℕ}

variable {Γ : Type} {h : ℕ} (s : System Γ h)

/-- §3. Pick a single coordinate translation that makes every feasible point
strictly positive throughout the slab. Each lower bound comes from the original
individual floor. -/
theorem exists_shift : ∃ shift : s.Coord → ℝ, ∀ p : Point s.Coord,
    p.1 ∈ Icc 0 1 → Feasible s.rows (p.1,p.2-shift) → ∀ i, 0 < p.2 i := by
  classical
  choose row w pos floor using s.floors
  let floorValue (i : s.Coord) := (s.rows (row i)).bound
  choose lo lower using fun i => (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddBelow_image
    (floorValue i).continuous_of_finiteDimensional.continuousOn
  refine ⟨fun i => 1-lo i / w i,?_⟩
  intro p slab feasible i
  have lb := lower i (mem_image_of_mem (floorValue i) slab)
  have fr := feasible (row i)
  change 0 ≤ (s.rows (row i)).normal _ - floorValue i p.1 at fr
  rw [floor i] at fr
  change 0 ≤ w i * (p.2 i - (1-lo i/w i)) - floorValue i p.1 at fr
  have cancel : w i * (lo i/w i) = lo i := by field_simp [(pos i).ne']
  by_contra! bad
  nlinarith [pos i, mul_nonpos_of_nonneg_of_nonpos (pos i).le bad]

def shift := s.exists_shift.choose

abbrev normalized : System Γ h where
  Coord := s.Coord
  Row := s.Row ⊕ s.Coord
  rows := Sum.elim (fun r => (s.rows r).resituate s.shift) BlockingRow.zeroFloor
  roots := s.roots
  floors i := ⟨.inr i,1,by norm_num,by simp [BlockingRow.zeroFloor_normal]⟩

theorem normalized_weights (r : s.normalized.Row) : (s.normalized.rows r).totalWeight = 1 := by
  cases r with
  | inl r => exact BlockingRow.resituate_weight .. 
  | inr i => exact BlockingRow.zeroFloor_weight ..

/-- §6. A floor label can certify only one coordinate, since the projections
onto distinct coordinates are linearly independent. -/
theorem coord_count_le_rows : Fintype.card s.Coord ≤ Fintype.card s.Row := by
  classical
  choose row w pos floor using s.floors
  apply Fintype.card_le_of_injective row
  intro i j eq
  by_contra ne
  have e := (floor i).symm.trans (eq ▸ floor j)
  have v := LinearMap.congr_fun e (Pi.single i (1 : ℝ))
  simp [LinearMap.smul_apply,smul_eq_mul,Pi.single_eq_of_ne (Ne.symm ne),(pos i).ne'] at v

theorem normalized_count : Fintype.card s.normalized.Row ≤ 2 * Fintype.card s.Row := by
  change Fintype.card (s.Row ⊕ s.Coord) ≤ _
  rw [Fintype.card_sum]
  have := s.coord_count_le_rows
  omega

/-- §3. The old rows have exactly the same tight supported equations after
translation and positive rescaling. The appended equations are all strict
at feasible points of the unit slab. -/
theorem normalized_kernel {p : Point s.Coord} (slab : p.1 ∈ Icc 0 1)
    (old : Feasible s.rows (p.1,p.2-s.shift)) (U : Set s.Coord) [Fintype U] :
    restrictedKernel s.normalized.rows U p = restrictedKernel s.rows U (p.1,p.2-s.shift) := by
  have positive := s.exists_shift.choose_spec p slab old
  ext v
  simp only [restrictedKernel,Submodule.mem_iInf]
  constructor
  · intro hn ⟨r, supp, active⟩
    have tight : Sum.inl r ∈ tightSupported s.normalized.rows U p := by
      exact ⟨(BlockingRow.resituate_supported ..).mpr supp,by
        change ((s.rows r).resituate s.shift).slack p = 0
        rw [BlockingRow.resituate_slack,active,mul_zero]⟩
    have eq := hn ⟨Sum.inl r,tight⟩
    change ((s.rows r).resituate s.shift).normalOn U v = 0 at eq
    rw [BlockingRow.resituate_normalOn,LinearMap.smul_apply,smul_eq_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left (inv_ne_zero (s.rows r).totalWeight_pos.ne')
  · intro ho ⟨r,supp,active⟩
    cases r with
    | inl r =>
      change ((s.rows r).resituate s.shift).slack p = 0 at active
      rw [BlockingRow.resituate_slack] at active
      have tight : r ∈ tightSupported s.rows U (p.1,p.2-s.shift) :=
        ⟨(BlockingRow.resituate_supported ..).mp supp,
          (mul_eq_zero.mp active).resolve_left (inv_ne_zero (s.rows r).totalWeight_pos.ne')⟩
      have eq := ho ⟨r,tight⟩
      change (s.rows r).normalOn U v = 0 at eq
      change ((s.rows r).resituate s.shift).normalOn U v = 0
      rw [BlockingRow.resituate_normalOn,LinearMap.smul_apply,eq,smul_zero]
    | inr i =>
      change (BlockingRow.zeroFloor i).slack p = 0 at active
      exact ((positive i).ne' ((BlockingRow.zeroFloor_slack i p).symm.trans active)).elim

theorem normalized_qualifies {p : Point s.Coord} (slab : p.1 ∈ Icc 0 1) :
    s.normalized.qualifiesAt allowance p ↔ s.qualifiesAt allowance (p.1,p.2-s.shift) := by
  constructor
  · rintro ⟨U,instU,feas,viable,dim⟩
    let _ := instU
    have old : Feasible s.rows (p.1,p.2-s.shift) := by
      intro r
      have nonneg := feas (Sum.inl r)
      change 0 ≤ ((s.rows r).resituate s.shift).slack p at nonneg
      rw [BlockingRow.resituate_slack] at nonneg
      exact nonneg_of_mul_nonneg_right nonneg (inv_pos.mpr (s.rows r).totalWeight_pos)
    exact ⟨U,instU,old,viable,s.normalized_kernel slab old U ▸ dim⟩
  · rintro ⟨U,instU,old,viable,dim⟩
    let _ := instU
    refine ⟨U,instU,?_,viable,(s.normalized_kernel slab old U).symm ▸ dim⟩
    rintro (r|i)
    · change 0 ≤ ((s.rows r).resituate s.shift).slack p
      rw [BlockingRow.resituate_slack]
      exact mul_nonneg (inv_pos.mpr (s.rows r).totalWeight_pos).le (old r)
    · exact (BlockingRow.zeroFloor_slack i p).symm ▸ (s.exists_shift.choose_spec p slab old i).le

/-- §3. Undo normalization after trimming to an episode. Undoing the
translation is affine, so the original break set still works. -/
theorem normalized_hard {n D : ℕ} {ep : Fin n → Episode} (old : s.Hard ep D allowance) :
    s.normalized.Hard ep D allowance := by
  intro i p path crosses
  let undo : Point s.Coord →ᵃ[ℝ] Point s.Coord :=
    AffineMap.id ℝ _ - AffineMap.const ℝ _ (0,s.shift)
  have undo_eq (v : Point s.Coord) : undo v = (v.1,v.2-s.shift) := by
    change v - (0,s.shift) = _
    exact Prod.ext (sub_zero _) rfl
  let orig : s.Path p allowance := {
    point := undo ∘ path.point
    breaks := path.breaks
    continuous := undo.continuous_of_finiteDimensional.comp_continuousOn path.continuous
    affine part sub free := by
      obtain ⟨f,hf⟩ := path.affine part sub free
      exact ⟨undo.comp f,fun _ mem => congrArg undo (hf mem)⟩
    qualifying t mem := by
      change s.qualifiesAt allowance (undo (path.point t))
      rw [undo_eq]
      apply (s.normalized_qualifies _).mp (path.qualifying t mem)
      have ht := crosses.1 mem
      have low : (0 : ℝ) ≤ (ep i).passage.left := by
        dsimp [Episode.passage]; exact_mod_cast (ep i).positive.le
      have high : (ep i).passage.right ≤ (1 : ℝ) := by
        dsimp [Episode.passage]; exact_mod_cast (ep i).interior.le
      exact ⟨low.trans ht.1, ht.2.trans high⟩ }
  have same : orig.time = path.time := by
    funext t
    change (undo (path.point t)).1 = _
    rw [undo_eq]
  exact old i p orig (same.symm ▸ crosses)

end HirschJournal.System
