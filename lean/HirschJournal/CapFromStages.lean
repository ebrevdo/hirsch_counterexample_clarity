import HirschJournal.Stages
import HirschJournal.Allowance

/-!
# From the episode cost to vertex distance (§2)

To apply the cap theorem, parametrize a sequence of eligible segments by
successive integers. Their integer knots give no more designated breaks
than there are edges. Trimming to all episodes then adds their individual costs.
-/

noncomputable section

namespace HirschJournal.System

open Set AffineMap

variable {Γ : Type} {h : ℕ}

def unitDomain (len : ℕ) (positive : 0 < len) : Passage :=
  ⟨0,len, by exact_mod_cast positive⟩

private def integerBreaks (len : ℕ) : Finset ℝ := Finset.univ.image (fun i : Fin len => (i.val : ℝ))

/-- §2 and Appendix B. Parameterize segments certified at the chosen allowance
with successive integers, counting only interior breakpoints. -/
theorem unit_path_at (J : ℕ) {s : System Γ h} {len : ℕ} (positive : 0 < len)
    (vertices : Fin (len+1) → Point s.Coord)
    (valid : ∀ i : Fin len, segment ℝ (vertices i.castSucc) (vertices i.succ) ⊆
      {x | QualifiesAt J s.roots s.rows x}) :
    ∃ path : PathAt J s (unitDomain len positive),
      path.point 0 = vertices 0 ∧ path.point len = vertices (Fin.last len) ∧
        (unitDomain len positive).breakCount path.breaks < len := by
  classical
  let knot (i : Fin (len+1)) : ℝ := i.val
  have mono : StrictMono knot := fun i j lt => by
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast (show i.val < j.val from lt)
  have kzero : knot 0 = 0 := by simp [knot]
  have kfar : knot (Fin.last len) = len := by simp [knot]
  have length_one (i : Fin len) : knot i.succ - knot i.castSucc = 1 := by
    simp [knot,Fin.val_succ]
  obtain ⟨point, cont, hits, pieces⟩ := exists_polygonal_interpolation knot mono vertices
  have onPiece (i : Fin len) {t : ℝ} (inside : t ∈ Icc (knot i.castSucc) (knot i.succ)) :
      point t = lineMap (vertices i.castSucc) (vertices i.succ) (t-knot i.castSucc) := by
    simpa only [length_one,div_one] using pieces i t inside
  let domain := unitDomain len positive
  have descent (t : ℝ) (inside : t ∈ domain.interval) :
      ∃ i : Fin len, t ∈ Icc (knot i.castSucc) (knot i.succ) := by
    obtain first | part := knotInterval_cover knot mono (by simpa only [kzero,kfar,domain,unitDomain,Passage.interval] using inside : t ∈ Icc (knot 0) (knot (Fin.last len)))
    · refine ⟨⟨0,positive⟩, ?_⟩
      rcases first
      exact ⟨le_rfl,mono.monotone (Fin.zero_le _)⟩
    · exact part
  have noInterior {part : Passage} (none : part.breakCount (integerBreaks len) = 0)
      (j : Fin len) : ¬ ((j.val : ℝ) ∈ part.interior) := by
    intro inside
    have mem : (j.val:ℝ) ∈ part.interiorBreaks (integerBreaks len) :=
      Passage.mem_interiorBreaks.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),inside⟩
    exact (Finset.card_pos.mpr ⟨_,mem⟩).ne' none
  refine ⟨{ point := point, breaks := integerBreaks len, continuous := (by simpa only [kzero,kfar,unitDomain,Passage.interval] using cont),
            affine := ?_, qualifying := ?_ },by simpa only [kzero] using hits 0, by simpa only [kfar] using hits (Fin.last len),?_⟩
  · intro part sub none
    let mid := (part.left+part.right)/2
    have lm : part.left < mid := by dsimp [mid]; linarith [part.left_lt_right]
    have mr : mid < part.right := by dsimp [mid]; linarith [part.left_lt_right]
    obtain ⟨i,lo,hi⟩ := descent mid ⟨sub.1.trans lm.le,mr.le.trans sub.2⟩
    have l : knot i.castSucc ≤ part.left := by
      by_contra! hbad
      exact noInterior none i ⟨hbad,lo.trans_lt mr⟩
    have r : part.right ≤ knot i.succ := by
      by_contra! hbad
      have ltLen : (i.val+1 : ℕ) < len := by
        have lt : knot i.succ < (len : ℝ) := hbad.trans_le sub.2
        change (((i.val+1 : ℕ) : ℝ)) < (len : ℝ) at lt
        exact_mod_cast lt
      exact noInterior none ⟨i.val+1, ltLen⟩ ⟨lm.trans_le hi,hbad⟩
    let affine := (lineMap (vertices i.castSucc) (vertices i.succ)).comp
      (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (knot i.castSucc))
    exact ⟨affine,fun _ ht => onPiece i (Icc_subset_Icc l r ht)⟩
  · intro t ht
    obtain ⟨i,inside⟩ := descent t ht
    rw [onPiece i inside]
    apply valid i (lineMap_mem_segment ℝ _ _ ?_)
    exact ⟨sub_nonneg.mpr inside.1, (sub_le_sub_right inside.2 _).trans (length_one i).le⟩
  · change (domain.interiorBreaks (integerBreaks len)).card < len
    have proper : domain.interiorBreaks (integerBreaks len) ⊂ integerBreaks len := by
      apply (Finset.ssubset_iff_of_subset (Finset.filter_subset ..)).mpr
      refine ⟨0,Finset.mem_image.mpr ⟨⟨0,positive⟩,Finset.mem_univ _,by simp⟩,?_⟩
      simp [Passage.interior,domain,unitDomain]
    exact (Finset.card_lt_card proper).trans_le (Finset.card_image_le.trans (by simp))

/-- §2. Specialize the polygonal parameterization to the two-direction certificate. -/
theorem unit_path {s : System Γ h} {len : ℕ} (positive : 0 < len)
    (vertices : Fin (len+1) → Point s.Coord)
    (valid : ∀ i : Fin len, segment ℝ (vertices i.castSucc) (vertices i.succ) ⊆ {x | s.qualifies x}) :
    ∃ path : Path s (unitDomain len positive),
      path.point 0 = vertices 0 ∧ path.point len = vertices (Fin.last len) ∧
        (unitDomain len positive).breakCount path.breaks < len := by
  obtain ⟨path,first,last,count⟩ := unit_path_at 2 (s := s) positive vertices valid
  exact ⟨⟨path.point,path.breaks,path.continuous,path.affine,path.qualifying⟩,first,last,count⟩

/-- §2, conclusion of the cap argument. A single system hard on N disjoint
episodes yields a bounded finite-vertex polytope, two extreme vertices, and
their ordinary edge distance. The face count includes the three cap rows. -/
theorem capped_from_hard {s : System Γ h} {N D : ℕ} {episodes : Fin N → Episode}
    (hard : s.Hard episodes D)
    (sep : Pairwise fun i j => (episodes i).right ≤ (episodes j).left ∨
      (episodes j).right ≤ (episodes i).left) :
    ∃ roof : ℝ, let body := ((slabSystem s.rows s.floors).capped roof).body
      IsCompact body ∧ (body.extremePoints ℝ).Finite ∧ convexHull ℝ (body.extremePoints ℝ) = body ∧
      (HirschNative.Halfspaces.geometricFacets body).ncard ≤ Fintype.card s.Row + 3 ∧
      ∃ first last : ↥(body.extremePoints ℝ), first.val.1 = 0 ∧ last.val.1 = 1 ∧
        N*D ≤ (HirschNative.edgeGraph body).dist first last := by
  apply cap_of_qualifying_crossings s.rows s.floors s.roots
  intro len vertices first last segments
  cases len with
  | zero =>
    have equal : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [equal,first] at last
    norm_num at last
  | succ n =>
    obtain ⟨path,start,finish,count⟩ := unit_path (s := s) (Nat.succ_pos n) vertices
      (fun i pt hp => (segments i hp).1)
    have a : path.time (unitDomain (n+1) (Nat.succ_pos n)).left = 0 :=
      (congrArg Prod.fst start).trans first
    have b : path.time (unitDomain (n+1) (Nat.succ_pos n)).right = 1 :=
      (congrArg Prod.fst finish).trans last
    exact (charge_full hard sep path (Or.inl ⟨a,b⟩)).trans count.le

end HirschJournal.System
