import HirschJournal.AttachmentSupport
import HirschJournal.PhysicalOutputs

/-!
# Supports of the installed physical red and pair rows (§6)

The declared-coordinate projection cannot create coefficient support.
The actual rows use the price chain already supplied by the routed
hierarchy, with the same origin for the two colors of a pair.
-/

noncomputable section

namespace HirschJournal.Coordinate

variable {I J : Type} [DecidableEq I] [DecidableEq J]

theorem extend_single (e : I ↪ J) (i : I) :
    extend e (Pi.single i (1 : ℝ)) = Pi.single (e i) (1 : ℝ) := by
  funext j
  by_cases h : ∃ k, e k = j
  · obtain ⟨k, rfl⟩ := h
    rw [extend_at]
    simp only [Pi.single_apply, e.injective.eq_iff]
  · rw [extend_outside _ _ h]
    exact (Pi.single_eq_of_ne (M := fun _ : J => ℝ) (fun eq => h ⟨i, eq.symm⟩) (1 : ℝ)).symm

end HirschJournal.Coordinate

namespace HirschJournal.Scheduler.Layout

open SupportCount

variable {Client L C Alpha : Type} [Fintype Client] [Fintype L] [Fintype C] [Nonempty L]
variable (ms : List (ModulePlacement Client L C Alpha))
variable (attached : ∀ m ∈ ms, ∃ root ∈ ms, ∃ path, AttachmentChain ms m root path)
variable (ε : ℕ → ℝ) (hε : ∀ h, 0 < ε h)

private theorem pullback_support_count {I J : Type} [Fintype I] [Fintype J]
    (embedding : I ↪ J) (f : Form J) (F : Finset J) [DecidableEq J] [DecidableEq I]
    (subset : support f ⊆ F) :
    Fintype.card {i // 0 < coefficient (f.comp (Coordinate.extend embedding)) i} ≤ F.card := by
  let encode (i : {i // 0 < coefficient (f.comp (Coordinate.extend embedding)) i}) : ↥F :=
    ⟨embedding i.val, subset (mem_support.mpr (by
      have positive := i.property
      simp only [coefficient, LinearMap.comp_apply, Pi.basisFun_apply, Coordinate.extend_single] at positive
      exact ne_of_gt positive))⟩
  have inj : Function.Injective encode := fun a b h =>
    Subtype.ext (embedding.injective (congrArg Subtype.val h))
  exact (Fintype.card_le_of_injective encode inj).trans_eq (Fintype.card_coe _)

omit [Nonempty L] in
/-- The actual constant pair row uses the price coordinates only once per
price level, plus the at most four origin coordinates. -/
theorem physical_pair_count (k : ProducedClass ms) (pair : ColorPair C) (gap : ℝ)
    {height : ℕ} (rootBound : ∀ m ∈ ms, m.2.height ≤ height) :
    Fintype.card {i // 0 < ((allPhysicalOutputs ms attached ε hε).pair gap k pair).coefficients i} ≤
      2*height+4 := by
  classical
  let start := origin ms k
  let finish := Classical.choose (attached start (origin_mem ms k))
  let path := Classical.choose (Classical.choose_spec (attached start (origin_mem ms k))).2
  have hfinish : finish ∈ ms := (Classical.choose_spec (attached start (origin_mem ms k))).1
  have hc : AttachmentChain ms start finish path :=
    Classical.choose_spec (Classical.choose_spec (attached start (origin_mem ms k))).2
  obtain ⟨F, inside, size⟩ := attached_pair_support hc.toPrefix ε (directOfLocal k.2) pair.val.1 pair.val.2
  let f := propagatedNormal ε path (directNormal start.1 pair.val.1 (directOfLocal k.2)) +
    propagatedNormal ε path (directNormal start.1 pair.val.2 (directOfLocal k.2))
  have val (i : Declared (entries ms)) :
      ((allPhysicalOutputs ms attached ε hε).pair gap k pair).coefficients i =
        coefficient (f.comp (Coordinate.extend (declaredIn (entries ms)))) i := rfl
  simp_rw [val]
  exact (pullback_support_count _ f F inside).trans (size.trans (by have hr := rootBound finish hfinish; omega))

omit [Nonempty L] in
/-- The same chain bound applies to one raised physical red representative. -/
theorem physical_red_count (k : ProducedClass ms) (color : C) (raise : ℝ)
    {height : ℕ} (rootBound : ∀ m ∈ ms, m.2.height ≤ height) :
    Fintype.card {i // 0 < ((allPhysicalOutputs ms attached ε hε).red k color raise).coefficients i} ≤
      2*height+4 := by
  classical
  let start := origin ms k
  let finish := Classical.choose (attached start (origin_mem ms k))
  let path := Classical.choose (Classical.choose_spec (attached start (origin_mem ms k))).2
  have hfinish : finish ∈ ms := (Classical.choose_spec (attached start (origin_mem ms k))).1
  have hc : AttachmentChain ms start finish path :=
    Classical.choose_spec (Classical.choose_spec (attached start (origin_mem ms k))).2
  let f := propagatedNormal ε path (directNormal start.1 color (directOfLocal k.2))
  obtain ⟨F, inside, size⟩ := attached_pair_support hc.toPrefix ε (directOfLocal k.2) color color
  have smaller : support f ⊆ F := by
    intro i hi
    apply inside
    rw [mem_support]
    have hf := mem_support.mp hi
    change f (Pi.single i 1) + f (Pi.single i 1) ≠ 0
    exact fun eq => hf (by linarith)
  change Fintype.card {i // 0 < coefficient (f.comp (Coordinate.extend (declaredIn (entries ms)))) i} ≤ _
  exact (pullback_support_count _ f F smaller).trans
    (size.trans (by have hr := rootBound finish hfinish; omega))

end HirschJournal.Scheduler.Layout
