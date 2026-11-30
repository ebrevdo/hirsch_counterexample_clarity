import HirschJournal.Normalize
import HirschJournal.PacketLists

/-!
# Filling the unrepresented clients (§3, end of the crossing lemma)

Write the reading in the full coordinate space, using zero in the unrepresented
positions. On a compact path a single positive translation of those positions
makes every omitted row strict. The translation is invisible to every row
supported on the represented clients, including all the certifying equations.
-/

noncomputable section

open Set AffineMap
open scoped BigOperators

namespace HirschJournal.System

variable {allowance : ℕ}

variable {Γ : Type} {h : ℕ} (s : System Γ h)

/-- The common raise used at all missing resource coordinates. -/
def omitted (I : Set s.Coord) : s.Coord → ℝ := by
  classical exact fun i => if i ∈ I then 0 else 1

theorem omitted_zero {I : Set s.Coord} {r : BlockingRow s.Coord} (supp : r.SupportedOn I) :
    r.normal (s.omitted I) = 0 := by
  classical
  simp only [BlockingRow.normal, LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i _
  by_cases inside : i ∈ I
  · simp [omitted,inside]
  · have zero := le_antisymm (le_of_not_gt fun positive => inside (supp i positive)) (r.nonneg_coefficients i)
    simp [zero]

theorem omitted_positive {I : Set s.Coord} {r : BlockingRow s.Coord} (out : ¬r.SupportedOn I) :
    0 < r.normal (s.omitted I) := by
  classical
  simp only [BlockingRow.normal, LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (r.nonneg_coefficients i) (by simp [omitted]; split <;> norm_num)
  · simp only [BlockingRow.SupportedOn,not_forall] at out
    obtain ⟨i,hi,missing⟩ := out
    exact ⟨i,Finset.mem_univ i,by simpa [omitted,missing] using hi⟩

def raise (I : Set s.Coord) (a : ℝ) : Point s.Coord →ᵃ[ℝ] Point s.Coord :=
  AffineMap.id ℝ _ + AffineMap.const ℝ _ (0,a • s.omitted I)

theorem raise_slack (I : Set s.Coord) (a : ℝ) (r : BlockingRow s.Coord) (p : Point s.Coord) :
    r.slack (s.raise I a p) = r.slack p + a * r.normal (s.omitted I) := by
  change r.normal (p.2 + a • s.omitted I) - r.bound (p.1+0) = _
  rw [map_add,map_smul,smul_eq_mul,add_zero,BlockingRow.slack]
  ring

/-- §3. Once the path is trimmed, every omitted row is strict on the whole
compact path for one common raise. -/
theorem exists_strict_raise (I : Set s.Coord) (p : Passage) (f : ℝ → Point s.Coord)
    (cont : ContinuousOn f p.interval) :
    ∃ a : ℝ, ∀ t ∈ p.interval, ∀ r, ¬(s.rows r).SupportedOn I →
      0 < (s.rows r).slack (s.raise I a (f t)) := by
  classical
  let slack (r : s.Row) := fun t => (s.rows r).slack (f t)
  have continuous (r : s.Row) : ContinuousOn (slack r) p.interval :=
    (FixedPolygon.EntryList.rowSlack (s.rows r)).continuous_of_finiteDimensional.comp_continuousOn cont
  choose lower bounded using fun r => isCompact_Icc.bddBelow_image (continuous r)
  obtain ⟨M,bound⟩ := Finite.bddAbove_range (fun r => -(lower r) / (s.rows r).normal (s.omitted I))
  refine ⟨M+1,fun t ht r out => ?_⟩
  have pos := s.omitted_positive out
  have margin := (div_le_iff₀ pos).mp (bound (mem_range_self r))
  have floor := bounded r (mem_image_of_mem (slack r) ht)
  change lower r ≤ (s.rows r).slack (f t) at floor
  rw [raise_slack]
  nlinarith

/-- §3. Raising omitted coordinates cannot change a tight equation supported
on a subset of represented clients. This is an equality of the actual kernels. -/
theorem raise_kernel {I U : Set s.Coord} [Fintype U] (inside : U ⊆ I) (a : ℝ) (p : Point s.Coord) :
    restrictedKernel s.rows U (s.raise I a p) = restrictedKernel s.rows U p := by
  ext v
  simp only [restrictedKernel,Submodule.mem_iInf]
  have equal (r : s.Row) (supp : (s.rows r).SupportedOn U) :
      (s.rows r).slack (s.raise I a p) = (s.rows r).slack p := by
    rw [raise_slack,s.omitted_zero (fun i positive => inside (supp i positive)),mul_zero,add_zero]
  constructor
  · intro hr ⟨r,supp,active⟩
    exact hr ⟨r,supp,(equal r supp).trans active⟩
  · intro hr ⟨r,supp,active⟩
    exact hr ⟨r,supp,(equal r supp).symm.trans active⟩

/-- §3, completion of the full resource reading. Every original affine piece
and its break parameters are preserved. At a retained coordinate the reading
agrees with the original path. -/
theorem complete_resource_path (I : Set s.Coord) (p : Passage) (f : ℝ → Point s.Coord)
    (breaks : Finset ℝ) (cont : ContinuousOn f p.interval)
    (affine : ∀ part : Passage, part.Within p → part.breakCount breaks = 0 →
      ∃ g : ℝ →ᵃ[ℝ] Point s.Coord, EqOn f g part.interval)
    (feasible : ∀ t ∈ p.interval, ∀ r, (s.rows r).SupportedOn I → 0 ≤ (s.rows r).slack (f t))
    (cert : ∀ t ∈ p.interval, ∃ (U : Set s.Coord) (_ : Fintype U), U ⊆ I ∧ Viable s.roots U ∧
      Module.finrank ℝ (restrictedKernel s.rows U (f t)) ≤ allowance) :
    ∃ path : s.Path p allowance, path.breaks = breaks ∧ path.time = (fun t => (f t).1) ∧
      ∀ t i, i ∈ I → (path.point t).2 i = (f t).2 i := by
  obtain ⟨a,strict⟩ := s.exists_strict_raise I p f cont
  let path : s.Path p allowance := {
    point := s.raise I a ∘ f
    breaks := breaks
    continuous := (s.raise I a).continuous_of_finiteDimensional.comp_continuousOn cont
    affine part within noBreak := by
      obtain ⟨g,agrees⟩ := affine part within noBreak
      exact ⟨(s.raise I a).comp g,fun _ ht => congrArg _ (agrees ht)⟩
    qualifying t ht := by
      obtain ⟨U,instU,inside,viable,dim⟩ := cert t ht
      let _ := instU
      refine ⟨U,instU,?_,viable,(s.raise_kernel inside a (f t)).symm ▸ dim⟩
      intro r
      by_cases supp : (s.rows r).SupportedOn I
      · change 0 ≤ (s.rows r).slack (s.raise I a (f t))
        rw [raise_slack,s.omitted_zero supp,mul_zero,add_zero]
        exact feasible t ht r supp
      · exact (strict t ht r supp).le }
  refine ⟨path,rfl,funext (fun t => add_zero _),?_⟩
  intro t i hi
  change (f t).2 i + a * s.omitted I i = _
  simp [omitted,hi]

end HirschJournal.System
