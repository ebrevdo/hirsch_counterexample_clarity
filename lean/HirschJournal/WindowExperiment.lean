import HirschJournal.GateSurvival
import HirschJournal.GateFinal
import HirschJournal.NativeTupleSampling

/-!
# Appendix A.5. The common depth, structural and rank experiment

A single draw consists of a uniform naming depth, fair directional and
keyed bits, and the common product of rank bins and site permissions.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.AppendixA2.WindowExperiment

open HirschJournal.GateParameters HirschJournal.NativeStates HirschJournal.Marking HirschJournal.Marking.Board

abbrev Index := Unit ⊕ (Unit ⊕ Unit)
abbrev Structural (h : ℕ) (V : Type) := Fin h → Option V → Bool
abbrev Ranks (h : ℕ) (V Site : Type) := Pins.Draw (RankGrid.Coordinate V Site h)

/-- The coordinates are named depth, structural history, and rank draw. -/
def State (cap h : ℕ) (V Site : Type) : Index → Type
  | .inl _ => Fin (4*cap)
  | .inr (.inl _) => Structural h V
  | .inr (.inr _) => Ranks h V Site

instance {cap h : ℕ} {V Site : Type} [Fintype V] [Fintype Site] (i : Index) :
    Fintype (State cap h V Site i) := by
  rcases i with _ | (_ | _) <;> unfold State <;> infer_instance

abbrev Outcome (cap h : ℕ) (V Site : Type) := Pins.Draw (State cap h V Site)

variable {cap h : ℕ} {V Site : Type} [Fintype V] [Fintype Site]

abbrev depth (x : Outcome cap h V Site) : Fin (4*cap) := x (.inl ())
abbrev history (x : Outcome cap h V Site) : Structural h V := x (.inr (.inl ()))
abbrev ranks (x : Outcome cap h V Site) : Ranks h V Site := x (.inr (.inr ()))

/-- The three blocks of the common law are read independently. -/
def sampleEquiv : Outcome cap h V Site ≃ Fin (4*cap) × Structural h V × Ranks h V Site where
  toFun x := (depth x,history x,ranks x)
  invFun p
    | .inl _ => p.1
    | .inr (.inl _) => p.2.1
    | .inr (.inr _) => p.2.2
  left_inv x := by funext i; rcases i with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> rfl
  right_inv _ := rfl

abbrev fair := fairTable (fun _ : Option V => true)

def structuralWeight (bits : Structural h V) : ℝ := ∏ i, fair.mass (bits i)

theorem structuralWeight_unit : ∑ bits : Structural h V, structuralWeight bits = 1 := by
  unfold structuralWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => fair.mass_unit

private theorem depthWeight_unit (positive : 0 < cap) :
    (∑ _ : Fin (4*cap), ((4*cap : ℕ) : ℝ)⁻¹) = 1 := by
  have nonzero : ((4*cap : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ nonzero]

private def atom (rankLaw : Pins (V ⊕ Site) (RankGrid.Coordinate V Site h)) :
    (i : Index) → State cap h V Site i → ℝ
  | .inl _, _ => ((4*cap : ℕ) : ℝ)⁻¹
  | .inr (.inl _), bits => structuralWeight bits
  | .inr (.inr _), r => rankLaw.mass r

/-- The finite Pins law used by the descendant-first witness compiler. -/
def pins (positive : 0 < cap) (rankLaw : Pins (V ⊕ Site) (RankGrid.Coordinate V Site h)) :
    Pins Index (State cap h V Site) where
  atom := atom rankLaw
  nonnegative := by
    rintro (_ | (_ | _)) x
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · change 0 ≤ structuralWeight x
      exact Finset.prod_nonneg fun i _ => fair.mass_nonnegative (x i)
    · change 0 ≤ rankLaw.mass x
      exact rankLaw.mass_nonnegative x
  unit := by
    rintro (_ | (_ | _))
    · exact depthWeight_unit positive
    · exact structuralWeight_unit
    · change (∑ x : Ranks h V Site, rankLaw.mass x) = 1
      exact rankLaw.mass_unit
  succeeds _ _ := True
  positive i := by
    simp only [ite_true]
    rcases i with _ | (_ | _)
    · change 0 < ∑ _ : Fin (4*cap), ((4*cap : ℕ) : ℝ)⁻¹
      rw [depthWeight_unit positive]
      norm_num
    · change 0 < ∑ b : Structural h V, structuralWeight b
      rw [structuralWeight_unit]
      norm_num
    · change 0 < ∑ x : Ranks h V Site, rankLaw.mass x
      rw [rankLaw.mass_unit]
      norm_num

variable (positive : 0 < cap) (rankLaw : Pins (V ⊕ Site) (RankGrid.Coordinate V Site h))

theorem mass_eq (x : Outcome cap h V Site) : (pins positive rankLaw).mass x =
    ((4*cap : ℕ) : ℝ)⁻¹ * (structuralWeight (history x) * rankLaw.mass (ranks x)) := by
  unfold Pins.mass
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [Finset.univ_unique,Finset.prod_singleton]
  rfl

/-- The same weights in the WindowMarking and tuple-sampling interface. -/
def finiteLaw : FiniteLaw (Outcome cap h V Site) where
  weight := (pins positive rankLaw).mass
  nonnegative := (pins positive rankLaw).mass_nonnegative
  normalized := (pins positive rankLaw).mass_unit

theorem finiteLaw_mass (E : Outcome cap h V Site → Prop) :
    (finiteLaw positive rankLaw).mass (Finset.univ.filter E) = (pins positive rankLaw).prob E := by
  unfold FiniteLaw.mass Pins.prob Pins.mean
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : E x <;> simp [hx,finiteLaw,Pins.ind]

/-- Fubini for the explicit single sample. -/
theorem probability_eq (E : Outcome cap h V Site → Prop) : (pins positive rankLaw).prob E =
    ∑ d : Fin (4*cap), ((4*cap : ℕ) : ℝ)⁻¹ * ∑ bits : Structural h V,
      structuralWeight bits * rankLaw.prob (fun r => E (sampleEquiv.symm (d,bits,r))) := by
  unfold Pins.prob Pins.mean
  calc
    _ = ∑ p : Fin (4*cap) × Structural h V × Ranks h V Site,
        (pins positive rankLaw).mass (sampleEquiv.symm p) * Pins.ind E (sampleEquiv.symm p) :=
      (Equiv.sum_comp sampleEquiv.symm _).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro bits _
      apply Finset.sum_congr rfl
      intro r _
      rw [mass_eq]
      change (((4*cap : ℕ) : ℝ)⁻¹ * (structuralWeight bits * rankLaw.mass r)) *
        Pins.ind E (sampleEquiv.symm (d,bits,r)) = _
      rw [show Pins.ind E (sampleEquiv.symm (d,bits,r)) =
        Pins.ind (fun r => E (sampleEquiv.symm (d,bits,r))) r from rfl]
      ring

theorem structuralProbability_eq_sum (F : Structural h V → Prop) :
    productProbability fair.mass h F =
      ∑ bits : Structural h V, structuralWeight bits * Pins.ind F bits := by
  unfold productProbability
  apply Finset.sum_congr
  · have all {A : Type} (p q : Fintype A) : @Finset.univ A p = @Finset.univ A q :=
      Finset.ext fun x => iff_of_true (@Finset.mem_univ A p x) (@Finset.mem_univ A q x)
    exact all _ _
  intro bits _
  rfl

/-- The structural marginal at each depth is its original fair law. -/
theorem structural_probability (F : Fin (4*cap) → Structural h V → Prop) :
    (pins positive rankLaw).prob (fun x => F (depth x) (history x)) =
    ∑ d : Fin (4*cap), ((4*cap : ℕ) : ℝ)⁻¹ * productProbability fair.mass h (F d) := by
  rw [probability_eq]
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  rw [structuralProbability_eq_sum]
  apply Finset.sum_congr rfl
  intro bits _
  have ind (r : Ranks h V Site) : Pins.ind (fun x =>
      F (depth (sampleEquiv.symm (d,bits,x))) (history (sampleEquiv.symm (d,bits,x)))) r = Pins.ind (F d) bits := rfl
  unfold Pins.prob
  rw [rankLaw.mean_congr ind,rankLaw.mean_const]


/-- The common permission coordinates of a table with fixed layers. -/
abbrev TableSites (layer : V → ℕ) := ↥((Finset.univ : Finset V).image (fun v => layer v / 3))

/-- At the last cutoff, the rank law depends only on the set of named keys
and the fixed site labels. Every completed board on this table uses it. -/
def manuscriptRanks (C B : ℕ) (large : 2 ≤ B) :
    Pins (V ⊕ Site) (RankGrid.Coordinate V Site (rounds C)) := by
  have zp : 0 < (B:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (Nat.zero_lt_two.trans_le large))
  have zl : (B:ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (inv_pos.mp zp)).mpr (by exact_mod_cast ((by norm_num : 1 ≤ 2).trans large))
  let t := target (C:=C) (B:ℝ)⁻¹ 0
  exact (manuscriptGrid C B large).law (fun _ => t)
    (fun _ => pow_pos zp _) (fun _ => pow_le_one₀ zp.le zl)
    (rounds C) (Nat.le_succ _) (manuscriptGrid_pos C B large _ le_rfl)

theorem manuscriptRanks_board {slots : ℕ} (G : Board V slots) (C B : ℕ) (large : 2 ≤ B) :
    manuscriptRanks (V:=V) (Site:=G.Site) C B large = G.manuscriptRankLaw C B large (rounds C) le_rfl := rfl

end HirschJournal.AppendixA2.WindowExperiment
