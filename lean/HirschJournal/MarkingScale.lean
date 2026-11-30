import HirschJournal.GoodRoot
import HirschJournal.WindowArea
import HirschJournal.WindowExperiment

/-!
# A common experiment at the manuscript parameters (Appendix A.5)

A scale fixes the number of sites, the merger history, the number of slots,
and the number of inspected words. Consequently every width at this scale
uses the identical distribution on finite names, structural bits, ranks
and permissions.
-/

noncomputable section
open Classical

namespace HirschJournal.NativeStates.TermLegs

open HirschJournal.Marking Board HirschJournal.AppendixA2 HirschJournal.GateParameters

structure MarkingScale where
  C : ℕ
  base : ℕ
  positive : 0 < C
  large : 2 ≤ base
  screens : ∀ j < rounds C, (base:ℝ)⁻¹ * roundCoefficient C j ≤ 1/32

namespace MarkingScale

variable (z : MarkingScale)

abbrev height := rounds z.C
abbrev sites := (width z.C z.base)^z.height
abbrev last : Fin z.height := ⟨z.height-1,Nat.sub_lt (by have := z.positive; unfold height rounds; positivity) (by decide)⟩
abbrev budgetE := budget z.C z.last.val+3
abbrev survival : ℝ := (1/2)^((cutSize z.C+2)*z.height)
abbrev allowance := z.survival/8
abbrev slots := ⌈z.allowance⁻¹⌉₊

theorem allowance_pos : 0 < z.allowance := by unfold allowance survival; positivity

theorem slot_bound : 1 ≤ z.allowance*(z.slots:ℝ) := by
  calc
    1 = z.allowance*z.allowance⁻¹ := (mul_inv_cancel₀ z.allowance_pos.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) z.allowance_pos.le

def settings : GateSettings z.height where
  grid := manuscriptGrid z.C z.base z.large
  permit := target (C:=z.C) (z.base:ℝ)⁻¹ 0
  positive := by have nz : 0 < (z.base:ℝ) := by exact_mod_cast (by have := z.large; omega : 0 < z.base)
                 exact pow_pos (inv_pos.mpr nz) _
  permitted := by
    have b : (1:ℝ) ≤ z.base := by exact_mod_cast (by have := z.large; omega : 1 ≤ z.base)
    exact pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ b)
  cutoffs := manuscriptGrid_pos z.C z.base z.large
  width := width z.C z.base
  K := cutSize z.C
  β := budget z.C
  α := alpha (C:=z.C) (z.base:ℝ)⁻¹
  target := target (C:=z.C) (z.base:ℝ)⁻¹

abbrev cap := inspectionSize z.settings z.sites z.slots z.last z.budgetE
abbrev cap_positive : 0 < z.cap := inspectionSize_pos z.settings z.last z.budgetE
abbrev Vertex := Table z.sites z.slots z.cap
abbrev Site := TableSites z.sites z.slots z.cap
abbrev Rank := RankValues z.sites z.slots z.cap z.height
abbrev Outcome := WindowExperiment.Outcome z.cap z.height z.Vertex z.Site
abbrev rankLaw := WindowExperiment.manuscriptRanks (V:=z.Vertex) (Site:=z.Site) z.C z.base z.large
abbrev law := WindowExperiment.pins z.cap_positive z.rankLaw
abbrev measure := WindowExperiment.finiteLaw z.cap_positive z.rankLaw

def structureOf (x : z.Outcome) : Structural z.sites z.slots z.cap z.height :=
  ⟨WindowExperiment.depth x,WindowExperiment.history x⟩

def defaultRank : z.Rank
  | .inl _ => (0 : Fin (z.height+1))
  | .inr _ => false

def outcome (d : Fin (4*z.cap)) (bits : Fin z.height → Option z.Vertex → Bool) (r : z.Rank) : z.Outcome :=
  WindowExperiment.sampleEquiv.symm (d,bits,r)

variable {n : ℕ} {w : Block n z.sites} (B : Boundaries w)

abbrev keep := B.fullKeep z.settings z.last z.law z.allowance z.structureOf
abbrev limited : ListBudget (Boundaries.micro w) (z.keep B) z.slots :=
  B.fullBudget z.settings z.last z.law z.allowance z.structureOf z.allowance_pos z.slot_bound

abbrev draw (x : z.Outcome) := B.decisions z.settings z.last z.law z.allowance z.structureOf x (WindowExperiment.ranks x)

def lives (a : Node n) (x : z.Outcome) := (B.witnessData z.settings z.last z.law z.allowance z.structureOf a).survives x

theorem lives_congr (a : Node n) (x y : z.Outcome) (same : z.structureOf x = z.structureOf y) :
    z.lives B a x ↔ z.lives B a y := by
  unfold lives
  rw [B.survives_eq,B.survives_eq]
  unfold Boundaries.predict
  rw [same]

theorem missed (a : Node n) (mid : Boundaries.micro w a.layer) (d : Bool) :
    z.law.prob (fun x => z.lives B a x ∧ ¬∃ b ∈ witnesses (Boundaries.micro w) (z.keep B) d a, z.lives B b x) ≤ z.allowance := by
  have eq : z.keep B = retained (Boundaries.micro w) z.law (z.lives B) z.allowance := by
    funext d v; exact compiled_keep _ _ _ _ _ _
  rw [eq]
  exact missed_witness _ _ _ _ z.allowance_pos.le mid d

end MarkingScale
end HirschJournal.NativeStates.TermLegs
