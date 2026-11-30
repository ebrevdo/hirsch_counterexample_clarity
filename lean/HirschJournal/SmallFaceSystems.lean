import HirschJournal.AllowanceConstruction
import HirschJournal.AllowanceReserve
import HirschJournal.Counterexample

/-!
# The small-dimensional hard systems of Appendix B

Choose the numerical data before the scale. At each sufficiently large power
of the alphabet, the allowance can be chosen after the scale, retaining the
uniform dimension and row bounds.
-/

open Filter

namespace HirschJournal.StageBudget

/-- Appendix B, allowing moves in a face. The rate `η` controls the number of
rows, `ξ` the dimension, and `ρ` the allowed growth of the transverse kernel.
The stage depth `R` can be chosen before the accuracy and the alphabet. -/
theorem small_face_systems (k R : ℕ) (hR : 0 < R) {ξ η : ℝ} (hd : 0 < ξ)
    (rowExp : (k:ℝ)+2 ≤ R*η) :
    ∃ (L : ℕ) (ρ : ℝ), 2 ≤ L ∧ 0 < ρ ∧ ∀ᶠ e : ℕ in atTop,
      ∀ J : ℕ, let N := (L^e)^R
      (J:ℝ) ≤ (N:ℝ)^ρ → ∃ s : System (Fin 1) 0,
        ((1 + Fintype.card s.Coord : ℕ):ℝ) ≤ (N:ℝ)^ξ ∧
        ((Fintype.card s.Row + 3 : ℕ):ℝ) ≤ (N:ℝ)^(1+η) ∧
        ∀ (part : Passage) (path : s.Path part J),
          part.Crosses path.time ⟨0,1,zero_lt_one⟩ → N^(k+1) ≤ part.breakCount path.breaks := by
  obtain ⟨r,hr,ρ,hρ,rates⟩ := choose_allowance_rates k R hR hd
  obtain ⟨num,_⟩ := arbitrarily_large_numerical_states hr 0
  let V := Fintype.card num.labels
  have bounds := allowance_reserves (extra := num.extraBudget) (signal := num.signalBudget)
    (ordinary := num.ordinaryBudget+2*V) num.large hρ num.budget rowExp rates
  refine ⟨num.L,ρ,num.large,hρ,?_⟩
  filter_upwards [bounds] with e he
  intro J
  dsimp only
  intro small
  obtain ⟨room,coords,rows⟩ := he J small
  obtain ⟨s,hard,hc,hr⟩ := allowance_hard_system num hr k R e J hR room
  refine ⟨s,(by exact_mod_cast hc : ((1+Fintype.card s.Coord:ℕ):ℝ) ≤ _).trans coords,
    (by exact_mod_cast Nat.add_le_add_right hr 3 : ((Fintype.card s.Row+3:ℕ):ℝ) ≤ _).trans rows,?_⟩
  intro part path crosses
  have cost := System.charge_full hard (fun {_ _} ne =>
    ((fullEpisodes_separated _) ne).imp LT.lt.le LT.lt.le) path crosses.2
  simpa only [pow_succ'] using cost

end HirschJournal.StageBudget
