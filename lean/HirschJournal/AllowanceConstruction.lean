import HirschJournal.NativeHeadline

/-!
# The constructed system at variable allowance (Appendix B)

The single-call geometry is the actual numerical scheduler at the supplied
accuracy. The same allowance is used in each physical, clock, and resource
crossing through the entire recursive stage.
-/

noncomputable section

namespace HirschJournal.StageBudget

open NativeStates

/-- Appendix B, “Allowing moves in a face”. Whenever the common numerical
budget fits in `Q`, the constructed system has the asserted dimension and row
bounds and every full-input episode costs `N^k` at the prescribed allowance. -/
theorem allowance_hard_system {r : ℕ} (numbers : AccuracyNumbers r) (hr : 2 ≤ r)
    (k R e J : ℕ) (hR : 0 < R) :
    let V := Fintype.card numbers.labels
    let Q := numbers.L^e
    let h := (R+1)*e
    let N := Q^R
    let P := N*Q
    let U := commonBudgetAt J V h (k*R) numbers.extraBudget numbers.signalBudget
      (numbers.ordinaryBudget+2*V)
    U ≤ Q → ∃ s : System (Fin 1) 0,
      s.Hard (fullEpisode (N := N)) (N^k) J ∧
      1+Fintype.card s.Coord ≤ 1+U ∧
      Fintype.card s.Row ≤ (stage R h V k ⟨0,1⟩).rows P Q U := by
  dsimp only
  let V := Fintype.card numbers.labels
  let Q := numbers.L^e
  let h := (R+1)*e
  let N := Q^R
  let P := N*Q
  let U := commonBudgetAt J V h (k*R) numbers.extraBudget numbers.signalBudget
    (numbers.ordinaryBudget+2*V)
  intro room
  have vpos : 1 ≤ V := Fintype.card_pos_iff.mpr inferInstance
  have qpos : 1 ≤ Q := Nat.pow_pos (by have := numbers.large; omega)
  have ppos : 1 ≤ P := Nat.mul_pos (Nat.pow_pos qpos) qpos
  have capacity : numbers.L^h = P := by
    dsimp [P,N,Q,h]
    rw [Nat.mul_comm (R+1) e, pow_mul, pow_succ]
  let shape := stage R h V k ⟨0,1⟩
  have demand : shape.demandAt J V N N ≤ P :=
    (stage_demandAt vpos hR (le_refl (k*R))).trans (Nat.mul_le_mul_left N room)
  have geometry := geometry_from_numerical_queries (allowance := J) (h := h) numbers hr qpos
    (query_row_count numbers hr) (fullEpisode (N := N)) (fullEpisodes_separated N)
  rw [capacity] at geometry
  obtain ⟨s, built, hard⟩ := build_of_geometry_at (R := R) qpos fullEpisode
    (fullEpisodes_separated N) geometry k (Fin 1) 0 N fullEpisode
    (fullEpisodes_separated N) (by simpa only [Fintype.card_fin] using demand)
  have actual : BuiltAt J V h numbers.extraBudget numbers.signalBudget
      (numbers.ordinaryBudget+2*V) P Q shape s := by simpa only [Fintype.card_fin] using built
  have fit : shape.Fits h V (k*R) (k*R) :=
    stage_fits vpos hR k 0 ⟨0,1⟩ (by omega) (Signature.initial_within h V)
  let K := (J+1)^(2^(k*R))
  let A := K*coordFactor V h (k*R)
  have hA : 1 ≤ A := Nat.mul_pos (Nat.pow_pos (by omega)) (factor_pos vpos)
  have coord : Fintype.card s.Coord ≤ A := actual.coordinatesAt.trans
    ((fit.coordsAt_le J).trans (Nat.mul_le_mul_left K (coords_le_factor vpos fit)))
  have toBudget : A ≤ U := by
    rw [show U = _ from commonBudgetAt_eq J V h (k*R) numbers.extraBudget numbers.signalBudget
      (numbers.ordinaryBudget+2*V)]
    have power : A ≤ A^(6+k*R) :=
      (pow_one A).symm.le.trans (Nat.pow_le_pow_right hA (by omega))
    exact (power.trans (Nat.le_mul_of_pos_left _ (by omega))).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  exact ⟨s, hard, Nat.add_le_add_left (coord.trans toBudget) 1, actual.rowsAt vpos ppos fit le_rfl⟩

end HirschJournal.StageBudget
