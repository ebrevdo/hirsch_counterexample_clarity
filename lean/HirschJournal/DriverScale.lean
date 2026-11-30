import HirschJournal.ResourceWindow

/-!
# A single polygon scale for the two whole input systems (§3)

First bound every row on the capped clock interval, every tangent height and
every reciprocal of a positive resource coefficient. Then choose the polygon
scale. The same choice handles tangent separation, endpoint inactivity, and
all the red slacks in all the probe bands.
-/

noncomputable section

open Set

namespace HirschJournal.FixedPolygon

/-- §3. All estimates used by the clock and resource passages hold at one
positive scale determined by the input rows and the previously fixed caps
and scheduler tolerances. -/
theorem choose_driver_scale {Γ Δ : Type} {h d : ℕ} (clock : System Γ h) (resource : System Δ d)
    (Q : ℕ) (qpos : 0 < Q) (cap δ η : ℝ) (room : 0 < δ) (gap : 0 < η) :
    ∃ (C T B ε : ℝ), 0 ≤ C ∧ 0 ≤ B ∧ 0 < ε ∧ ε ≤ 1 ∧
      (∀ r j, j ≤ 3*Q → ∀ w, |w| ≤ cap → |(clock.rows r).bound (1/2+4*(w-(j:ℝ)))| ≤ C) ∧
      (∀ r j, j ≤ 3*Q → ∀ w, |w| ≤ cap → |(resource.rows r).bound (1/2+4*(w-(j:ℝ)))| ≤ C) ∧
      (∀ j, j ≤ 3*Q → ∀ w, |w| ≤ cap → |tangent Q j w| ≤ T) ∧
      (∀ r i, 0 < (resource.rows r).coefficients i → ((resource.rows r).coefficients i)⁻¹ ≤ B) ∧
      (∀ r, |4*ε*(clock.rows r).bound.linear 1| ≤ 1/8) ∧
      (∀ r, |4*ε*(resource.rows r).bound.linear 1| ≤ 1/8) ∧
      2*ε*C < 1/8 ∧ (23/20 : ℝ)*(2*ε*C) < 1/(80*(Q:ℝ)) ∧
      ε*(cap+1) ≤ η ∧ ε*(T+2*cap) < δ ∧ ε*(T+1+C*B) < δ := by
  let bounds : clock.Row ⊕ resource.Row → ℝ →ᵃ[ℝ] ℝ :=
    Sum.elim (fun r => (clock.rows r).bound) (fun r => (resource.rows r).bound)
  obtain ⟨C,cp,all⟩ := bound_row_values bounds Q cap
  obtain ⟨T,_,tangents⟩ := bounded_tangents Q cap
  obtain ⟨B,bp,recip⟩ := bound_reciprocals resource.rows
  let budget := max (cap+1) (max (T+2*cap) (T+1+C*B))
  obtain ⟨ε,eps,small⟩ := choose_window_scale (fun r => (bounds r).linear 1) Q qpos C budget (min δ η)
    (lt_min room gap)
  obtain ⟨atMost,slopes,shift,sep,red⟩ := small ε eps le_rfl
  have scale {a : ℝ} (le : a ≤ budget) := (mul_le_mul_of_nonneg_left le eps.le).trans_lt red
  exact ⟨C,T,B,ε,(by linarith),(by linarith),eps,atMost,fun r => all (.inl r),fun r => all (.inr r),
    tangents,recip,fun r => slopes (.inl r),fun r => slopes (.inr r),shift,sep,
    ((scale (le_max_left ..)).le.trans (min_le_right ..)),
    (scale ((le_max_left ..).trans (le_max_right ..))).trans_le (min_le_left ..),
    (scale ((le_max_right ..).trans (le_max_right ..))).trans_le (min_le_left ..)⟩

end HirschJournal.FixedPolygon
