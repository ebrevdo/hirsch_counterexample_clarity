import HirschJournal.InstalledFloors

/-!
# Foreign-block lower bounds for the actual ordinary rows

The required lower bound is supplied by an individual floor at every
coordinate the row uses. The earlier floors come from actual already
installed rows. The current floors come from authored rows at the
current probe. Neither choice depends on the new multiplier.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler.Layout.Panel

open _root_.HirschJournal.Scheduler.Localization

variable {Client L C Alpha T P : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype P]
variable {ms : List (ModulePlacement Client L C Alpha)}
variable (panel : Panel (T := T) (P := P) ms) (fallback : L)

omit [DecidableEq Client] [Fintype Client] [Fintype L] [Fintype C] in
private theorem height_direction_nonnegative (ownerHeight : Client → ℕ) (height : ℕ)
    (i : Coordinate Client L C) : 0 ≤ heightDirection ownerHeight height i := by
  obtain ⟨client,slot⟩ := i
  by_cases he : ownerHeight client = height <;> cases slot <;> norm_num [heightDirection, he]

omit [DecidableEq Client] [Fintype Client] [Fintype L] [Fintype C] in
private theorem height_direction_pos (ownerHeight : Client → ℕ) (i : Coordinate Client L C) :
    0 < heightDirection ownerHeight (ownerHeight i.1) i := by
  obtain ⟨client,slot⟩ := i
  cases slot <;> norm_num [heightDirection]

omit [Fintype P] in
/-- A row from this height cannot have a positive coefficient at any
later coordinate. This is the upstream-translation property of the
actual subtree normals. -/
theorem positive_coefficient_height (ownerHeight : Client → ℕ)
    (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (height : ℕ) (r : panel.Authored fallback height)
    (i : PointCoord (ms := ms)) (active : 0 < coefficient (panel.normal fallback height r) i) :
    ownerHeight i.val.1 ≤ height := by
  by_contra! later
  have hz := panel.later_shift_zero fallback ownerHeight owner later r
  rw [← evaluate_coefficient] at hz
  unfold evaluate at hz
  have hpos : 0 < ∑ j : PointCoord (ms := ms),
      coefficient (panel.normal fallback height r) j * heightDirection ownerHeight (ownerHeight i.val.1) j.val :=
    (Finset.sum_pos_iff_of_nonneg (fun j _ => mul_nonneg
      (coefficient_nonnegative _ (panel.normal_nonnegative fallback height r) j)
      (height_direction_nonnegative ownerHeight _ _))).mpr
      ⟨i,Finset.mem_univ _,mul_pos active (height_direction_pos ownerHeight i.val)⟩
  linarith

omit [Fintype P] in
/-- The required foreign lower estimate is independent of the multiplier
chosen at this height. No geometric boundedness assumption is used. -/
theorem foreign_lower_exists {height : ℕ} (prior : OwnedStage panel fallback height)
    {blocksCount : ℕ} (blocks : Blocks blocksCount)
    (block : P → Fin blocksCount)
    (inBlock : ∀ p, panel.time p ∈ Icc (blocks.lower (block p)) (blocks.upper (block p)))
    (ownerHeight : Client → ℕ) (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (test : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.testWeight t i)
    (signal : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.signalWeight t i)
    (support : panel.Authored fallback height → ℝ →ᵃ[ℝ] ℝ) :
    let d := panel.heightRows fallback prior.installed blocks height block inBlock ownerHeight owner test signal
      (prior.old_unchanged ownerHeight owner) support
    ∃ lower : panel.Authored fallback height → P → ℝ, ∀ r p y, d.native p y →
      lower r p ≤ evaluate (coefficient (panel.normal fallback height r)) y := by
  classical
  let d := panel.heightRows fallback prior.installed blocks height block inBlock ownerHeight owner test signal
    (prior.old_unchanged ownerHeight owner) support
  have hFloorAt (p : P) (i : PointCoord (ms := ms)) :
      ∃ lower : ℝ, ownerHeight i.val.1 ≤ height → ∀ y, d.native p y → lower ≤ y i := by
    by_cases h : ownerHeight i.val.1 ≤ height
    · obtain ⟨t,⟨m,hm,hid,ht⟩,source,hp,hn⟩ := panel.authored_floor fallback p i
      have howner : ownerHeight i.val.1 = t := by
        rw [← hid, owner m hm, ht]
      rw [howner] at h
      rcases lt_or_eq_of_le h with below | rfl
      · obtain ⟨row, eq⟩ := prior.present t below source
        refine ⟨(prior.installed.rows row).bound (panel.time p),fun _ y hy => ?_⟩
        have hh := hy.1 row
        change (prior.installed.rows row).bound (panel.time p) ≤
          evaluate (prior.installed.rows row).coefficients y at hh
        rw [eq, evaluate_coefficient, hn] at hh
        exact hh
      · refine ⟨support source (panel.time p),fun _ y hy => ?_⟩
        have hh := hy.2 source hp
        change support source (panel.time p) ≤ evaluate (coefficient (panel.normal fallback t source)) y at hh
        rw [evaluate_coefficient, hn] at hh
        exact hh
    · exact ⟨0, fun h' _ _ => False.elim (h h')⟩
  choose lows hlows using hFloorAt
  refine ⟨fun r p => evaluate (coefficient (panel.normal fallback height r)) (lows p), ?_⟩
  intro r p y hay
  apply Finset.sum_le_sum
  intro i _
  by_cases h : 0 < coefficient (panel.normal fallback height r) i
  · exact mul_le_mul_of_nonneg_left
      (hlows p i (panel.positive_coefficient_height fallback ownerHeight owner height r i h) y hay)
      h.le
  · have hzero := le_antisymm (le_of_not_gt h)
      (coefficient_nonnegative _ (panel.normal_nonnegative fallback height r) i)
    rw [hzero,zero_mul,zero_mul]

/-- Installation of one actual height has only the authored equality
and the within-block affine support estimates left to check. The
foreign bounds and all inherited rows are supplied internally. -/
def add_with_supports {height : ℕ} (prior : ExactStage panel fallback height)
    {blocksCount : ℕ} (blocks : Blocks blocksCount)
    (block : P → Fin blocksCount)
    (inBlock : ∀ p, panel.time p ∈ Icc (blocks.lower (block p)) (blocks.upper (block p)))
    (ownerHeight : Client → ℕ) (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (test : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.testWeight t i)
    (signal : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.signalWeight t i)
    (support : panel.Authored fallback height → ℝ →ᵃ[ℝ] ℝ)
    (κ : ℝ) (κ_nonneg : 0 ≤ κ)
    (sameBlock :
      let data := panel.heightRows fallback prior.stage.installed blocks height block inBlock ownerHeight owner test signal
        (prior.stage.old_unchanged ownerHeight owner) support
      ∀ r p, r.1 ≠ p → block r.1 = block p → ∀ y, data.native p y →
        support r (panel.time p) ≤ evaluate (coefficient (panel.normal fallback height r)) y)
    (authoring : ∀ r : panel.Authored fallback height,
      support r (panel.time r.1) = panel.authoredBound fallback height r +
        panel.normal fallback height r (prior.stage.installed.offset r.1)) :
    ExactStage panel fallback (height+1) := by
  let existsLower := panel.foreign_lower_exists fallback prior.stage blocks block inBlock
    ownerHeight owner test signal support
  exact prior.add panel fallback blocks block inBlock ownerHeight owner test signal support κ κ_nonneg
    (Classical.choose existsLower)
    ⟨(fun r p hsame y feasible => by
      by_cases h : r.1 = p
      · exact feasible.2 r h
      · exact sameBlock r p h hsame y feasible),
      (fun r p _ y feasible => Classical.choose_spec existsLower r p y feasible)⟩
    authoring

end HirschJournal.Scheduler.Layout.Panel
