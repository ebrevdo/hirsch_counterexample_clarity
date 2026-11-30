import HirschJournal.PacketDirections

/-!
# Clock-window row equations

In §3 the target clock moves, while the idle clock and red representatives
stay fixed. The polygon expansions read the target entries with their
original input coefficients. The cap expansion uses only idle entries.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.FixedPolygon

variable {allowance : ℕ}

/-- The target corresponding to the early or late clock window. -/
def clockTarget (late : Bool) : Target := if late then .clockC else .clockA

def capDenominator (late : Bool) (Q j : ℕ) : ℝ :=
  if late then 1 + slope Q j else 1 - slope Q j

def idleClockCoefficient (late : Bool) (Q j : ℕ) : ℝ :=
  if late then 1 - slope Q j else 1 + slope Q j

/-- §3, the clock cap inequality after choosing its two idle entries. -/
def clockCapExpansion {A : Type*} [AddCommGroup A] [Module ℝ A]
    (late : Bool) (Q j : ℕ) (cap : ℝ) (idleClock idleResource : A →ᵃ[ℝ] ℝ) : A →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ A (cap + interceptMagnitude Q j / capDenominator late Q j) +
    (idleClockCoefficient late Q j / capDenominator late Q j) • idleClock +
    (capDenominator late Q j)⁻¹ • idleResource

/-- At the idle minima, the cap expansion has exactly the intended slack. -/
theorem clockCapExpansion_eq_slack {A : Type*} [AddCommGroup A] [Module ℝ A]
    (late : Bool) (Q j : ℕ) (cap : ℝ) (idleClock idleResource : A →ᵃ[ℝ] ℝ)
    (p : A) (minima : Minima)
    (hclock : idleClock p = if late then minima.a else minima.c)
    (hresource : idleResource p = minima.resource) :
    clockCapExpansion late Q j cap idleClock idleResource p =
      cap - (clockTarget late).idleTarget Q j minima := by
  change cap + interceptMagnitude Q j / capDenominator late Q j +
    (idleClockCoefficient late Q j / capDenominator late Q j) * idleClock p +
    (capDenominator late Q j)⁻¹ * idleResource p = _
  rw [hclock, hresource]
  cases late <;> simp [clockTarget, Target.idleTarget, capDenominator, idleClockCoefficient, div_eq_mul_inv]
  all_goals ring

/-- The cap expansion has zero velocity when the two idle entries are fixed. -/
theorem clockCapExpansion_direction {A X : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup X] [Module ℝ X]
    (late : Bool) (Q j : ℕ) (cap : ℝ) (idleClock idleResource : A →ᵃ[ℝ] ℝ)
    (embed : X →ₗ[ℝ] A) (hc : idleClock.linear.comp embed = 0)
    (hr : idleResource.linear.comp embed = 0) :
    (clockCapExpansion late Q j cap idleClock idleResource).linear.comp embed = 0 := by
  simp [clockCapExpansion, LinearMap.add_comp, LinearMap.smul_comp, hc, hr]

/-- §3, clock normal equation. Change only the retained target coordinates
by the prescribed scale. A surviving tight expansion has the input
normal on those coordinates, multiplied by that scale. -/
theorem clock_packet_direction {I A : Type*} [Fintype I]
    [AddCommGroup A] [Module ℝ A]
    (late : Bool) (Q j : ℕ) (ε : ℝ) (row : BlockingRow I)
    (U : Set I) [Fintype U]
    {E : I ⊕ Fin 3 → Type*} (affineEntry : ∀ k, E k → A →ᵃ[ℝ] ℝ)
    (choice : ∀ k, E k) (embed : (U → ℝ) →ₗ[ℝ] A)
    (hclock : ∀ k : Fin 3, (clockTarget late).packetWeights Q j ε row (.inr k) ≠ 0 →
      (affineEntry (.inr k) (choice (.inr k))).linear.comp embed = 0)
    (htarget : ∀ i : U, (affineEntry (.inl i.val) (choice (.inl i.val))).linear.comp embed =
      ε • LinearMap.proj i)
    (homitted : ∀ i ∉ U, (affineEntry (.inl i) (choice (.inl i))).linear.comp embed = 0) :
    ((clockTarget late).packetExpansion Q j ε row affineEntry choice).linear.comp embed =
      ε • row.normalOn U := by
  classical
  rw [Target.packetExpansion, weightedExpansion, AffineMap.add_linear, AffineMap.const_linear,
    zero_add, affine_sum_linear]
  simp only [AffineMap.smul_linear]
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Fintype.sum_sum_type]
  have hidle : ∑ k : Fin 3, (clockTarget late).packetWeights Q j ε row (.inr k) *
      (affineEntry (.inr k) (choice (.inr k))).linear (embed z) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : (clockTarget late).packetWeights Q j ε row (.inr k) = 0
    · simp [hk]
    · have he : (affineEntry (.inr k) (choice (.inr k))).linear (embed z) = 0 :=
        congrFun (congrArg DFunLike.coe (hclock k hk)) z
      simp [he]
  rw [hidle, add_zero]
  simp only [Target.packetWeights, Sum.elim_inl, BlockingRow.normalOn, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  let f i := row.coefficients i * (affineEntry (.inl i) (choice (.inl i))).linear (embed z)
  have hterm (i : I) : (affineEntry (.inl i) (choice (.inl i))).linear (embed z) =
      if hi : i ∈ U then ε * z ⟨i, hi⟩ else 0 := by
    by_cases hi : i ∈ U
    · have h := congrFun (congrArg DFunLike.coe (htarget ⟨i, hi⟩)) z
      simpa [hi, smul_eq_mul] using h
    · have h := congrFun (congrArg DFunLike.coe (homitted i hi)) z
      simpa [hi] using h
  have hzero (i : I) (hi : i ∉ U) : f i = 0 := by
    simp [f, hterm, hi]
  change (∑ i, f i) = ∑ i : U, ε * (row.coefficients i.val * z i)
  rw [← Finset.sum_subset (Finset.subset_univ U.toFinset)
    (fun i _ hi => hzero i (by simpa using hi)), ← Finset.sum_set_coe U]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [f]
  rw [hterm]
  simp [i.property]
  ring

/-- §3, clock transfer. The extension by zero and scaling of the retained
target directions embeds the restricted input kernel into the tight
outer kernel. -/
theorem clock_kernel_le {I R A Y : Type*} [Fintype I]
    [AddCommGroup Y] [Module ℝ Y] [Module.Finite ℝ Y]
    (rows : R → BlockingRow I) (reading : Point I) (U : Set I) [Fintype U]
    (ε : ℝ) (normal : A → Y →ₗ[ℝ] ℝ) (embed : (U → ℝ) →ₗ[ℝ] Y)
    (hinjective : Function.Injective embed)
    (forms : ∀ a, (normal a).comp embed = 0 ∨ ∃ row ∈ tightSupported rows U reading,
      (normal a).comp embed = ε • (rows row).normalOn U) :
    Module.finrank ℝ (restrictedKernel rows U reading) ≤
      Module.finrank ℝ ↥(⨅ a, LinearMap.ker (normal a)) := by
  let inner := restrictedKernel rows U reading
  let outer := ⨅ a, LinearMap.ker (normal a)
  have hmember (z : inner) : embed z.val ∈ outer := by
    refine (Submodule.mem_iInf _).mpr fun a => LinearMap.mem_ker.mpr ?_
    change ((normal a).comp embed) z.val = 0
    rcases forms a with hzero | ⟨r, hr, heq⟩
    · rw [hzero, LinearMap.zero_apply]
    · have hz : (rows r).normalOn U z.val = 0 :=
        LinearMap.mem_ker.mp
          ((iInf_le (fun q : tightSupported rows U reading => LinearMap.ker ((rows q).normalOn U))
            ⟨r, hr⟩) z.property)
      rw [heq, LinearMap.smul_apply, hz, smul_zero]
  let lift := (embed.domRestrict inner).codRestrict outer hmember
  exact LinearMap.finrank_le_finrank_of_injective (f := lift) fun _ _ heq =>
    Subtype.ext (hinjective (congrArg Subtype.val heq))

/-- The early target clock is strictly above its individual floor inside
its window. -/
theorem early_clock_floor_strict (minima : Minima) {floorA floorC : ℝ}
    (hfloor : floorC ≤ minima.c) (htime : floorA = floorC)
    (hwindow : 0 < minima.horizontal) :
    floorA < minima.a := by
  unfold Minima.horizontal at hwindow
  linarith

/-- The late target clock is strictly above its individual floor inside
its window. -/
theorem late_clock_floor_strict (minima : Minima) {floorA floorC maximum : ℝ}
    (hfloor : floorA ≤ minima.a) (htime : floorA - floorC = maximum)
    (hwindow : minima.horizontal < maximum) :
    floorC < minima.c := by
  unfold Minima.horizontal at hwindow
  linarith

/-- §3, endpoint activity. If no supported tight row can see the
retained clock coordinates while the minimum is above its floor, the
kernel bound forces the floor to be attained. -/
theorem clock_floor_attained_of_unseen {U A Y : Type*} [Fintype U]
    [AddCommGroup Y] [Module ℝ Y] [Module.Finite ℝ Y]
    (normal : A → Y →ₗ[ℝ] ℝ) (embed : (U → ℝ) →ₗ[ℝ] Y)
    (hinjective : Function.Injective embed) {limit : ℕ}
    (hkernel : Module.finrank ℝ ↥(⨅ a, LinearMap.ker (normal a)) ≤ limit)
    (hlarge : limit < Fintype.card U) {floor minimum : ℝ} (hfloor : floor ≤ minimum)
    (hfree : floor < minimum → ∀ a, (normal a).comp embed = 0) : minimum = floor := by
  by_contra hne
  have habove := lt_of_le_of_ne hfloor (Ne.symm hne)
  let kernel := ⨅ a, LinearMap.ker (normal a)
  have hmember (z : U → ℝ) : embed z ∈ kernel := by
    refine (Submodule.mem_iInf _).mpr fun a => LinearMap.mem_ker.mpr ?_
    change ((normal a).comp embed) z = 0
    rw [hfree habove a, LinearMap.zero_apply]
  let lift := embed.codRestrict kernel hmember
  have hdim := LinearMap.finrank_le_finrank_of_injective (f := lift)
    (fun _ _ heq => hinjective (congrArg Subtype.val heq))
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  exact hlarge.not_ge (hdim.trans hkernel)

/-- The zero floors of the reading and the cap for any extra constant
entry put the outer point above the tangent. The set `extras` is the
singleton cap entry for a clock and empty for the resource. -/
theorem Target.above_tangent_of_read_floors {I : Type*} (target : Target)
    {Q j : ℕ} (hj : 0 < j) (hindex : j ≤ 3 * Q)
    (minima : Minima) (entry : I → ℝ) (extras : Set ℝ) {ε : ℝ} (hε : 0 < ε)
    (hminimum : IsLeast (Set.range entry ∪ extras) (target.value minima))
    (hfloors : ∀ i, 0 ≤ (target.read Q j minima entry ε).2 i)
    (hcap : ∀ e ∈ extras,
      target.value (target.lower minima (target.displacement Q j minima)) ≤ e) :
    tangent Q j minima.horizontal ≤ minima.vertical := by
  let u := target.displacement Q j minima
  let d := target.value (target.lower minima u)
  have hr (i : I) : d ≤ entry i := by
    have hb : 0 ≤ (entry i - d) / ε := hfloors i
    rcases div_nonneg_iff.mp hb with ⟨h, _⟩ | ⟨_, h⟩
    · exact sub_nonneg.mp h
    · exact False.elim (hε.not_ge h)
  have hmin : d ≤ target.value minima := by
    rcases hminimum.1 with ⟨i, he⟩ | h
    · rw [← he]
      exact hr i
    · exact hcap _ h
  have hd : d = target.value minima - u := target.lower_value minima u
  have hu : 0 ≤ u := by linarith
  have hp := target.denominator_pos hj hindex
  have he : u * (1 - target.sign * slope Q j) = minima.vertical - tangent Q j minima.horizontal :=
    div_mul_cancel₀ _ hp.ne'
  exact sub_nonneg.mp (he ▸ mul_nonneg hu hp.le)

universe u

/-- A qualifying selected packet has a tight row as soon as every viable
set contains more coordinates than the transverse allowance. That row gives the uniform displacement
bound needed to straddle the input time slab in a clock window. -/
theorem Target.displacement_lt_of_qualifies {I Γ : Type u} {R : Type*} [Fintype I]
    {H : ℕ} {roots : List (Request I Γ H)} {rows : R → BlockingRow I}
    (target : Target) {Q j : ℕ} (hj : 0 < j) (hindex : j ≤ 3 * Q)
    (minima : Minima) (entry : I → ℝ) {ε C : ℝ} (hε : 0 < ε)
    (hnorm : ∀ r, ∑ i, (rows r).coefficients i = 1)
    (hsmall : ∀ r, |4 * ε * (rows r).bound.linear 1| ≤ 1/8)
    (habove : tangent Q j minima.horizontal ≤ minima.vertical)
    (hmin : ∀ i, target.value minima ≤ entry i)
    (hbound : ∀ r, |(rows r).bound (rawTime j minima)| ≤ C)
    (hscale : 2 * ε * C < 1/8)
    (hlarge : ∀ (U : Set I) [Fintype U], Viable roots U → allowance < Fintype.card U)
    (hqualifies : QualifiesAt allowance roots rows (target.read Q j minima entry ε)) :
    |target.displacement Q j minima| < 1/8 := by
  obtain ⟨U, finiteU, hcert⟩ := hqualifies
  let : Fintype U := finiteU
  obtain ⟨r, hr⟩ := exists_tightSupported_of_certifiesAt hcert (hlarge U hcert.2.1)
  have hu := target.displacement_nonneg hj hindex minima habove
  have hfactor : (1/2 : ℝ) ≤ 1 + 4 * ε * target.sign * (rows r).bound.linear 1 := by
    have hs := abs_le.mp (hsmall r)
    cases target <;> simp only [Target.sign] <;> linarith [hs.1, hs.2]
  have h := (target.tight_row_estimates Q j minima entry hε (rows r) (hnorm r)
    hr.2 hu hmin hfactor).1
  rw [abs_of_nonneg hu]
  exact (h.trans (mul_le_mul_of_nonneg_left (hbound r) (by positivity))).trans_lt hscale

private theorem activeColors_card_le {C K : Type*} [Fintype K]
    (active : Finset C) (small : K → C → Prop)
    (hused : ∀ c ∈ active, ∃ k, small k c)
    (hone : ∀ k c d, small k c → small k d → c = d) :
    active.card ≤ Fintype.card K := by
  classical
  choose f hf using fun c : active => hused c.val c.property
  have hinj : Function.Injective f := by
    intro c d h
    apply Subtype.ext
    exact hone _ _ _ (hf c) (h ▸ hf d)
  simpa using Fintype.card_le_of_injective f hinj

/-- §3, endpoint activity. If each active color uses a class and each
class at an endpoint permits only one color, more than twice the
number of classes leaves one color inactive at both endpoints. -/
theorem common_inactive_color {C K : Type*} [Fintype C] [Fintype K]
    (left right : Finset C) (smallLeft smallRight : K → C → Prop)
    (hleft : ∀ c ∈ left, ∃ k, smallLeft k c) (hright : ∀ c ∈ right, ∃ k, smallRight k c)
    (honeLeft : ∀ k c d, smallLeft k c → smallLeft k d → c = d)
    (honeRight : ∀ k c d, smallRight k c → smallRight k d → c = d)
    (hcount : 2 * Fintype.card K < Fintype.card C) :
    ∃ c, c ∉ left ∧ c ∉ right := by
  classical
  have hl := activeColors_card_le left smallLeft hleft honeLeft
  have hr := activeColors_card_le right smallRight hright honeRight
  have hu : (left ∪ right).card < Fintype.card C := by
    have := Finset.card_union_le left right
    omega
  obtain ⟨c, _, h⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (left ∪ right).card < (Finset.univ : Finset C).card by simpa using hu)
  exact ⟨c, fun hc => h (Finset.mem_union_left right hc), fun hc => h (Finset.mem_union_right left hc)⟩

end HirschJournal.FixedPolygon
