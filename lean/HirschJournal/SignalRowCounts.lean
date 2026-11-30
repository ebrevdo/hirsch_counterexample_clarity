import HirschJournal.StateVertex
import HirschJournal.NativeOrderedStates
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# How many time-dependent signal rows are installed (§§4.2, 6)

Each signal test at a probe is an actual vertex of the coefficient
polyhedron. A tuple of tight row labels of length `V` identifies each
vertex, where `V` is the dimension of the space of coefficients.
-/

noncomputable section
open Set Module

namespace HirschNative.Halfspaces

variable {Space Row : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [FiniteDimensional ℝ Space] [Fintype Row] (system : Halfspaces Space Row)

/-- At an extreme point, the normals of the tight rows span a subspace of
the full ambient dimension. -/
private theorem tight_span_finrank (p : system.body.extremePoints ℝ) :
    finrank ℝ (Submodule.span ℝ (range (fun r : system.Tight p.val => system.normal r.val))) =
      finrank ℝ Space := by
  let tight := range (fun r : system.Tight p.val => system.normal r.val)
  let normals := Submodule.span ℝ tight
  have hbot : normals.dualCoannihilator = ⊥ := by
    apply bot_unique
    intro d hd
    have kill : ∀ row : system.Tight p.val, system.normal row.val d = 0 := by
      change d ∈ (normals.dualCoannihilator : Set Space) at hd
      rw [show normals = Submodule.span ℝ tight from rfl, Submodule.coe_dualCoannihilator_span] at hd
      exact fun row => hd _ ⟨row, rfl⟩
    have face : IsExtreme ℝ system.body {p.val} := isExtreme_singleton.mpr p.property
    simpa using system.direction_mem_span face (mem_singleton p.val) (fun row h => kill ⟨row, h⟩)
  change finrank ℝ normals = _
  have hd := Subspace.finrank_add_finrank_dualCoannihilator_eq normals
  have hzero : finrank ℝ normals.dualCoannihilator = 0 := by rw [hbot, finrank_bot]
  rwa [hzero, add_zero] at hd

/-- A finite halfspace system in dimension `d` has at most `F^d` extreme points,
where `F` counts row labels. This includes degenerate and unbounded systems. -/
theorem extreme_point_count :
    (system.body.extremePoints ℝ).ncard ≤ Fintype.card Row ^ finrank ℝ Space := by
  classical
  have select (p : system.body.extremePoints ℝ) :
      ∃ pick : Fin (finrank ℝ Space) → Row,
        (∀ i, system.normal (pick i) p.val = system.bound (pick i)) ∧
        Submodule.span ℝ (range (fun i => system.normal (pick i))) =
          Submodule.span ℝ (range (fun r : system.Tight p.val => system.normal r.val)) := by
    let normals := range (fun r : system.Tight p.val => system.normal r.val)
    have hdim : finrank ℝ (Submodule.span ℝ normals) = finrank ℝ Space := system.tight_span_finrank p
    have hbasis : ∃ basis : Fin (finrank ℝ Space) → Space →ₗ[ℝ] ℝ,
        (∀ i, basis i ∈ normals) ∧ Submodule.span ℝ (range basis) = Submodule.span ℝ normals := by
      rw [← hdim]
      obtain ⟨basis, contained, span_eq, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ normals
      exact ⟨basis, contained, span_eq⟩
    obtain ⟨basis, contained, span_eq⟩ := hbasis
    choose rows chosen using contained
    refine ⟨fun i => (rows i).val, fun i => (rows i).property, ?_⟩
    rwa [show (fun i => system.normal (rows i).val) = basis from funext chosen]
  choose code tight span_eq using select
  have injective : Function.Injective code := by
    intro p q eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hkill (i : Fin (finrank ℝ Space)) : system.normal (code p i) (p.val - q.val) = 0 := by
      rw [map_sub, tight p, congrFun eq i, tight q, sub_self]
    have hmem : (p.val - q.val) ∈
        (Submodule.span ℝ (range (fun i => system.normal (code p i)))).dualCoannihilator := by
      change p.val - q.val ∈
        ((Submodule.span ℝ (range (fun i => system.normal (code p i)))).dualCoannihilator : Set Space)
      rw [Submodule.coe_dualCoannihilator_span]
      rintro _ ⟨i, rfl⟩
      exact hkill i
    rw [span_eq p] at hmem
    have hactual (row) (hr : system.normal row p.val = system.bound row) :
        system.normal row (p.val - q.val) = 0 :=
      (Submodule.mem_dualCoannihilator _).mp hmem _ (Submodule.subset_span ⟨⟨row, hr⟩, rfl⟩)
    have face : IsExtreme ℝ system.body {p.val} := isExtreme_singleton.mpr p.property
    simpa using system.direction_mem_span face (mem_singleton p.val) hactual
  let : Finite (system.body.extremePoints ℝ) := Finite.of_injective code injective
  let : Fintype (system.body.extremePoints ℝ) := Fintype.ofFinite _
  rw [← Set.fintypeCard_eq_ncard]
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective code injective

end HirschNative.Halfspaces

namespace HirschJournal.Signal

variable {I : Type} [Fintype I]

/-- Counting the genuine extreme coefficients used at this probe gives the
power in Table 1. -/
theorem signal_test_count (states : Finset (I → ℝ)) :
    ((testBody (states : Set (I → ℝ))).extremePoints ℝ).ncard ≤
      (states.card + 2 * Fintype.card I) ^ Fintype.card I := by
  classical
  let s := (states : Set (I → ℝ))
  let : Fintype s := inferInstanceAs (Fintype ↥states)
  have he : (coefficientSystem s).body = testBody s := by
    ext c
    simp only [HirschNative.Halfspaces.body, mem_ofPred_eq, Sum.forall, coefficientSystem,
      LinearMap.proj_apply, LinearMap.neg_apply, neg_le_neg_iff, testBody, IsTest]
    constructor
    · rintro ⟨lo, hi, valid⟩
      exact ⟨fun i => ⟨lo i, hi i⟩, fun u hu => price_comm c u ▸ valid ⟨u, hu⟩⟩
    · rintro ⟨bounds, valid⟩
      exact ⟨fun i => (bounds i).1, fun i => (bounds i).2, fun u => price_comm u.val c ▸ valid u.val u.property⟩
  rw [← show testBody s = _ from rfl, ← he]
  simpa [Fintype.card_sum, Module.finrank_pi, s, Nat.mul_two, Nat.two_mul,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (coefficientSystem s).extreme_point_count

/-- §6. One signal test contributes at most one affine arm per probe. The
number of potential arms in an entire block obeys the first line of Table 1. -/
theorem signal_block_count {Probe : Type} [Fintype Probe] (samples : Probe → Finset (I → ℝ))
    {T : ℕ} (size : ∀ p, (samples p).card ≤ (T + 4) ^ Fintype.card I) :
    ∑ p : Probe, ((testBody (samples p : Set (I → ℝ))).extremePoints ℝ).ncard ≤
      Fintype.card Probe * ((T + 4) ^ Fintype.card I + 2 * Fintype.card I) ^ Fintype.card I := by
  calc
    _ ≤ ∑ _ : Probe, ((T + 4) ^ Fintype.card I + 2 * Fintype.card I) ^ Fintype.card I :=
      Finset.sum_le_sum fun p _ => (signal_test_count (samples p)).trans
        (Nat.pow_le_pow_left (Nat.add_le_add_right (size p) _) _)
    _ = _ := by simp [Nat.mul_comm]

/-- An installed signal arm chooses a probe and one of its genuine
coefficient vertices. Probe labels remain distinct even when the same
coefficient is selected twice. -/
abbrev SignalArm {Probe : Type} (samples : Probe → Finset (I → ℝ)) :=
  (p : Probe) × ↥((testBody (samples p : Set (I → ℝ))).extremePoints ℝ)

instance {Probe : Type} [Fintype Probe] (samples : Probe → Finset (I → ℝ)) :
    Fintype (SignalArm samples) := by
  let : ∀ p : Probe, Fintype ↥((testBody (samples p : Set (I → ℝ))).extremePoints ℝ) :=
    fun p => (finite_signal_rows (samples p).finite_toSet).fintype
  infer_instance

theorem signal_arm_count {Probe : Type} [Fintype Probe] (samples : Probe → Finset (I → ℝ))
    {T : ℕ} (size : ∀ p, (samples p).card ≤ (T + 4) ^ Fintype.card I) :
    Fintype.card (SignalArm samples) ≤
      Fintype.card Probe * ((T + 4) ^ Fintype.card I + 2 * Fintype.card I) ^ Fintype.card I := by
  let : ∀ p : Probe, Fintype ↥((testBody (samples p : Set (I → ℝ))).extremePoints ℝ) :=
    fun p => (finite_signal_rows (samples p).finite_toSet).fintype
  rw [Fintype.card_sigma]
  simpa only [Set.fintypeCard_eq_ncard] using signal_block_count samples size

end HirschJournal.Signal

namespace HirschJournal.NativeStates.OrderedStates

/-- Apply the finite signal-arm bound to the actual numerical states at each
chosen probe layer of the block. -/
theorem signal_count {n L r b T : ℕ} {Index Probe : Type} [Fintype Index] [Fintype Probe]
    {site : ℕ → Option (Fin L)} {code : SiteCode (Fin L) r (evaluationAlphabet r b)}
    (data : OrderedStates (n := n) (T := T) Index site code) (layer : Probe → Fin (n + 1)) :
    let V := Fintype.card (Label Index r (evaluationAlphabet r b))
    Fintype.card (Signal.SignalArm (fun p => data.samples (layer p).val)) ≤
      Fintype.card Probe * ((T + 4) ^ V + 2 * V) ^ V :=
  Signal.signal_arm_count _ (fun p => (data.size (layer p).val (Nat.le_of_lt_succ (layer p).isLt)).2)

end HirschJournal.NativeStates.OrderedStates
