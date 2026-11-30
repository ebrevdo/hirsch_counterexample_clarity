import HirschJournal.NativeOrderedStates

/-!
# Fixing the numerical scheduler parameters at one accuracy (§§5–6)

One power q fixes the marking experiment's uniform bounds. The
multiscale depth is chosen before a physical probe grid is known.
All recursive invocations therefore use the same labels and counts.
-/

noncomputable section

namespace HirschJournal.NativeStates

/-- The one-scale estimates used by the numerical scheduler. For each
grid, its windows are realized on a common finite law of bounded size. -/
structure UniformMarking (C q : ℕ) where
  outcomes : ℕ
  turns : ℕ
  provide : ∀ depth n (grid : OrderedGrid ((q^C)^depth) n),
    ∃ Ω : Type, ∃ inst : Fintype Ω, @Fintype.card Ω inst ≤ outcomes ∧
      ∃ law : FiniteLaw Ω, ∀ (hc : 0 < q^C) (a : Fin depth) id,
        Nonempty (WindowMarking ((grid.hierarchy hc).block a id) law ((q : ℝ)⁻¹^5) turns)

/-- Actual numerical data held fixed while the recursion parameters grow. -/
structure AccuracyNumbers (r : ℕ) where
  L : ℕ
  large : 2 ≤ L
  b : ℕ
  T : ℕ
  Index : Type
  [finiteIndex : Fintype Index]
  [indexNonempty : Nonempty Index]
  code : SiteCode (Fin L) r (evaluationAlphabet r b)
  budget : ((20*Fintype.card (Label Index r (evaluationAlphabet r b)) : ℕ) : ℝ) ≤ (L : ℝ)^(4/(r : ℝ))
  states : ∀ n (grid : OrderedGrid L n),
    Nonempty (OrderedStates (n := n) (T := T) Index (grid.microSite (by omega)) code)

attribute [instance] AccuracyNumbers.finiteIndex AccuracyNumbers.indexNonempty

theorem square_le_power_two {w : ℕ} (large : 4 ≤ w) : w*w ≤ 2^w := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases equal : w = 3
    · subst w
      norm_num
    have hw : 4 ≤ w := by omega
    have mid : (w+1)*(w+1) ≤ 2*(w*w) := by
      have prod := Nat.zero_le (w*(w-3))
      have e : w*(w-3) + w*3 = w*w := by
        rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
      nlinarith
    exact mid.trans (by rw [pow_succ']; exact Nat.mul_le_mul_left _ (ih hw))

/-- Lemma 4.1. After the one-scale experiment is fixed, increasing the
multiscale depth supplies as many sites as prescribed. -/
theorem numbers_of_marking_above {r C w : ℕ} (hr : 2 ≤ r) (hC : 8*r ≤ C)
    (large : max 4 (2*C) ≤ w) (marking : UniformMarking C (2^w)) (minimum : ℕ) :
    ∃ data : AccuracyNumbers r, minimum ≤ data.L := by
  classical
  let q := 2^w
  let bits := w*C
  have wpos : 0 < w := by omega
  have Cpos : 0 < C := by omega
  have qlarge : 2 ≤ q := calc
    2 = 2^1 := rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) wpos
  have hbits : 0 < bits := Nat.mul_pos wpos Cpos
  have addr : q^C ≤ 2^bits := by dsimp [q,bits]; rw [pow_mul]
  have short : 2*bits ≤ q := calc
    _ = w*(2*C) := by dsimp [bits]; ring
    _ ≤ w*w := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := square_le_power_two (by omega)
  obtain ⟨labelThreshold,eventual⟩ := eventual_label_budget hr hC
  let threshold := max minimum labelThreshold
  let depth := max 1 (max marking.outcomes threshold)
  have dpos : 0 < depth := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let L := (q^C)^depth
  have qC : 2 ≤ q^C := qlarge.trans ((pow_one q).symm.le.trans (Nat.pow_le_pow_right (by omega) Cpos))
  have hL : 2 ≤ L := qC.trans ((pow_one (q^C)).symm.le.trans
    (Nat.pow_le_pow_right (by omega) dpos))
  have thresholdLe : threshold ≤ L :=
    ((le_max_right marking.outcomes threshold).trans (le_max_right 1 _)).trans (Nat.lt_pow_self qC).le
  let b := ⌈(L : ℝ)^(1/(r : ℝ))⌉₊
  obtain ⟨fits,budget⟩ := eventual L ((le_max_right minimum labelThreshold).trans thresholdLe)
  have hc : 0 < q^C := Nat.pow_pos (by omega)
  have nonempty : Nonempty (EmittedIndex q depth bits) := by
    have npos : 0 < q^(7*depth) := Nat.pow_pos (by omega)
    let first : Fin (q^(7*depth)) := ⟨0,npos⟩
    let bit : Fin bits := ⟨0,hbits⟩
    exact ⟨(first,fun _ => (bit,0))⟩
  refine ⟨{
    L := L
    large := hL
    b := b
    T := depth*(marking.turns+1)
    Index := EmittedIndex q depth bits
    indexNonempty := nonempty
    code := digitCode (show 1 ≤ r by omega) fits
    budget := budget (EmittedIndex q depth bits) (emitted_index_count_real (by omega) Cpos short)
    states := ?_ }, (le_max_left minimum labelThreshold).trans thresholdLe⟩
  intro n grid
  obtain ⟨Ω,inst,card,law,hw⟩ := marking.provide depth n grid
  let : Fintype Ω := inst
  have capacity : Fintype.card Ω ≤ depth := card.trans
    ((le_max_left marking.outcomes threshold).trans (le_max_right 1 _))
  exact ordered_states_at_depth hr qlarge hbits addr dpos capacity fits law grid
    (fun a id => Classical.choice (hw hc a id))

/-- The fixed accuracy data used throughout the recursion of §6. -/
theorem numbers_of_marking {r C w : ℕ} (hr : 2 ≤ r) (hC : 8*r ≤ C)
    (large : max 4 (2*C) ≤ w) (marking : UniformMarking C (2^w)) :
    Nonempty (AccuracyNumbers r) := by
  obtain ⟨data,_⟩ := numbers_of_marking_above hr hC large marking 0
  exact ⟨data⟩

end HirschJournal.NativeStates
