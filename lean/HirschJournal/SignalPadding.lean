import HirschJournal.ModuleParameterScale
import HirschJournal.SignalRowCounts

/-!
# A fixed signal index for all compiled heights

A numerical state at a micro layer has a positive coordinate. Thus
the all-ones coefficient is an actual signal vertex. Pad the finite
coefficient vertices by repeating this vertex. The exact feasible
slice and the prescribed bound on the number of labels are retained.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler.Numerics

variable {I : Type} [Fintype I]

/-- The all-ones coefficient is an extreme point of the coefficient
box and belongs to the signal body when each state has a unit entry. -/
theorem one_is_signal_vertex (states : Set (I → ℝ))
    (nonnegative : ∀ state ∈ states, ∀ i, 0 ≤ state i)
    (used : ∀ state ∈ states, ∃ i, 1 ≤ state i) :
    (1 : I → ℝ) ∈ (Signal.testBody states).extremePoints ℝ := by
  refine ⟨⟨fun _ => ⟨zero_le_one,le_rfl⟩,?_⟩,?_⟩
  · intro s hs
    obtain ⟨i,hi⟩ := used s hs
    rw [Signal.price_apply]
    simp only [Pi.one_apply,one_mul]
    exact hi.trans (Finset.single_le_sum (fun j _ => nonnegative s hs j) (Finset.mem_univ _))
  · rintro x hx y hy ⟨a,b,ha,hb,hab,heq⟩
    funext i
    have hx' := (hx.1 i).2
    have hy' := (hy.1 i).2
    change x i ≤ 1 at hx'
    change y i ≤ 1 at hy'
    apply le_antisymm hx'
    by_contra! lt
    have hmix := congrFun heq i
    change a*x i+b*y i=1 at hmix
    have la := mul_pos ha (sub_pos.mpr lt)
    have lb := mul_nonneg hb.le (sub_nonneg.mpr hy')
    nlinarith

/-- A finite family of at most cap signal vertices may be indexed by
exactly cap labels whenever the family has its all-ones vertex. -/
def padSignal {S : Set (I → ℝ)} (vertices : Fintype ↥((Signal.testBody S).extremePoints ℝ))
    (has : (1 : I → ℝ) ∈ (Signal.testBody S).extremePoints ℝ) {cap : ℕ}
    (_room : @Fintype.card _ vertices ≤ cap) :
    Fin cap → ↥((Signal.testBody S).extremePoints ℝ) :=
  let _ := vertices
  fun i => if h : i.val < Fintype.card ↥((Signal.testBody S).extremePoints ℝ) then
    (Fintype.equivFin ↥((Signal.testBody S).extremePoints ℝ)).symm ⟨i.val,h⟩
    else ⟨1,has⟩

omit [Fintype I] in
private theorem fin_pad_surjective {K : Type} [Fintype K] {cap : ℕ}
    (default : K) (room : Fintype.card K ≤ cap) :
    Function.Surjective (fun i : Fin cap =>
      if h : i.val < Fintype.card K then (Fintype.equivFin K).symm ⟨i.val,h⟩ else default) := by
  intro k
  let j := (Fintype.equivFin K) k
  use ⟨j.val,j.isLt.trans_le room⟩
  change (if h : j.val < Fintype.card K then _ else _) = k
  rw [dite_eq_left j.isLt]
  exact (Fintype.equivFin K).symm_apply_apply k

theorem padSignal_surjective {S : Set (I → ℝ)} (vertices : Fintype ↥((Signal.testBody S).extremePoints ℝ))
    (has : (1 : I → ℝ) ∈ (Signal.testBody S).extremePoints ℝ) {cap : ℕ}
    (room : @Fintype.card _ vertices ≤ cap) :
    Function.Surjective (padSignal vertices has room) := by
  let _ := vertices
  apply fin_pad_surjective
  exact room

open NativeStates

variable {n L r b T : ℕ} {Index : Type} [Fintype Index]
variable {site : ℕ → Option (Fin L)} {code : SiteCode (Fin L) r (evaluationAlphabet r b)}
variable (data : OrderedStates (n := n) (T := T) Index site code)

abbrev signalCap (T V : ℕ) := ((T+4)^V+2*V)^V

/-- The padding at any actual micro probe uses the stated per-probe
signal bound in the manuscript's row table. -/
theorem padded_micro_signals (layer : Fin (n+1)) {s : Fin L} (micro : site layer = some s) :
    ∃ rows : Fin (signalCap T (Fintype.card (Label Index r (evaluationAlphabet r b)))) →
      SignalTests (data.samples layer), Function.Surjective rows := by
  let sample := data.samples layer
  have inside := Nat.le_of_lt_succ layer.isLt
  have nonneg (state) (h : state ∈ sample) : ∀ i, 0 ≤ state i := by
    intro i
    rcases data.separatedValues layer inside state h i with he | hp
    · rw [he]
    · exact zero_le_one.trans hp
  have vertex := one_is_signal_vertex (sample : Set (Label Index r (evaluationAlphabet r b) → ℝ))
    nonneg (fun state h => data.nonzeroAtSite layer inside s micro state h)
  have count := Signal.signal_test_count sample
  have room : Fintype.card (SignalTests sample) ≤
      signalCap T (Fintype.card (Label Index r (evaluationAlphabet r b))) := by
    rw [Set.fintypeCard_eq_ncard]
    exact count.trans (Nat.pow_le_pow_left
      (Nat.add_le_add_right (data.size layer inside).2 _) _)
  exact ⟨padSignal inferInstance vertex room,padSignal_surjective _ vertex room⟩

end HirschJournal.Scheduler.Numerics
