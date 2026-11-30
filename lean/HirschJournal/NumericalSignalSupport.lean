import HirschJournal.ModuleParameterScale
import HirschJournal.NumericalProbeGrid

/-!
# Localizing the numerical signal rows in physical time (§4.2)

A nonzero coefficient vertex at a probe has a strict numerical lower
support on its uniform grid. Transfer the slope to physical time and
lower its value to one at the author. A single signal level makes every
other signal inequality strict at each different probe of the block.
-/

noncomputable section

open Set
open scoped BigOperators Pointwise

namespace HirschJournal.Scheduler.Numerics

open NativeStates

variable {P : Type} [Fintype P] {L : ℕ} {probe : P → ℚ} {site : P → Fin L}
variable {pos : 0 < L} (grid : ProbeGrid probe site pos)
variable {r b T : ℕ} {Index : Type} [Fintype Index]
variable {code : SiteCode (Fin L) r (evaluationAlphabet r b)}
variable (data : OrderedStates (n := grid.n) (T := T) Index (grid.grid.microSite pos) code)

local notation "I" => Label Index r (evaluationAlphabet r b)
local notation "time" => (fun p => (probe p : ℝ))

abbrev samples (p : P) := data.samples (grid.layer p)

def authoredTests := Σ p : P, SignalTests (samples grid data p)

instance : Fintype (authoredTests grid data) := inferInstanceAs (Fintype (Σ p : P, SignalTests (samples grid data p)))

variable (distinct : Function.Injective probe)

omit [Fintype P] in
include distinct in
private theorem different_layers {p q : P} (unequal : q ≠ p) :
    (grid.layer q).val ≠ (grid.layer p).val := by
  intro same
  apply unequal
  apply distinct
  rw [grid.time q, grid.time p, same]

include distinct in
omit [Fintype P] in
/-- A listed test has an affine lower support touching at one on the
author's layer and strictly below its state values at all other probes. -/
theorem exists_probe_support (p : P) (test : SignalTests (samples grid data p)) :
    ∃ a : ℝ →ᵃ[ℝ] ℝ, a (time p) = 1 ∧
      ∀ q ≠ p, ∀ s ∈ samples grid data q, a (time q) < Signal.price test.val s := by
  have nonneg (i : I) : 0 ≤ test.val i := (test.property.1.1 i).1
  obtain ⟨m, minimum,_, strict⟩ := data.convexMinima test.val nonneg
  have hP := Nat.le_of_lt_succ (grid.layer p).isLt
  obtain ⟨s,hs,hsame⟩ := (minimum (grid.layer p) hP).1
  have h₁ : 1 ≤ m (grid.layer p) := by
    rw [hsame]
    have ht := test.property.1.2 s hs
    rw [Signal.price_apply] at ht
    exact ht
  obtain ⟨slope, hslope⟩ := strict (grid.layer p) hP (zero_lt_one.trans_le h₁)
  let step := (grid.step : ℝ)
  have stepPos : 0 < step := by
    change (0 : ℝ) < grid.step
    exact_mod_cast grid.stepPos
  let a : ℝ →ᵃ[ℝ] ℝ :=
    (AffineMap.const ℝ ℝ 1) + (slope/step) • ((AffineMap.id ℝ ℝ) - AffineMap.const ℝ ℝ (time p))
  have ha (x : ℝ) : a x = 1 + slope/step*(x-time p) := by simp [a,smul_eq_mul]
  refine ⟨a,by simp [ha],?_⟩
  intro q unequal state hstate
  have hQ := Nat.le_of_lt_succ (grid.layer q).isLt
  have gap := hslope (grid.layer q) hQ (different_layers grid distinct unequal)
  have lower := (minimum (grid.layer q) hQ).2 state hstate
  have diff : time q-time p = step*((grid.layer q).val-(grid.layer p).val:ℝ) := by
    have qeq : time q = (grid.start : ℝ) + step * (grid.layer q).val := by
      change (probe q : ℝ) = (grid.start : ℝ) + (grid.step : ℝ) * (grid.layer q).val
      exact_mod_cast grid.time q
    have peq : time p = (grid.start : ℝ) + step * (grid.layer p).val := by
      change (probe p : ℝ) = (grid.start : ℝ) + (grid.step : ℝ) * (grid.layer p).val
      exact_mod_cast grid.time p
    rw [qeq,peq]
    ring
  rw [ha,diff,Signal.price_apply]
  change m (grid.layer q) ≤ ∑ i, test.val i * state i at lower
  have mul : slope / step * (step * ((grid.layer q).val-(grid.layer p).val:ℝ)) =
      slope * ((grid.layer q).val-(grid.layer p).val:ℝ) := by
    field_simp
  rw [mul]
  linarith

private theorem lower_on_upperHull {S : Set (I → ℝ)} {x c : I → ℝ} {value : ℝ}
    (below : ∀ s ∈ S, value ≤ Signal.price c s) (coef : ∀ i, 0 ≤ c i)
    (inside : x ∈ Signal.upperHull S) : value ≤ Signal.price c x := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp inside
  have base : value ≤ Signal.price c u :=
    (convexHull_min (by exact below)
      ((convex_Ici value).linear_preimage (Signal.price c))) hu
  rw [map_add]
  apply base.trans (le_add_of_nonneg_right _)
  rw [Signal.price_apply]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (coef i) (hv i)

/-- The local signal test rows and common floors bound any nonnegative
linear reading of W by A times a nonnegative lower bound on the state
readings. -/
theorem reading_of_signal {S : Set (I → ℝ)} (finite : S.Finite) (has : S.Nonempty)
    (entries : ∀ s ∈ S, ∀ i, s i = 0 ∨ 1 ≤ s i) {A g : ℝ} (hA : 0 < A) (hg : 0 ≤ g)
    (W c : I → ℝ) (hW : ∀ i, 0 ≤ W i) (nonneg : ∀ i, 0 ≤ c i)
    (signal : ∀ c' ∈ (Signal.testBody S).extremePoints ℝ,
      A ≤ Signal.price c' (fun i => W i-g)) {value : ℝ} (valPos : 0 ≤ value)
    (lower : ∀ s ∈ S, value ≤ Signal.price c s) :
    A * value ≤ Signal.price c W := by
  let z : I → ℝ := fun i => W i-g
  let mass := Signal.mass A z
  have massAbove : A ≤ mass :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_right ..)
  have massPos : 0 < mass := hA.trans_le massAbove
  have hull := (Signal.signal_vertices_iff finite has entries A hA z).mp signal
  have least := lower_on_upperHull lower nonneg hull
  change value ≤ Signal.price c (fun i => Signal.positivePart z i/mass) at least
  have scaled : Signal.price c (fun i => Signal.positivePart z i/mass) =
      Signal.price c (Signal.positivePart z) / mass := by
    simp only [Signal.price_apply, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  rw [scaled,le_div_iff₀ massPos] at least
  apply (mul_le_mul_of_nonneg_right massAbove valPos).trans
  rw [mul_comm mass value]
  exact least.trans (by
    rw [Signal.price_apply,Signal.price_apply]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (max_le (sub_le_self (W i) hg) (hW i)) (nonneg i))

/-- Affine inequalities for all actual signal tests of one block. -/
structure SignalRecipe (baseline : P → ℝ) where
  level : ℝ
  large : 1 ≤ level
  bound : authoredTests grid data → ℝ →ᵃ[ℝ] ℝ
  author : ∀ row, bound row (time row.1) = level + baseline row.1 * ∑ i, row.2.val i
  strict : ∀ row q, q ≠ row.1 → ∀ W : I → ℝ, (∀ i, 0 ≤ W i) →
    (∀ c ∈ (Signal.testBody (samples grid data q : Set (I → ℝ))).extremePoints ℝ,
      level ≤ Signal.price c (fun i => W i - baseline q)) →
    bound row (time q) < Signal.price row.2.val W

include distinct in
/-- Choose a single level for the finite block. Each non-author probe
then sees every foreign signal row strictly slack. -/
theorem exists_signal_recipe (baseline : P → ℝ) (nonneg : ∀ p, 0 ≤ baseline p) :
    Nonempty (SignalRecipe grid data baseline) := by
  classical
  have each (row : authoredTests grid data) := exists_probe_support grid data distinct row.1 row.2
  choose support exactOne strictly using each
  let minimum (row : authoredTests grid data) (q : P) : ℝ :=
    (samples grid data q).inf' (data.size _ (Nat.le_of_lt_succ (grid.layer q).isLt)).1
      (Signal.price row.2.val)
  let margin (row : authoredTests grid data) (q : P) := minimum row q - support row (time q)
  let term (row : authoredTests grid data) := baseline row.1 * ∑ i, row.2.val i
  let required (e : authoredTests grid data × P) := max 0 (term e.1 / margin e.1 e.2)
  let A := 1 + ∑ e, required e
  have sumNonneg : 0 ≤ ∑ e, required e := Finset.sum_nonneg (fun _ _ => le_max_left ..)
  have Apos : 0 < A := by dsimp only [A]; linarith
  refine ⟨{
    level := A
    large := le_add_of_nonneg_right sumNonneg
    bound := fun row => A • support row + AffineMap.const ℝ ℝ (term row)
    author := ?_
    strict := ?_ }⟩
  · intro row
    change A * support row (time row.1) + term row = A + term row
    rw [exactOne, mul_one]
  · intro row q unequal W floors signal
    have gap : 0 < margin row q := by
      apply sub_pos.mpr
      apply (Finset.lt_inf'_iff _).mpr
      exact strictly row q unequal
    have threshold : term row / margin row q < A := by
      have h := Finset.single_le_sum (f := required) (fun e _ => le_max_left 0 _) (Finset.mem_univ (row,q))
      have below := (le_max_right 0 (term row / margin row q)).trans h
      dsimp only [A]
      linarith
    have amount := (div_lt_iff₀ gap).mp threshold
    have mNonneg : 0 ≤ minimum row q := by
      apply Finset.le_inf'
      intro s hs
      rw [Signal.price_apply]
      apply Finset.sum_nonneg
      intro i _
      rcases data.separatedValues (grid.layer q) (Nat.le_of_lt_succ (grid.layer q).isLt) s hs i with h | h
      · rw [h,mul_zero]
      · exact mul_nonneg (row.2.property.1.1 i).1 (zero_le_one.trans h)
    have reading := reading_of_signal (samples grid data q).finite_toSet
      (by simpa using (data.size (grid.layer q) (Nat.le_of_lt_succ (grid.layer q).isLt)).1)
      (by simpa using data.separatedValues (grid.layer q) (Nat.le_of_lt_succ (grid.layer q).isLt))
      Apos (nonneg q) W row.2.val floors (fun i => (row.2.property.1.1 i).1) signal
      mNonneg (fun s hs => Finset.inf'_le (Signal.price row.2.val) hs)
    change A * support row (time q) + term row < Signal.price row.2.val W
    dsimp only [margin] at amount
    linarith

end HirschJournal.Scheduler.Numerics
