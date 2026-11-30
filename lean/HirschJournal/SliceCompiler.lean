import HirschJournal.ModuleLocalization
import HirschJournal.Systems

/-!
# Exact installation of supported scheduler slices

The rows from one height carry their originating probe. The compiler
preserves the already installed child rows, installs the native rows
exactly, and makes all rows of other blocks strict. Finite nonnegative
row normals let the same proof pass to arbitrary coordinate restrictions.
-/

noncomputable section

open Set Filter AffineMap
open scoped BigOperators

namespace HirschJournal.Scheduler.Localization

variable {I : Type} [Fintype I]

def evaluate (weights point : I → ℝ) : ℝ := ∑ i, weights i * point i

def supports (weights : I → ℝ) (U : Set I) : Prop := ∀ i, 0 < weights i → i ∈ U

theorem evaluate_congr_on_support {weights p q : I → ℝ} {U : Set I}
    (nonneg : ∀ i, 0 ≤ weights i) (retain : supports weights U) (agree : Set.EqOn p q U) :
    evaluate weights p = evaluate weights q := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hu : i ∈ U
  · rw [agree hu]
  · have h : weights i = 0 := le_antisymm (le_of_not_gt (fun h => hu (retain i h))) (nonneg i)
    rw [h, zero_mul, zero_mul]

/-- Projection of a finite nonnegative row system is exactly its supported
rows. The completion leaves the retained coordinates fixed. -/
theorem complete_supported {R : Type} [Finite R]
    (weights : R → I → ℝ) (bound : R → ℝ)
    (nonneg : ∀ r i, 0 ≤ weights r i) (U : Set I) (point : I → ℝ)
    (feasible : ∀ r, supports (weights r) U → bound r ≤ evaluate (weights r) point) :
    ∃ extension : I → ℝ, Set.EqOn extension point U ∧
      ∀ r, bound r ≤ evaluate (weights r) extension := by
  classical
  let extension (M : ℝ) (i : I) := if i ∈ U then point i else M
  have hagree (M : ℝ) : Set.EqOn (extension M) point U := fun i hi => by simp [extension, hi]
  have he : ∀ᶠ M : ℝ in atTop, ∀ r, bound r ≤ evaluate (weights r) (extension M) := by
    apply Filter.eventually_all.mpr
    intro r
    by_cases h : supports (weights r) U
    · exact Filter.Eventually.of_forall fun M =>
        (feasible r h).trans_eq (evaluate_congr_on_support (nonneg r) h (hagree M)).symm
    · obtain ⟨i, hpos, hout⟩ : ∃ i, 0 < weights r i ∧ i ∉ U := by
        simpa only [supports, not_forall, not_imp, exists_prop] using h
      let outside (j : I) := if j ∈ U then 0 else weights r j
      have houtside j : 0 ≤ outside j := by simp only [outside]; split <;> simp [nonneg]
      have hweight : 0 < ∑ j, outside j :=
        (Finset.sum_pos_iff_of_nonneg fun j _ => houtside j).mpr
          ⟨i, Finset.mem_univ _, by simp [outside, hout, hpos]⟩
      let inside := evaluate (weights r) (extension 0)
      have hvalue (M : ℝ) : evaluate (weights r) (extension M) =
          inside + M * ∑ j, outside j := by
        unfold inside evaluate
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ U
        · simp [extension, outside, hj]
        · simp [extension, outside, hj, mul_comm]
      filter_upwards [eventually_ge_atTop ((bound r - inside) / ∑ j, outside j)] with M hM
      have hmul := (div_le_iff₀ hweight).mp hM
      rw [hvalue]
      linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp he
  exact ⟨extension M, hagree M, hM M le_rfl⟩

variable {Old Row Probe : Type} [Finite Old] [Finite Row] [Finite Probe] {n : ℕ}

/-- Rows of one installed height and their already installed descendants.
All actual local support estimates are expressed on the native slice. -/
structure HeightRows (blocks : Blocks n) (I Old Row Probe : Type) [Fintype I] where
  time : Probe → ℝ
  block : Probe → Fin n
  inBlock : ∀ p, time p ∈ Icc (blocks.lower (block p)) (blocks.upper (block p))
  authoredAt : Row → Probe
  weights : Row → I → ℝ
  nonnegative : ∀ r i, 0 ≤ weights r i
  used : ∀ r, ∃ i, 0 < weights r i
  localSupport : Row → ℝ →ᵃ[ℝ] ℝ
  oldWeights : Old → I → ℝ
  oldNonnegative : ∀ r i, 0 ≤ oldWeights r i
  oldUsed : ∀ r, ∃ i, 0 < oldWeights r i
  oldBound : Old → ℝ →ᵃ[ℝ] ℝ
  direction : I → ℝ
  gainPositive : ∀ r, 0 < evaluate (weights r) direction
  oldGainZero : ∀ r, evaluate (oldWeights r) direction = 0

namespace HeightRows

variable {blocks : Blocks n} (d : HeightRows blocks I Old Row Probe)

def gain (r : Row) : ℝ := evaluate (d.weights r) d.direction

def installed (M κ : ℝ) (r : Row) : BlockingRow I where
  coefficients := d.weights r
  nonneg_coefficients := d.nonnegative r
  exists_pos_coefficient := d.used r
  bound := row blocks.knots M κ (d.gain r) (blocks.lower (d.block (d.authoredAt r)))
    (d.time (d.authoredAt r)) (d.localSupport r)

def inherited (r : Old) : BlockingRow I where
  coefficients := d.oldWeights r
  nonneg_coefficients := d.oldNonnegative r
  exists_pos_coefficient := d.oldUsed r
  bound := d.oldBound r

def allRows (M κ : ℝ) : Old ⊕ Row → BlockingRow I :=
  Sum.elim d.inherited (d.installed M κ)

def native (p : Probe) (y : I → ℝ) : Prop :=
  (∀ r, d.oldBound r (d.time p) ≤ evaluate (d.oldWeights r) y) ∧
  (∀ r, d.authoredAt r = p → d.localSupport r (d.time p) ≤ evaluate (d.weights r) y)

def nativeOn (p : Probe) (U : Set I) (y : I → ℝ) : Prop :=
  (∀ r, supports (d.oldWeights r) U → d.oldBound r (d.time p) ≤ evaluate (d.oldWeights r) y) ∧
  (∀ r, d.authoredAt r = p → supports (d.weights r) U →
    d.localSupport r (d.time p) ≤ evaluate (d.weights r) y)

def translated (M κ : ℝ) (p : Probe) (y : I → ℝ) : I → ℝ :=
  fun i => y i + shift blocks.knots M κ (d.time p) * d.direction i

omit [Finite Old] [Finite Row] [Finite Probe] in
theorem evaluate_translated (M κ : ℝ) (p : Probe) (y weights : I → ℝ) :
    evaluate weights (d.translated M κ p y) = evaluate weights y +
      evaluate weights d.direction * shift blocks.knots M κ (d.time p) := by
  simp only [evaluate, translated, mul_add]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [Finite Probe] in
/-- A native restricted point extends without changing retained values. -/
theorem complete_native (p : Probe) (U : Set I) (y : I → ℝ) (h : d.nativeOn p U y) :
    ∃ z : I → ℝ, Set.EqOn z y U ∧ d.native p z := by
  classical
  let R := Old ⊕ {r : Row // d.authoredAt r = p}
  let weights : R → I → ℝ := Sum.elim d.oldWeights fun r => d.weights r.val
  let bounds : R → ℝ := Sum.elim (fun r => d.oldBound r (d.time p))
    (fun r => d.localSupport r.val (d.time p))
  obtain ⟨z, hagree, hz⟩ := complete_supported weights bounds
    (by rintro (r | r); exacts [d.oldNonnegative r, d.nonnegative r.val]) U y
    (by rintro (r | r) hs; exacts [h.1 r hs, h.2 r.val r.property hs])
  exact ⟨z, hagree, fun r => hz (.inl r), fun r hr => hz (.inr ⟨r, hr⟩)⟩

/-- The finite compiler. The exact slice at every probe remains exact on
every restriction. A foreign row is strict whenever its support is retained. -/
theorem exact_slices (κ : ℝ) (hκ : 0 ≤ κ) (lower : Row → Probe → ℝ)
    (inside : ∀ r p, d.block (d.authoredAt r) = d.block p → ∀ y, d.native p y →
      d.localSupport r (d.time p) ≤ evaluate (d.weights r) y)
    (outside : ∀ r p, d.block (d.authoredAt r) ≠ d.block p → ∀ y, d.native p y →
      lower r p ≤ evaluate (d.weights r) y) :
    ∃ M₀ > 0, ∀ M ≥ M₀, ∀ p U y,
      (d.nativeOn p U y ↔ ∀ r, (d.allRows M κ r).SupportedOn U →
        0 ≤ (d.allRows M κ r).slack (d.time p, d.translated M κ p y)) ∧
      (d.nativeOn p U y → ∀ r, d.block (d.authoredAt r) ≠ d.block p →
        (d.installed M κ r).SupportedOn U →
        0 < (d.installed M κ r).slack (d.time p, d.translated M κ p y)) := by
  classical
  let anchor r := blocks.lower (d.block (d.authoredAt r))
  have hAnchor r : anchor r ∈ Icc (blocks.lower (d.block (d.authoredAt r)))
      (blocks.upper (d.block (d.authoredAt r))) := ⟨le_rfl, blocks.valid _⟩
  obtain ⟨M₀, hM₀, hsmall⟩ := choose_multiplier blocks.knots hκ d.gain anchor
    (d.time ∘ d.authoredAt) d.time d.localSupport lower
    (fun r p => d.block (d.authoredAt r) ≠ d.block p) d.gainPositive
    (fun r p hn => blocks.foreign_gap hn (hAnchor r) (d.inBlock p))
  refine ⟨M₀, hM₀, fun M hM p U y => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro hn
    obtain ⟨z, hagree, hz⟩ := d.complete_native p U y hn
    rintro (r | r) hr
    · rw [BlockingRow.slack_eq_sum, sub_nonneg]
      change d.oldBound r (d.time p) ≤ evaluate (d.oldWeights r) (d.translated M κ p y)
      rw [d.evaluate_translated, d.oldGainZero, zero_mul, add_zero,
        ← evaluate_congr_on_support (d.oldNonnegative r) hr hagree]
      exact hz.1 r
    · rw [BlockingRow.slack_eq_sum, sub_nonneg]
      change (d.installed M κ r).bound (d.time p) ≤
        evaluate (d.weights r) (d.translated M κ p y)
      rw [d.evaluate_translated, ← evaluate_congr_on_support (d.nonnegative r) hr hagree]
      by_cases hblock : d.block (d.authoredAt r) = d.block p
      · have hin := d.inBlock p
        rw [← hblock] at hin
        exact row_le_of_inside (d.localSupport r) hκ (d.gainPositive r).le
          (blocks.same_side (hAnchor r) hin) (inside r p hblock z hz)
      · exact (hsmall M hM r p hblock).le.trans
          (add_le_add_left (outside r p hblock z hz) _)
  · intro h
    constructor
    · intro r hs
      have h := h (.inl r) hs
      rw [BlockingRow.slack_eq_sum, sub_nonneg] at h
      change d.oldBound r (d.time p) ≤ evaluate (d.oldWeights r) (d.translated M κ p y) at h
      rwa [d.evaluate_translated, d.oldGainZero, zero_mul, add_zero] at h
    · intro r hhere hs
      have h := h (.inr r) hs
      rw [BlockingRow.slack_eq_sum, sub_nonneg] at h
      change (d.installed M κ r).bound (d.time p) ≤
        evaluate (d.weights r) (d.translated M κ p y) at h
      rw [d.evaluate_translated] at h
      unfold installed at h
      dsimp at h
      rw [← hhere, row_at_probe _ _ _ _ _ _ _ (blocks.same_side (hAnchor r) (d.inBlock _))] at h
      exact le_of_add_le_add_right (by simpa only [hhere, gain] using h)
  · intro hn r hforeign hr
    obtain ⟨z, hagree, hz⟩ := d.complete_native p U y hn
    rw [BlockingRow.slack_eq_sum, sub_pos]
    change (d.installed M κ r).bound (d.time p) <
      evaluate (d.weights r) (d.translated M κ p y)
    rw [d.evaluate_translated, ← evaluate_congr_on_support (d.nonnegative r) hr hagree]
    exact (hsmall M hM r p hforeign).trans_le
      (add_le_add_left (outside r p hforeign z hz) _)

omit [Fintype I] in
private theorem translate_extreme {P Q : Set (I → ℝ)} (offset y : I → ℝ)
    (agrees : ∀ z, z ∈ P ↔ z + offset ∈ Q)
    (hvertex : y + offset ∈ Q.extremePoints ℝ) : y ∈ P.extremePoints ℝ := by
  refine ⟨(agrees y).mpr hvertex.1, ?_⟩
  intro left hleft right hright hsegment
  have ht : y + offset ∈ openSegment ℝ (left + offset) (right + offset) := by
    obtain ⟨a,b,ha,hb,hab,h⟩ := hsegment
    refine ⟨a,b,ha,hb,hab,?_⟩
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, h]
  exact add_right_cancel (hvertex.2 ((agrees left).mp hleft) ((agrees right).mp hright) ht)

omit [Finite Old] [Finite Row] [Finite Probe] in
/-- An extreme point of the actual installed restricted slice is an
extreme point of the native restricted slice in the local coordinates. -/
theorem native_vertex_of_installed (M κ : ℝ) (p : Probe) (U : Set I) (y : I → ℝ)
    (agreement : ∀ v, d.nativeOn p U v ↔ ∀ r, (d.allRows M κ r).SupportedOn U →
      0 ≤ (d.allRows M κ r).slack (d.time p, d.translated M κ p v))
    (vertex : d.translated M κ p y ∈ ({w : I → ℝ |
      (∀ r, (d.allRows M κ r).SupportedOn U → 0 ≤ (d.allRows M κ r).slack (d.time p,w)) ∧
      ∀ i ∉ U, w i = d.translated M κ p y i}).extremePoints ℝ) :
    y ∈ ({v : I → ℝ | d.nativeOn p U v ∧ ∀ i ∉ U, v i = y i}).extremePoints ℝ := by
  let offset : I → ℝ := fun i => shift blocks.knots M κ (d.time p) * d.direction i
  refine translate_extreme offset y (Q := {w : I → ℝ |
    (∀ r, (d.allRows M κ r).SupportedOn U → 0 ≤ (d.allRows M κ r).slack (d.time p,w)) ∧
    ∀ i ∉ U, w i = d.translated M κ p y i}) ?_ vertex
  intro z
  change (d.nativeOn p U z ∧ ∀ i ∉ U, z i = y i) ↔
    ((∀ r, (d.allRows M κ r).SupportedOn U →
      0 ≤ (d.allRows M κ r).slack (d.time p, d.translated M κ p z)) ∧
      ∀ i ∉ U, z i + offset i = y i + offset i)
  simp only [agreement z, add_left_inj]

end HeightRows

end HirschJournal.Scheduler.Localization
