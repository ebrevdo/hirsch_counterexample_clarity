module

public import HirschJournal.SiteLabels
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Numerical states on the uniform grid (§5)

The scores in this module remember the actual sequence of directions of a
path to a leaf. The final formal west arrow is included in the run count.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped BigOperators

namespace HirschJournal.NativeStates

/-- The direction bit is false for west and true for east. -/
abbrev Direction := Bool

/-- A term at layer `j`. A fork between layers `j` and `j+2` is rooted at `j+1`. -/
inductive Term (n : ℕ) : ℕ → Type where
  | leaf (j : ℕ) : Term n j
  | fork {j : ℕ} (inside : j + 2 ≤ n) (left : Term n j) (right : Term n (j + 2)) : Term n (j + 1)

/-- A direction word describes a path to a leaf, and `valid` holds at every
node of that path, including the two ends. -/
inductive Path {n : ℕ} (valid : (j : ℕ) → Term n j → Prop) :
    {j : ℕ} → Term n j → List Direction → Prop where
  | leaf (j : ℕ) (ok : valid j (.leaf j)) : Path valid (.leaf j) []
  | west {j : ℕ} {inside : j + 2 ≤ n} {left : Term n j} {right : Term n (j + 2)} {tail : List Direction}
      (ok : valid (j + 1) (.fork inside left right)) (child : Path valid left tail) :
      Path valid (.fork inside left right) (false :: tail)
  | east {j : ℕ} {inside : j + 2 ≤ n} {left : Term n j} {right : Term n (j + 2)} {tail : List Direction}
      (ok : valid (j + 1) (.fork inside left right)) (child : Path valid right tail) :
      Path valid (.fork inside left right) (true :: tail)

namespace Path

variable {n j : ℕ} {root : Term n j} {directions : List Direction}
  {valid other : (i : ℕ) → Term n i → Prop}

theorem root_valid (h : Path valid root directions) : valid j root := by cases h <;> assumption

theorem weaken (h : Path valid root directions) (hm : ∀ (i) (p : Term n i), valid i p → other i p) :
    Path other root directions := by
  induction h with
  | leaf j ok => exact .leaf j (hm _ _ ok)
  | west ok _ ih => exact .west (hm _ _ ok) ih
  | east ok _ ih => exact .east (hm _ _ ok) ih

end Path

def switch : Direction → Direction → ℕ
  | false, false | true, true => 0
  | false, true | true, false => 1

/-- Number of maximal consecutive strings of identical directions. -/
def runs : List Direction → ℕ
  | [] => 0
  | [_] => 1
  | d :: next :: tail => switch d next + runs (next :: tail)

def turns (directions : List Direction) : ℕ := runs directions - 1

def augmentedRuns (directions : List Direction) : ℕ := runs (directions ++ [false])

private theorem aug_cons (d : Direction) (tail : List Direction) :
    augmentedRuns (d :: tail) = switch d (tail.headD false) + augmentedRuns tail := by
  cases tail <;> simp [augmentedRuns, runs]

private theorem aug_positive (directions : List Direction) : 0 < augmentedRuns directions := by
  induction directions with
  | nil => decide
  | cons d tail ih => rw [aug_cons]; omega

private theorem runs_snoc_le (directions : List Direction) :
    augmentedRuns directions ≤ runs directions + 1 := by
  induction directions with
  | nil => decide
  | cons d tail ih =>
    cases tail with
    | nil => cases d <;> decide
    | cons e more =>
      calc
        augmentedRuns (d :: e :: more) = switch d e + augmentedRuns (e :: more) := by
          simpa only [List.headD_cons] using aug_cons d (e :: more)
        _ ≤ switch d e + (runs (e :: more) + 1) := Nat.add_le_add_left ih _
        _ = runs (d :: e :: more) + 1 := by rw [runs, Nat.add_assoc]

private theorem aug_parity (directions : List Direction) :
    augmentedRuns directions % 2 = (bif directions.headD false then 0 else 1) := by
  induction directions with
  | nil => decide
  | cons d tail ih =>
    rw [aug_cons]
    change (switch d (tail.headD false) + augmentedRuns tail) % 2 = (bif d then 0 else 1)
    cases ht : tail.headD false <;> cases d <;>
      simp only [ht, switch, Bool.cond_true, Bool.cond_false, zero_add] at ih ⊢ <;> omega

/-- Only the empty path is assigned index zero. Positive indices record the
number of runs after the formal west arrow has been appended. -/
def runIndex : List Direction → ℕ
  | [] => 0
  | d :: tail => augmentedRuns (d :: tail)

private theorem index_bound {directions : List Direction} {T : ℕ} (h : turns directions ≤ T) :
    runIndex directions ≤ T + 2 := by
  have hr := runs_snoc_le directions
  cases directions
  · simp [runIndex]
  · unfold turns at h
    simpa only [runIndex] using (show augmentedRuns (_ :: _) ≤ T + 2 by omega)

private theorem suffix_index_le (d : Direction) (tail : List Direction) :
    runIndex tail ≤ runIndex (d :: tail) := by
  cases tail <;> simp [runIndex, aug_cons]

/-- The manuscript's height at layer `j`, expressed through its run index. -/
def height (n j count : ℕ) : ℕ :=
  if count = 0 then 0 else count * (n + 1) + if count % 2 = 1 then j else n - j

private theorem height_nonempty (n j : ℕ) (d : Direction) (tail : List Direction) :
    height n j (runIndex (d :: tail)) =
      augmentedRuns (d :: tail) * (n + 1) + (if d = false then j else n - j) := by
  have hnonzero := (aug_positive (d :: tail)).ne'
  simp only [height, runIndex, ite_eq_right hnonzero, aug_parity, List.headD_cons]
  cases d <;> rfl

private theorem height_step {n j child : ℕ} {d : Direction} {tail : List Direction}
    (hj : j ≤ n) (hc : child ≤ n)
    (step : match d with | false => child + 1 = j | true => j + 1 = child) :
    height n child (runIndex tail) < height n j (runIndex (d :: tail)) := by
  rw [height_nonempty]
  cases tail with
  | nil =>
    simp only [runIndex, height, ↓reduceIte]
    have hprod : 0 < augmentedRuns [d] * (n + 1) := Nat.mul_pos (aug_positive _) (by omega)
    omega
  | cons next more =>
    rw [height_nonempty, aug_cons d (next :: more)]
    simp only [List.headD_cons]
    by_cases same : d = next
    · subst next
      cases d <;> simp [switch] at step ⊢ <;> omega
    · have hswitch : switch d next = 1 := by cases d <;> cases next <;> simp_all [switch]
      rw [hswitch, Nat.add_mul, one_mul]
      have hdj : (if d = false then j else n - j) ≤ n := by split <;> omega
      have hdc : (if next = false then child else n - child) ≤ n := by split <;> omega
      omega

/-- Each block uses one common multiplier, `3^(heightLimit n T)`. Thus all
positive scores, including the score of an empty avoiding path, are at least one. -/
def heightLimit (n T : ℕ) : ℕ := (T + 2) * (n + 1) + n

abbrev RunMode (T : ℕ) := Fin (T + 3)

def weight (n T j : ℕ) (mode : RunMode T) : ℝ :=
  3 ^ (heightLimit n T - height n j mode.val)

private theorem mode_height_le {n T j : ℕ} (hj : j ≤ n) (mode : RunMode T) :
    height n j mode.val ≤ heightLimit n T := by
  unfold height heightLimit
  split
  · omega
  have hmul := Nat.mul_le_mul_right (n + 1) (show mode.val ≤ T + 2 by omega)
  split <;> omega

private theorem triple_weight_le {n T j child : ℕ} {mode suffix : RunMode T}
    (hj : j ≤ n) (hs : height n child suffix.val < height n j mode.val) :
    3 * weight n T j mode ≤ weight n T child suffix := by
  unfold weight
  rw [← pow_succ']
  apply pow_le_pow_right₀ (by norm_num)
  have hh := mode_height_le hj mode
  omega

section Scores

variable {n T : ℕ} {Label : Type} (keeps : (j : ℕ) → Term n j → Label → Prop)

def scoreCandidates {j : ℕ} (root : Term n j) (label : Label) : Finset ℝ := by
  classical
  let possible : Finset (RunMode T) := Finset.univ.filter fun mode =>
    ∃ dirs, Path (fun i t => keeps i t label) root dirs ∧ runIndex dirs = mode.val
  exact insert 0 (possible.image (weight n T j))

def score {j : ℕ} (root : Term n j) (label : Label) : ℝ :=
  (scoreCandidates (T := T) keeps root label).max' (by
    classical
    exact ⟨0, Finset.mem_insert_self _ _⟩)

private theorem score_cases {j : ℕ} (root : Term n j) (label : Label) :
    score (T := T) keeps root label = 0 ∨ ∃ mode : RunMode T,
      score (T := T) keeps root label = weight n T j mode ∧
      ∃ dirs, Path (fun i t => keeps i t label) root dirs ∧ runIndex dirs = mode.val := by
  classical
  have h := (scoreCandidates (T := T) keeps root label).max'_mem (by
    exact ⟨0, Finset.mem_insert_self _ _⟩)
  rcases Finset.mem_insert.mp h with he | himage
  · exact Or.inl he
  · obtain ⟨mode, hf, he⟩ := Finset.mem_image.mp himage
    exact Or.inr ⟨mode, he.symm, (Finset.mem_filter.mp hf).2⟩

private theorem score_ge_of_path {j : ℕ} {root : Term n j} {label : Label} {dirs : List Direction}
    (hp : Path (fun i t => keeps i t label) root dirs) {mode : RunMode T} (he : runIndex dirs = mode.val) :
    weight n T j mode ≤ score (T := T) keeps root label := by
  classical
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨mode,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, dirs, hp, he⟩, rfl⟩)

theorem score_nonnegative {j : ℕ} (root : Term n j) (label : Label) : 0 ≤ score (T := T) keeps root label := by
  classical
  apply Finset.le_max'
  exact Finset.mem_insert_self _ _

theorem score_zero_if_rejected_root {j : ℕ} {root : Term n j} {label : Label} (h : ¬ keeps j root label) :
    score (T := T) keeps root label = 0 := by
  rcases score_cases (T := T) keeps root label with he | ⟨_, _, _, hp, _⟩
  · exact he
  · exact (h hp.root_valid).elim

theorem score_positive_of_avoiding {j : ℕ} {root : Term n j} {label : Label} {dirs : List Direction}
    (hp : Path (fun i t => keeps i t label) root dirs) (ht : turns dirs ≤ T) :
    0 < score (T := T) keeps root label := by
  let mode : RunMode T := ⟨runIndex dirs, (index_bound ht).trans_lt (by omega)⟩
  have hw : 0 < weight n T j mode := by unfold weight; positivity
  exact hw.trans_le (score_ge_of_path keeps hp (mode := mode) rfl)

theorem score_one_le_of_positive {j : ℕ} {root : Term n j} {label : Label}
    (h : 0 < score (T := T) keeps root label) : 1 ≤ score (T := T) keeps root label := by
  obtain ⟨mode, he, _⟩ := (score_cases (T := T) keeps root label).resolve_left h.ne'
  rw [he]
  exact one_le_pow₀ (by norm_num)

/-- Joining two terms at neighboring layers contracts every score by at least
three, because a suffix is available in at least one of the children. -/
theorem fork_score {j : ℕ} (inside : j + 2 ≤ n) (left : Term n j) (right : Term n (j + 2)) (label : Label) :
    3 * score (T := T) keeps (.fork inside left right) label ≤
      score (T := T) keeps left label + score (T := T) keeps right label := by
  rcases score_cases (T := T) keeps (.fork inside left right) label with hzero | ⟨mode, hm, dirs, path, hr⟩
  · rw [hzero, mul_zero]
    exact add_nonneg (score_nonnegative keeps left label) (score_nonnegative keeps right label)
  rw [hm]
  cases path with
  | @west _ _ _ _ tail _ hchild =>
    let sub : RunMode T := ⟨runIndex tail, (suffix_index_le false tail).trans_lt (hr.trans_lt mode.isLt)⟩
    have hheight : height n j sub.val < height n (j + 1) mode.val := by
      rw [← hr]
      exact height_step (d := false) (tail := tail) (by omega) (by omega) rfl
    exact (triple_weight_le (by omega) hheight).trans
      ((score_ge_of_path keeps hchild (mode := sub) rfl).trans
        (le_add_of_nonneg_right (score_nonnegative keeps right label)))
  | @east _ _ _ _ tail _ hchild =>
    let sub : RunMode T := ⟨runIndex tail, (suffix_index_le true tail).trans_lt (hr.trans_lt mode.isLt)⟩
    have hheight : height n (j + 2) sub.val < height n (j + 1) mode.val := by
      rw [← hr]
      exact height_step (d := true) (tail := tail) (by omega) (by omega) rfl
    exact (triple_weight_le (by omega) hheight).trans
      ((score_ge_of_path keeps hchild (mode := sub) rfl).trans
        (le_add_of_nonneg_left (score_nonnegative keeps left label)))

variable [Fintype Label]

abbrev Mode (T : ℕ) := Option (RunMode T)

def dictionary (n T j : ℕ) : Finset (Label → ℝ) := by
  classical
  exact Finset.univ.image fun modes : Label → Mode T => fun label => (modes label).elim 0 (weight n T j)

def states (j : ℕ) : Finset (Label → ℝ) := by
  classical
  exact (dictionary (Label := Label) n T j).filter fun s =>
    ∃ root : Term n j, s = score (T := T) keeps root

theorem score_mem_states {j : ℕ} (root : Term n j) : score (T := T) keeps root ∈ states (T := T) keeps j := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨?_, root, rfl⟩
  have h (label : Label) : ∃ mode : Mode T, (mode.elim 0 (weight n T j)) = score (T := T) keeps root label := by
    rcases score_cases (T := T) keeps root label with he | ⟨mode, he, _⟩
    · exact ⟨none, he.symm⟩
    · exact ⟨some mode, he.symm⟩
  choose m hm using h
  exact Finset.mem_image.mpr ⟨m, Finset.mem_univ _, funext hm⟩

theorem states_card (j : ℕ) : (states (T := T) keeps j).card ≤ (T + 4) ^ Fintype.card Label := by
  classical
  apply (Finset.card_filter_le _ _).trans
  unfold dictionary
  apply Finset.card_image_le.trans
  simp [Mode, RunMode]

theorem states_nonempty (j : ℕ) : (states (T := T) keeps j).Nonempty :=
  ⟨_, score_mem_states keeps (.leaf j)⟩

theorem state_witness {j : ℕ} {s : Label → ℝ} (hs : s ∈ states (T := T) keeps j) :
    ∃ root : Term n j, s = score (T := T) keeps root := by
  classical
  exact (Finset.mem_filter.mp hs).2

theorem state_nonnegative {j : ℕ} {s : Label → ℝ} (hs : s ∈ states (T := T) keeps j) (label : Label) :
    0 ≤ s label := by
  obtain ⟨root, rfl⟩ := state_witness keeps hs
  exact score_nonnegative keeps root label

theorem state_merge {j : ℕ} (inside : j + 2 ≤ n) {u v : Label → ℝ}
    (hu : u ∈ states (T := T) keeps j) (hv : v ∈ states (T := T) keeps (j + 2)) :
    ∃ y ∈ states (T := T) keeps (j + 1), ∀ l, 3 * y l ≤ u l + v l := by
  obtain ⟨left, rfl⟩ := state_witness keeps hu
  obtain ⟨right, rfl⟩ := state_witness keeps hv
  exact ⟨_, score_mem_states keeps (.fork inside left right), fork_score keeps inside left right⟩

end Scores

section StarTests

abbrev Position (r : ℕ) := SiteLabels.Position (2 * r)

def positionBefore {r : ℕ} (a b : Position r) : Prop :=
  Fintype.equivFin (Position r) a < Fintype.equivFin (Position r) b

def pointsTo {r : ℕ} (a b : Position r) : Prop := SiteLabels.PointsTo positionBefore a b

private theorem direction_complement {r : ℕ} {a b : Position r} (h : a ≠ b) :
    pointsTo a b ↔ ¬ pointsTo b a := by
  unfold pointsTo
  apply SiteLabels.pointsTo_tournament positionBefore _ h
  intro x y hne
  have hinj := (Fintype.equivFin (Position r)).injective.ne hne
  exact ⟨fun hxy => not_lt_of_ge hxy.le, fun hyx => lt_of_le_of_ne (le_of_not_gt hyx) hinj⟩

private theorem pointsTo_irrefl {r : ℕ} (a : Position r) : ¬ pointsTo a a := by
  rintro (h | ⟨_, h⟩)
  · exact h.2 h.1
  · exact (lt_irrefl _) h

private theorem pointsTo_antisymm {r : ℕ} {a b : Position r} (h : pointsTo a b) : ¬ pointsTo b a := by
  have hne : a ≠ b := fun he => pointsTo_irrefl a (he.symm ▸ h)
  exact (direction_complement hne).mp h

/-- A star from §5.2. Its leader points to each of its `r - 1` followers. -/
structure Star (r : ℕ) where
  leader : Position r
  followers : Finset (Position r)
  count : followers.card = r - 1
  arrows : ∀ x ∈ followers, pointsTo leader x

instance (r : ℕ) : Finite (Star r) :=
  Finite.of_injective (fun test : Star r => (test.leader, test.followers)) (by
    rintro ⟨p, f, _, _⟩ ⟨q, g, _, _⟩ he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rfl)

instance (r : ℕ) : Fintype (Star r) := Fintype.ofFinite _

namespace Star

variable {r : ℕ} (test : Star r)

def support : Finset (Position r) := by
  classical
  exact insert test.leader test.followers

theorem mem_support {x : Position r} : x ∈ test.support ↔ x = test.leader ∨ x ∈ test.followers := by
  classical
  exact Finset.mem_insert

theorem card_support (hr : 1 ≤ r) : test.support.card = r := by
  classical
  have hne : test.leader ∉ test.followers := fun h => pointsTo_irrefl test.leader (test.arrows _ h)
  rw [support, Finset.card_insert_of_notMem hne, test.count]
  omega

/-- Give the leader weight one and all followers weight `τ`. Dividing by the
positive total coefficient gives the normalized test from §5.2. -/
def rawPrice (τ : ℝ) (price : Position r → ℝ) : ℝ :=
  price test.leader + τ * ∑ x ∈ test.followers, price x

def normalizedPrice (τ : ℝ) (price : Position r → ℝ) : ℝ :=
  test.rawPrice τ price / (1 + τ * (r - 1 : ℕ))

theorem normalized_nonpos_iff {τ : ℝ} (hτ : 0 < τ) (price : Position r → ℝ) :
    test.normalizedPrice τ price ≤ 0 ↔ test.rawPrice τ price ≤ 0 := by
  unfold normalizedPrice
  rw [div_le_iff₀ (by positivity), zero_mul]

end Star

private theorem many_positions_contain_star {r : ℕ} (hr : 1 ≤ r) (s : Finset (Position r))
    (hs : 2 * r ≤ s.card) : ∃ test : Star r, test.support ⊆ s := by
  classical
  let arcs := s.offDiag.filter fun p => pointsTo p.1 p.2
  have hswapped : s.offDiag.filter (fun p => ¬ pointsTo p.1 p.2) = arcs.image Prod.swap := by
    ext ⟨a,b⟩
    simp only [arcs, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_image]
    constructor
    · rintro ⟨⟨ha, hb, hne⟩, h⟩
      exact ⟨(b,a), ⟨⟨hb, ha, hne.symm⟩, (direction_complement hne.symm).mpr h⟩, rfl⟩
    · rintro ⟨⟨x,y⟩, hh, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨⟨hx, hy, hne⟩, harrow⟩ := hh
      exact ⟨⟨hy, hx, hne.symm⟩, pointsTo_antisymm harrow⟩
  have hdouble : arcs.card + arcs.card = s.card * s.card - s.card := by
    have h := Finset.card_filter_add_card_filter_not (s := s.offDiag) (p := fun p => pointsTo p.1 p.2)
    change arcs.card + (s.offDiag.filter (fun p => ¬ pointsTo p.1 p.2)).card = s.offDiag.card at h
    rw [hswapped, Finset.card_image_of_injective _ Prod.swap_injective, Finset.offDiag_card] at h
    exact h
  let next (a : Position r) := s.filter (pointsTo a)
  have hall : arcs = (s ×ˢ s).filter (fun p => pointsTo p.1 p.2) := by
    ext ⟨a,b⟩
    simp only [arcs, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
    constructor
    · exact fun ⟨⟨ha,hb,_⟩, h⟩ => ⟨⟨ha,hb⟩,h⟩
    · rintro ⟨⟨ha,hb⟩, h⟩
      exact ⟨⟨ha,hb,fun he => pointsTo_irrefl a (he.symm ▸ h)⟩, h⟩
  have hcard : arcs.card = ∑ a ∈ s, (next a).card := by
    rw [hall, Finset.card_filter, Finset.sum_product]
    simp only [next, Finset.card_filter]
  have hleader : ∃ a ∈ s, r - 1 ≤ (next a).card := by
    by_contra! hnone
    have hsmall : arcs.card ≤ s.card * (r - 1) := by
      rw [hcard]
      calc
        _ ≤ ∑ _ ∈ s, (r - 1) := Finset.sum_le_sum fun a ha => (hnone a ha).le
        _ = _ := by simp
    have hpos : 0 < s.card := by omega
    have hd : 2 * (r - 1) + 1 < s.card := by omega
    have hbad : arcs.card + arcs.card + s.card < s.card * s.card := calc
      _ ≤ s.card * (r - 1) + s.card * (r - 1) + s.card := by omega
      _ = s.card * (2 * (r - 1) + 1) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hd hpos
    have hbase : s.card ≤ s.card * s.card := Nat.le_mul_of_pos_right _ hpos
    omega
  obtain ⟨a, ha, hdeg⟩ := hleader
  obtain ⟨F, hF, hcardF⟩ := Finset.exists_subset_card_eq hdeg
  let test : Star r := ⟨a, F, hcardF, fun x hx => (Finset.mem_filter.mp (hF hx)).2⟩
  refine ⟨test, ?_⟩
  intro x hx
  rcases test.mem_support.mp hx with he | hf
  · exact he.symm ▸ ha
  · exact (Finset.mem_filter.mp (hF hf)).1

/-- The price selection in §5.2. If the selected price is lower than `-e`,
every test containing its position is strict. -/
theorem star_price_selection {r : ℕ} (hr : 2 ≤ r) {τ K e : ℝ} (hτ : 0 < τ)
    (hsmall : (r - 1 : ℕ) * τ * K < e) (price : Position r → ℝ)
    (upper : ∀ p, price p ≤ K) (tests : ∀ test : Star r, test.rawPrice τ price ≤ 0) :
    ∃ p, price p ≤ 0 ∧ (price p < -e → ∀ test : Star r, p ∈ test.support → test.rawPrice τ price < 0) := by
  classical
  let positive : Finset (Position r) := Finset.univ.filter (fun p => 0 < price p)
  have hp (p) : p ∈ positive ↔ 0 < price p := by simp [positive]
  have hfew : positive.card < 2 * r := by
    by_contra! hlots
    obtain ⟨test, htest⟩ := many_positions_contain_star (by omega : 1 ≤ r) positive hlots
    have hlead := (hp test.leader).mp (htest (test.mem_support.mpr (Or.inl rfl)))
    have hfollowers : 0 ≤ ∑ x ∈ test.followers, price x := Finset.sum_nonneg fun x hx =>
      ((hp x).mp (htest (test.mem_support.mpr (Or.inr hx)))).le
    exact (tests test).not_gt (add_pos_of_pos_of_nonneg hlead (mul_nonneg hτ.le hfollowers))
  by_cases hnear : ∃ p, -e ≤ price p ∧ price p ≤ 0
  · obtain ⟨p, hl, hu⟩ := hnear
    exact ⟨p, hu, fun h => (h.not_ge hl).elim⟩
  have hdeep (p) (h : price p ≤ 0) : price p < -e :=
    lt_of_not_ge (fun hl => hnear ⟨p, hl, h⟩)
  obtain ⟨p, hp_not, hprev⟩ := SiteLabels.exists_common_predecessor positionBefore positive hfew.le
  have hpzero : price p ≤ 0 := le_of_not_gt (fun he => hp_not ((hp p).mpr he))
  refine ⟨p, hpzero, fun _ test hm => ?_⟩
  have hleader : price test.leader ≤ 0 := by
    rcases test.mem_support.mp hm with he | hf
    · exact he ▸ hpzero
    · exact le_of_not_gt fun hl => pointsTo_antisymm (test.arrows p hf)
        (by simpa only [pointsTo] using hprev _ ((hp _).mpr hl))
  have hrest : (∑ x ∈ test.followers, price x) ≤ (r - 1 : ℕ) * K := calc
    _ ≤ ∑ _ ∈ test.followers, K := Finset.sum_le_sum fun x _ => upper x
    _ = _ := by simp only [Finset.sum_const, test.count, nsmul_eq_mul]
  unfold Star.rawPrice
  linarith [hdeep _ hleader, mul_le_mul_of_nonneg_left hrest hτ.le]

end StarTests

section UniformGrid

/-- Convexity of the piecewise affine interpolation on an equally spaced grid
is equivalent to these inequalities between its successive slopes. -/
def UniformGridConvex (n : ℕ) (value : ℕ → ℝ) : Prop :=
  ∀ j, j + 2 ≤ n → value (j + 1) - value j ≤ value (j + 2) - value (j + 1)

private theorem finite_chain_le (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (increments : ∀ j, a ≤ j → j < b → f j ≤ f (j + 1)) : f a ≤ f b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    simp [this]
  | succ b ih =>
    by_cases he : a = b + 1
    · simp [he]
    · have h₁ : a ≤ b := by omega
      exact (ih h₁ (fun j hlo hhi => increments j hlo (by omega))).trans
        (increments b h₁ (by omega))

private theorem slope_mono {n : ℕ} {value : ℕ → ℝ} (hc : UniformGridConvex n value)
    {a b : ℕ} (hab : a ≤ b) (hb : b + 1 ≤ n) :
    value (a + 1) - value a ≤ value (b + 1) - value b :=
  finite_chain_le (fun j => value (j + 1) - value j) hab (fun j _ hj => hc j (by omega))

/-- At a grid point whose two neighboring slopes form a strict gap, any slope
strictly in that gap supports the samples strictly. Use a slope beyond the
one incident slope at an endpoint. -/
theorem grid_support {n p : ℕ} {value : ℕ → ℝ} (hc : UniformGridConvex n value)
    (strict : ∀ j, j + 2 ≤ n → 0 < value (j + 1) →
      value (j + 1) - value j < value (j + 2) - value (j + 1)) (hp : p ≤ n) :
    ∃ a : ℝ, ∀ q ≤ n,
      value p + a * ((q : ℝ) - p) ≤ value q ∧
      (0 < value p → q ≠ p → value p + a * ((q : ℝ) - p) < value q) := by
  let slope (j : ℕ) := value (j + 1) - value j
  let a := if p = 0 then slope p - 1 else if p = n then slope (p - 1) + 1
    else (slope (p - 1) + slope p) / 2
  have hleft (h : 0 < p) : slope (p - 1) ≤ a := by
    by_cases hp' : p = n
    · rw [show a = slope (p - 1) + 1 by simp only [a, ite_eq_right h.ne', ite_eq_left hp']]
      linarith
    · have hmono : slope (p - 1) ≤ slope p := slope_mono hc (by omega) (by omega)
      simp only [a, ite_eq_right h.ne', ite_eq_right hp']
      linarith
  have hright (h : p < n) : a ≤ slope p := by
    by_cases hp' : p = 0
    · simp [a, hp']
    · have hmono : slope (p - 1) ≤ slope p := slope_mono hc (by omega) (by omega)
      simp only [a, ite_eq_right hp', ite_eq_right h.ne]
      linarith
  have hleftStrict (h : 0 < p) (hpos : 0 < value p) : slope (p - 1) < a := by
    by_cases hp' : p = n
    · rw [show a = slope (p - 1) + 1 by simp only [a, ite_eq_right h.ne', ite_eq_left hp']]
      linarith
    · have hmono : slope (p - 1) < slope p := by
        have hs := strict (p - 1) (by omega) (by simpa only [show p - 1 + 1 = p by omega] using hpos)
        simpa only [slope, show p - 1 + 1 = p by omega, show p - 1 + 2 = p + 1 by omega] using hs
      simp only [a, ite_eq_right h.ne', ite_eq_right hp']
      linarith
  have hrightStrict (h : p < n) (hpos : 0 < value p) : a < slope p := by
    by_cases hp' : p = 0
    · simp [a, hp']
    · have hmono : slope (p - 1) < slope p := by
        have hs := strict (p - 1) (by omega) (by simpa only [show p - 1 + 1 = p by omega] using hpos)
        simpa only [slope, show p - 1 + 1 = p by omega, show p - 1 + 2 = p + 1 by omega] using hs
      simp only [a, ite_eq_right hp', ite_eq_right h.ne]
      linarith
  let residual (j : ℕ) := value j - a * j
  have hchange (j : ℕ) : residual (j + 1) - residual j = slope j - a := by
    simp only [residual, slope, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨a, fun q hq => ?_⟩
  rcases lt_trichotomy q p with hlt | rfl | hgt
  · have hdec : ∀ j, q ≤ j → j < p → -residual j ≤ -residual (j + 1) := by
      intro j _ hj
      have hbound : slope j ≤ a := (slope_mono hc (by omega) (by omega)).trans (hleft (by omega))
      linarith [hchange j]
    have hres := finite_chain_le (fun j => -residual j) hlt.le hdec
    constructor
    · dsimp [residual] at hres
      linarith
    · intro hpos _
      have hres' := finite_chain_le (fun j => -residual j) (show q ≤ p - 1 by omega)
        (fun j hj hk => hdec j hj (by omega))
      have hstrict := hleftStrict (by omega : 0 < p) hpos
      have hlast := hchange (p - 1)
      rw [show p - 1 + 1 = p by omega] at hlast
      dsimp [residual] at hlast hres'
      linarith
  · simp
  · have hinc : ∀ j, p ≤ j → j < q → residual j ≤ residual (j + 1) := by
      intro j hj hjq
      have hbound : a ≤ slope j := (hright (by omega)).trans (slope_mono hc hj (by omega))
      linarith [hchange j]
    have hres := finite_chain_le residual hgt.le hinc
    constructor
    · dsimp [residual] at hres
      linarith
    · intro hpos _
      have hres' := finite_chain_le residual (show p + 1 ≤ q by omega)
        (fun j hj hk => hinc j (by omega) hk)
      have hstrict := hrightStrict (by omega : p < n) hpos
      have hfirst := hchange p
      dsimp [residual] at hfirst hres'
      linarith

/-- Affine continuation of the interpolation on one grid cell. -/
def gridChord (value : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  value j + (value (j + 1) - value j) * (x - j)

private theorem gridChord_left (value : ℕ → ℝ) (j : ℕ) : gridChord value j j = value j := by
  simp [gridChord]

private theorem gridChord_right (value : ℕ → ℝ) (j : ℕ) :
    gridChord value j ((j : ℝ) + 1) = value (j + 1) := by
  unfold gridChord
  ring

private theorem gridChord_affine (value : ℕ → ℝ) (j : ℕ) {a b : ℝ} (hsum : a + b = 1) (x y : ℝ) :
    gridChord value j (a * x + b * y) = a * gridChord value j x + b * gridChord value j y := by
  unfold gridChord
  calc
    _ = a * (value j + (value (j + 1) - value j) * (x - j)) +
        b * (value j + (value (j + 1) - value j) * (y - j)) +
        (1 - (a + b)) * (value j - (value (j + 1) - value j) * j) := by ring
    _ = _ := by rw [hsum, sub_self, zero_mul, add_zero]

private theorem gridChord_le_sample {n : ℕ} {value : ℕ → ℝ} (hc : UniformGridConvex n value)
    {j q : ℕ} (hj : j < n) (hq : q ≤ n) : gridChord value j q ≤ value q := by
  let slope := value (j + 1) - value j
  let residual (i : ℕ) := value i - slope * i
  have hdiff (i : ℕ) : residual (i + 1) - residual i = value (i + 1) - value i - slope := by
    dsimp [residual]
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have hres : residual j ≤ residual q := by
    rcases le_total q j with hqj | hjq
    · have h := finite_chain_le (fun i => -residual i) hqj (fun i _ hi => by
        have hmono := slope_mono hc (show i ≤ j by omega) (by omega)
        linarith [hdiff i])
      exact neg_le_neg_iff.mp h
    · exact finite_chain_le residual hjq (fun i hi hlast => by
        have hmono := slope_mono hc hi (by omega)
        linarith [hdiff i])
  unfold gridChord
  change value q - slope * q ≥ value j - slope * j at hres
  linarith

/-- The piecewise affine interpolation of the uniform-grid values is convex.
The maximum of the affine continuations is the interpolation on every cell. -/
theorem convex_interpolant {n : ℕ} {value : ℕ → ℝ} (hc : UniformGridConvex n value) :
    ∃ f : ℝ → ℝ, ConvexOn ℝ (Icc 0 (n : ℝ)) f ∧
      (∀ j ≤ n, f j = value j) ∧
      ∀ j < n, ∀ x ∈ Icc (j : ℝ) ((j : ℝ) + 1), f x = gridChord value j x := by
  classical
  by_cases hz : n = 0
  · subst n
    refine ⟨fun _ => value 0, convexOn_const _ (convex_Icc _ _), ?_, ?_⟩
    · intro j hj
      simp [Nat.eq_zero_of_le_zero hj]
    · intro j hj
      omega
  have hn : 0 < n := Nat.pos_of_ne_zero hz
  let values (x : ℝ) := (Finset.range n).image fun j => gridChord value j x
  have hnonempty (x) : (values x).Nonempty := ⟨gridChord value 0 x,
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩⟩
  let f (x : ℝ) := (values x).max' (hnonempty x)
  have hmax (j x) (hj : j < n) : gridChord value j x ≤ f x := by
    change gridChord value j x ≤ (values x).max' (hnonempty x)
    exact Finset.le_max' (values x) _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
  have hbest (x) : ∃ j < n, f x = gridChord value j x := by
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp ((values x).max'_mem (hnonempty x))
    exact ⟨j, Finset.mem_range.mp hj, he.symm⟩
  have hconvex : ConvexOn ℝ (Icc 0 (n : ℝ)) f := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x _ y _ a b ha hb hsum
    change f (a * x + b * y) ≤ a * f x + b * f y
    obtain ⟨j, hj, he⟩ := hbest (a * x + b * y)
    rw [he, gridChord_affine value j hsum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hmax j x hj) ha) (mul_le_mul_of_nonneg_left (hmax j y hj) hb)
  have hcell (j : ℕ) (hj : j < n) (x : ℝ) (hx : x ∈ Icc (j : ℝ) ((j : ℝ) + 1)) :
      f x = gridChord value j x := by
    apply le_antisymm _ (hmax j x hj)
    obtain ⟨i, hi, he⟩ := hbest x
    rw [he]
    have hl : gridChord value i j ≤ gridChord value j j := by
      rw [gridChord_left]
      exact gridChord_le_sample hc hi hj.le
    have hr : gridChord value i ((j : ℝ) + 1) ≤ gridChord value j ((j : ℝ) + 1) := by
      rw [gridChord_right, ← Nat.cast_add_one]
      exact gridChord_le_sample hc hi (by omega)
    let t := x - j
    have ht : 0 ≤ t := sub_nonneg.mpr hx.1
    have ht' : 0 ≤ 1 - t := by dsimp [t]; linarith [hx.2]
    have hsum : 1 - t + t = 1 := by ring
    have hx' : (1 - t) * (j : ℝ) + t * ((j : ℝ) + 1) = x := by dsimp [t]; ring
    calc
      _ = (1 - t) * gridChord value i j + t * gridChord value i ((j : ℝ) + 1) :=
        hx' ▸ gridChord_affine value i hsum _ _
      _ ≤ (1 - t) * gridChord value j j + t * gridChord value j ((j : ℝ) + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hl ht') (mul_le_mul_of_nonneg_left hr ht)
      _ = _ := (hx' ▸ gridChord_affine value j hsum _ _).symm
  refine ⟨f, hconvex, ?_, hcell⟩
  intro j hj
  by_cases hlast : j = n
  · subst j
    have he : n - 1 + 1 = n := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast he
    have h := hcell (n - 1) (by omega) (((n - 1 : ℕ) : ℝ) + 1) (by simp)
    rw [gridChord_right, he, hcast] at h
    exact h
  · exact (hcell j (lt_of_le_of_ne hj hlast) j (by simp)).trans (gridChord_left _ _)

section Minimum

variable {n T : ℕ} {Label : Type} [Fintype Label]
  (keeps : (j : ℕ) → Term n j → Label → Prop)

def dot (c state : Label → ℝ) : ℝ := ∑ i, c i * state i

def minimumValue (c : Label → ℝ) (j : ℕ) : ℝ := by
  classical
  exact ((states (T := T) keeps j).image (dot c)).min'
    ((states_nonempty (T := T) keeps j).image _)

theorem minimum_attained (c : Label → ℝ) (j : ℕ) :
    ∃ s ∈ states (T := T) keeps j, minimumValue (T := T) keeps c j = dot c s := by
  classical
  have h := ((states (T := T) keeps j).image (dot c)).min'_mem
    ((states_nonempty (T := T) keeps j).image _)
  obtain ⟨s, hs, he⟩ := Finset.mem_image.mp h
  exact ⟨s, hs, he.symm⟩

theorem minimum_le (c : Label → ℝ) {j : ℕ} {s : Label → ℝ} (hs : s ∈ states (T := T) keeps j) :
    minimumValue (T := T) keeps c j ≤ dot c s := by
  classical
  exact ((states (T := T) keeps j).image (dot c)).min'_le _ (Finset.mem_image_of_mem _ hs)

theorem minimum_nonnegative (c : Label → ℝ) (hc : ∀ i, 0 ≤ c i) (j : ℕ) :
    0 ≤ minimumValue (T := T) keeps c j := by
  obtain ⟨s, hs, he⟩ := minimum_attained (T := T) keeps c j
  rw [he]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (state_nonnegative keeps hs i)

theorem minima_three (c : Label → ℝ) (hc : ∀ i, 0 ≤ c i) {j : ℕ} (inside : j + 2 ≤ n) :
    3 * minimumValue (T := T) keeps c (j + 1) ≤
      minimumValue (T := T) keeps c j + minimumValue (T := T) keeps c (j + 2) := by
  obtain ⟨u, hu, heu⟩ := minimum_attained (T := T) keeps c j
  obtain ⟨v, hv, hev⟩ := minimum_attained (T := T) keeps c (j + 2)
  obtain ⟨s, hs, hm⟩ := state_merge keeps inside hu hv
  rw [heu, hev]
  calc
    _ ≤ 3 * dot c s := mul_le_mul_of_nonneg_left (minimum_le keeps c hs) (by norm_num)
    _ = ∑ i, c i * (3 * s i) := by
      unfold dot
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, c i * (u i + v i) := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hm i) (hc i))
    _ = _ := by simp only [dot, mul_add, Finset.sum_add_distrib]

theorem minima_convex (c : Label → ℝ) (hc : ∀ i, 0 ≤ c i) :
    UniformGridConvex n (minimumValue (T := T) keeps c) := by
  intro j hj
  linarith [minima_three (T := T) keeps c hc hj, minimum_nonnegative (T := T) keeps c hc (j + 1)]

theorem minima_strict_support (c : Label → ℝ) (hc : ∀ i, 0 ≤ c i) {p : ℕ} (hp : p ≤ n)
    (hpos : 0 < minimumValue (T := T) keeps c p) :
    ∃ a : ℝ, ∀ q ≤ n, q ≠ p → minimumValue (T := T) keeps c p + a * ((q : ℝ) - p) <
      minimumValue (T := T) keeps c q := by
  obtain ⟨a, ha⟩ := grid_support (minima_convex (T := T) keeps c hc) (fun j hj hpos' =>
    by linarith [minima_three (T := T) keeps c hc hj]) hp
  exact ⟨a, fun q hq hneq => (ha q hq).2 hpos hneq⟩

end Minimum
end UniformGrid

section SiteCode

/-- The value part of a site label records an integer polynomial evaluation.
A whole star contains at least one value separating any two sites. -/
structure SiteCode (Sites : Type) (r alphabet : ℕ) where
  value : Sites → Position r → Fin alphabet
  separates : ∀ {s t : Sites}, s ≠ t → ∀ test : Star r,
    ∃ p ∈ test.support, value s p ≠ value t p

abbrev Label (Index : Type) (r alphabet : ℕ) := Index × Position r × Fin alphabet

def SiteCode.label {Sites Index : Type} {r alphabet : ℕ} (code : SiteCode Sites r alphabet)
    (site : Sites) (index : Index) (p : Position r) : Label Index r alphabet :=
  (index, p, code.value site p)

theorem disjoint_bundles {Sites Index : Type} {r alphabet : ℕ} (code : SiteCode Sites r alphabet)
    (s : Sites) {i j : Index} (hne : i ≠ j) :
    Disjoint (Set.range (code.label s i)) (Set.range (code.label s j)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p, hp⟩ ⟨q, hq⟩
  exact hne (congrArg Prod.fst (hp.trans hq.symm))

/-- The fixed numbering of positions starts at one. -/
def positionNumber {r : ℕ} (p : Position r) : ℕ := (Fintype.equivFin (Position r) p).val + 1

theorem positionNumber_injective (r : ℕ) : Function.Injective (positionNumber (r := r)) := by
  intro a b h
  apply (Fintype.equivFin (Position r)).injective
  apply Fin.ext
  exact Nat.add_right_cancel h

private theorem base_digits_unique (base digits : ℕ) {a b : ℕ}
    (ha : a < base ^ digits) (hb : b < base ^ digits)
    (same : ∀ j < digits, (a / base ^ j) % base = (b / base ^ j) % base) : a = b := by
  induction digits generalizing a b with
  | zero => simpa using (show a = b by simp only [pow_zero] at ha hb; omega)
  | succ digits ih =>
    have hbase : 0 < base := by
      by_contra! hz
      have hzero : base = 0 := by omega
      simp [hzero] at ha
    have hhead : a % base = b % base := by simpa using same 0 (by omega)
    have htail : a / base = b / base := by
      apply ih ((Nat.div_lt_iff_lt_mul hbase).mpr (by simpa only [pow_succ] using ha))
        ((Nat.div_lt_iff_lt_mul hbase).mpr (by simpa only [pow_succ] using hb))
      intro j hj
      simpa only [Nat.div_div_eq_div_mul, pow_succ'] using same (j + 1) (by omega)
    calc
      a = a % base + base * (a / base) := (Nat.mod_add_div _ _).symm
      _ = b % base + base * (b / base) := by rw [hhead, htail]
      _ = b := Nat.mod_add_div _ _

/-- The `r` base-`b` digits of a site number smaller than `b^r`. -/
def siteDigits {L r b : ℕ} (fits : L ≤ b ^ r) : Fin L ↪ (Fin r → Fin b) where
  toFun site j := ⟨(site.val / b ^ j.val) % b, by
    apply Nat.mod_lt
    by_contra! hz
    have hzero : b = 0 := by omega
    have hpos := site.isLt.trans_le fits
    simp [hzero, Nat.ne_of_gt j.pos] at hpos⟩
  inj' := by
    intro a c he
    apply Fin.ext
    apply base_digits_unique b r (a.isLt.trans_le fits) (c.isLt.trans_le fits)
    intro j hj
    exact congrArg Fin.val (congrFun he ⟨j, hj⟩)

def polynomialOfDigits {r b : ℕ} (digits : Fin r → Fin b) : Polynomial ℤ :=
  ∑ j : Fin r, Polynomial.monomial j.val (digits j).val

private theorem polynomialOfDigits_degree {r b : ℕ} (hr : 0 < r) (digits : Fin r → Fin b) :
    (polynomialOfDigits digits).natDegree < r := by
  have h := Polynomial.natDegree_sum_le_of_forall_le Finset.univ
    (fun j : Fin r => Polynomial.monomial j.val ((digits j).val : ℤ))
    (n := r - 1) (fun j _ => (Polynomial.natDegree_monomial_le _).trans (by omega))
  exact h.trans_lt (by omega)

private theorem coeff_polynomialOfDigits {r b : ℕ} (digits : Fin r → Fin b) (j : Fin r) :
    (polynomialOfDigits digits).coeff j.val = (digits j).val := by
  classical
  unfold polynomialOfDigits
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hin
    have hneq : i.val ≠ j.val := fun he => hin (Fin.ext he)
    simp [hneq]
  · simp

private theorem polynomialOfDigits_injective (r b : ℕ) : Function.Injective
    (polynomialOfDigits (r := r) (b := b)) := by
  intro a b he
  funext j
  apply Fin.ext
  have hx := congrArg (fun p : Polynomial ℤ => p.coeff j.val) he
  simpa only [coeff_polynomialOfDigits, Nat.cast_inj] using hx

def atPosition {r b : ℕ} (digits : Fin r → Fin b) (p : Position r) : ℕ :=
  ∑ j : Fin r, (digits j).val * (positionNumber p) ^ j.val

private theorem eval_atPosition {r b : ℕ} (digits : Fin r → Fin b) (p : Position r) :
    (polynomialOfDigits digits).eval (positionNumber p : ℤ) = (atPosition digits p : ℤ) := by
  unfold polynomialOfDigits atPosition
  rw [Polynomial.eval_finsetSum, Nat.cast_sum]
  simp only [Polynomial.eval_monomial, Nat.cast_mul, Nat.cast_pow]

/-- The integer evaluation alphabet grows linearly in the digit base for fixed `r`. -/
def evaluationAlphabet (r b : ℕ) : ℕ := r * b * (Fintype.card (Position r) + 1) ^ r + 1

theorem atPosition_lt_alphabet {r b : ℕ} (digits : Fin r → Fin b) (p : Position r) :
    atPosition digits p < evaluationAlphabet r b := by
  have hp : positionNumber p ≤ Fintype.card (Position r) + 1 := by
    unfold positionNumber
    have h := (Fintype.equivFin (Position r) p).isLt
    omega
  apply Nat.lt_succ_of_le
  calc
    atPosition digits p ≤ ∑ _ : Fin r, b * (Fintype.card (Position r) + 1) ^ r := by
      apply Finset.sum_le_sum
      intro j _
      refine Nat.mul_le_mul (digits j).isLt.le ?_
      exact (Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by omega) j.isLt.le)
    _ = _ := by simp [mul_assoc]

/-- The explicit site code of §5.2, for `L` sites when `b^r ≥ L`. -/
def digitCode {L r b : ℕ} (hr : 1 ≤ r) (fits : L ≤ b ^ r) : SiteCode (Fin L) r (evaluationAlphabet r b) where
  value site p := ⟨atPosition (siteDigits fits site) p, atPosition_lt_alphabet _ _⟩
  separates := by
    classical
    intro first last hsites test
    by_contra! hagree
    let positions := test.support.image fun p => (positionNumber p : ℤ)
    have hnum : Function.Injective (fun p : Position r => (positionNumber p : ℤ)) :=
      Nat.cast_injective.comp (positionNumber_injective r)
    have hcount : positions.card = r := by
      rw [Finset.card_image_of_injective _ hnum, test.card_support hr]
    have hsame : ∀ x ∈ positions, (polynomialOfDigits (siteDigits fits first)).eval x =
        (polynomialOfDigits (siteDigits fits last)).eval x := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      rw [eval_atPosition, eval_atPosition]
      exact congrArg (fun v : Fin (evaluationAlphabet r b) => (v.val : ℤ)) (hagree p hp)
    have heq := SiteLabels.polynomial_eq_of_shared_labels
      (polynomialOfDigits_degree (by omega : 0 < r) _) (polynomialOfDigits_degree (by omega : 0 < r) _)
      positions hcount.ge hsame
    exact hsites ((siteDigits fits).injective (polynomialOfDigits_injective r b heq))

end SiteCode

section IndexAvoidance

variable {n r T alphabet : ℕ} {Sites Index : Type}

/-- The conclusion of the multiscale index argument. Every term rooted at a
micro layer has an index and a path on which that index occurs only in its
starting site. -/
structure AvoidingIndices (site : ℕ → Option Sites) (emit : (j : ℕ) → Term n j → Option Index) (T : ℕ) : Prop where
  avoid : ∀ {j s} (root : Term n j), j ≤ n → site j = some s →
    ∃ index dirs, emit j root = some index ∧ turns dirs ≤ T ∧
      Path (fun i node => emit i node = some index → site i = some s) root dirs

def keepsLabel (code : SiteCode Sites r alphabet) (site : ℕ → Option Sites)
    (emit : (j : ℕ) → Term n j → Option Index) (j : ℕ) (node : Term n j)
    (label : Label Index r alphabet) : Prop :=
  ∀ s index, site j = some s → emit j node = some index → ∀ p, code.label s index p ≠ label

def MeetsBundle (code : SiteCode Sites r alphabet) (first last : Sites) (foreign own : Index)
    (test : Star r) : Prop := ∃ p ∈ test.support, ∃ q, code.label first foreign p = code.label last own q

variable [Fintype Index]

/-- At a micro root, its state vanishes on one local bundle. Every foreign
star meeting that bundle has a supported label of score at least one. -/
theorem state_detects_bundle (code : SiteCode Sites r alphabet) {site : ℕ → Option Sites}
    {emit : (j : ℕ) → Term n j → Option Index} (avoid : AvoidingIndices site emit T)
    {j : ℕ} {s : Sites} (hj : j ≤ n) (hs : site j = some s)
    {state : Label Index r alphabet → ℝ}
    (hstate : state ∈ states (T := T) (keepsLabel code site emit) j) :
    ∃ own : Index, (∀ p, state (code.label s own p) = 0) ∧
      ∀ t ≠ s, ∀ foreign : Index, ∀ test : Star r, MeetsBundle code t s foreign own test →
        ∃ p ∈ test.support, 1 ≤ state (code.label t foreign p) := by
  obtain ⟨root, rfl⟩ := state_witness _ hstate
  obtain ⟨own, dirs, hroot, hturns, hpath⟩ := avoid.avoid root hj hs
  refine ⟨own, fun p => ?_, ?_⟩
  · apply score_zero_if_rejected_root
    intro he
    exact (he s own hs hroot p) rfl
  · intro t ht foreign test hmeet
    obtain ⟨p, _, q, he⟩ := hmeet
    have hidx : foreign = own := congrArg Prod.fst he
    subst foreign
    obtain ⟨w, hw, hdifferent⟩ := code.separates ht test
    have havoids : Path (fun i node => keepsLabel code site emit i node (code.label t own w)) root dirs := by
      apply hpath.weaken
      intro i node hok localSite index hlocal hemit pos hlabel
      have heq : index = own := congrArg Prod.fst hlabel
      subst index
      have heqSite : localSite = s := Option.some.inj (hlocal.symm.trans (hok hemit))
      subst localSite
      have heqPos : pos = w := congrArg (fun lbl : Label Index r alphabet => lbl.2.1) hlabel
      subst pos
      exact hdifferent (congrArg (fun lbl : Label Index r alphabet => lbl.2.2) hlabel).symm
    exact ⟨w, hw, score_one_le_of_positive _ (score_positive_of_avoiding _ havoids hturns)⟩

/-- A state on a micro layer has a positive entry. Use the same avoiding
path with its own index at a label whose value differs from the local code. -/
theorem state_positive_at_micro (code : SiteCode Sites r alphabet)
    (alphabetLarge : 2 ≤ alphabet) {site : ℕ → Option Sites}
    {emit : (j : ℕ) → Term n j → Option Index} (avoid : AvoidingIndices site emit T)
    {j : ℕ} {s : Sites} (hj : j ≤ n) (hs : site j = some s)
    {state : Label Index r alphabet → ℝ}
    (hstate : state ∈ states (T := T) (keepsLabel code site emit) j) :
    ∃ label, 1 ≤ state label := by
  obtain ⟨root, rfl⟩ := state_witness _ hstate
  obtain ⟨own, dirs, _, hturns, hpath⟩ := avoid.avoid root hj hs
  let p : Position r := Classical.choice inferInstance
  let z : Fin alphabet := ⟨0,by omega⟩
  let one : Fin alphabet := ⟨1,by omega⟩
  have different : ∃ value : Fin alphabet, value ≠ code.value s p := by
    by_cases hz : z = code.value s p
    · refine ⟨one,?_⟩
      rw [← hz]
      intro same
      have impossible := congrArg Fin.val same
      change 1 = 0 at impossible
      omega
    · exact ⟨z,hz⟩
  obtain ⟨value,hdiff⟩ := different
  let label : Label Index r alphabet := (own,p,value)
  have allowed : Path (fun i node => keepsLabel code site emit i node label) root dirs := by
    apply hpath.weaken
    intro i node governs localSite index hlocal hemit position same
    have idx : index = own := congrArg Prod.fst same
    subst index
    have current : localSite = s := Option.some.inj (hlocal.symm.trans (governs hemit))
    subst localSite
    have atPos : position = p := congrArg (fun lbl : Label Index r alphabet => lbl.2.1) same
    subst position
    apply hdiff
    exact (congrArg (fun lbl : Label Index r alphabet => lbl.2.2) same).symm
  exact ⟨label,score_one_le_of_positive _ (score_positive_of_avoiding _ allowed hturns)⟩

end IndexAvoidance

/-- The price weights can be chosen uniformly for a given upper price bound
and a positive tolerance. Their supports depend only on the star. -/
theorem exists_star_weights {r : ℕ} (hr : 2 ≤ r) (K e : ℝ) (he : 0 < e) :
    ∃ τ > 0, ∀ price : Position r → ℝ, (∀ p, price p ≤ K) →
      (∀ test : Star r, test.normalizedPrice τ price ≤ 0) →
      ∃ p, price p ≤ 0 ∧ (price p < -e →
        ∀ test : Star r, p ∈ test.support → test.normalizedPrice τ price < 0) := by
  let budget := max 1 ((r - 1 : ℕ) * K)
  have hbudget : 0 < budget := zero_lt_one.trans_le (le_max_left _ _)
  let τ := e / (2 * budget)
  have hτ : 0 < τ := div_pos he (by positivity)
  have hsmall : (r - 1 : ℕ) * τ * K < e := by
    calc
      _ = τ * ((r - 1 : ℕ) * K) := by ring
      _ ≤ τ * budget := mul_le_mul_of_nonneg_left (le_max_right _ _) hτ.le
      _ = e / 2 := by dsimp [τ]; field_simp
      _ < e := half_lt_self he
  refine ⟨τ, hτ, fun price upper tests => ?_⟩
  obtain ⟨p, hp, hstrict⟩ := star_price_selection hr hτ hsmall price upper
    (fun test => (test.normalized_nonpos_iff hτ price).mp (tests test))
  exact ⟨p, hp, fun h test hm => div_neg_of_neg_of_pos (hstrict h test hm) (by positivity)⟩

/-- The numerical-state conclusions on a uniform grid, from the avoiding-index
conclusion. The site code, star supports, and positive state entries are all
constructed from the parameters in the statement. -/
theorem numerical_states_of_avoiding_indices {n L r b T : ℕ} {Index : Type} [Fintype Index]
    (hr : 2 ≤ r) (fits : L ≤ b ^ r) {site : ℕ → Option (Fin L)}
    {emit : (j : ℕ) → Term n j → Option Index} (avoid : AvoidingIndices site emit T) :
    let code := digitCode (show 1 ≤ r by omega) fits
    let V := Label Index r (evaluationAlphabet r b)
    ∃ samples : ℕ → Finset (V → ℝ),
      (∀ j ≤ n, (samples j).Nonempty ∧ (samples j).card ≤ (T + 4) ^ Fintype.card V) ∧
      (∀ j ≤ n, ∀ state ∈ samples j, ∀ label, state label = 0 ∨ 1 ≤ state label) ∧
      (∀ j ≤ n, ∀ localSite, site j = some localSite → ∀ state ∈ samples j,
        ∃ own : Index, (∀ p, state (code.label localSite own p) = 0) ∧
          ∀ foreignSite ≠ localSite, ∀ foreign : Index, ∀ test : Star r,
            MeetsBundle code foreignSite localSite foreign own test →
              ∃ p ∈ test.support, 1 ≤ state (code.label foreignSite foreign p)) ∧
      (∀ j ≤ n, ∀ localSite, site j = some localSite → ∀ state ∈ samples j, ∃ label, 1 ≤ state label) ∧
      (∀ c : V → ℝ, (∀ i, 0 ≤ c i) → ∃ m : ℕ → ℝ,
        (∀ j ≤ n, (∃ state ∈ samples j, m j = dot c state) ∧
          ∀ state ∈ samples j, m j ≤ dot c state) ∧
        UniformGridConvex n m ∧
        ∀ p ≤ n, 0 < m p → ∃ a : ℝ, ∀ q ≤ n, q ≠ p → m p + a * ((q : ℝ) - p) < m q) := by
  dsimp only
  let code := digitCode (show 1 ≤ r by omega) fits
  let keep := keepsLabel code site emit
  refine ⟨states (T := T) keep, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun j _ => ⟨states_nonempty keep j, states_card keep j⟩
  · intro j _ state hs label
    obtain ⟨root, rfl⟩ := state_witness keep hs
    have hn := score_nonnegative (T := T) keep root label
    rcases eq_or_lt_of_le hn with he | hp
    · exact Or.inl he.symm
    · exact Or.inr (score_one_le_of_positive keep hp)
  · exact fun j hj s hs state hstate => state_detects_bundle code avoid hj hs hstate
  · intro j hj s hs state hstate
    have bpos : 0 < b := by
      by_contra! zero
      have hz : b = 0 := by omega
      subst b
      have nr : r ≠ 0 := by omega
      simp [nr] at fits
      have hspos := s.isLt
      omega
    have many : 2 ≤ evaluationAlphabet r b := by
      unfold evaluationAlphabet
      have rp : 0 < r := by omega
      have := Nat.mul_pos (Nat.mul_pos rp bpos)
        (Nat.pow_pos (show 0 < Fintype.card (Position r) + 1 by omega) (n := r))
      omega
    exact state_positive_at_micro code many avoid hj hs hstate
  · intro c hnonnegative
    refine ⟨minimumValue (T := T) keep c, ?_, minima_convex keep c hnonnegative, ?_⟩
    · exact fun j _ => ⟨minimum_attained keep c j, fun _ hs => minimum_le keep c hs⟩
    · exact fun p hp hpositive => minima_strict_support keep c hnonnegative hp hpositive

/-- For sufficiently large `L`, the manuscript's index bound and the digit
code together give `20 V ≤ L^(4/r)`. The digit base is the ceiling of `L^(1/r)`. -/
theorem eventual_label_budget {r C : ℕ} (hr : 2 ≤ r) (hC : 8 * r ≤ C) :
    ∃ threshold : ℕ, ∀ L ≥ threshold,
      let b := ⌈(L : ℝ) ^ (1 / (r : ℝ))⌉₊
      L ≤ b ^ r ∧ ∀ (Index : Type) [Fintype Index],
        (Fintype.card Index : ℝ) ≤ (L : ℝ) ^ (8 / (C : ℝ)) →
        ((20 * Fintype.card (Label Index r (evaluationAlphabet r b)) : ℕ) : ℝ) ≤
          (L : ℝ) ^ (4 / (r : ℝ)) := by
  classical
  let A := Fintype.card (Position r)
  let factor := r * (A + 1) ^ r + 1
  let bound : ℝ := 40 * (A : ℝ) * (factor : ℝ)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hCpos : (0 : ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have hexp : 0 < (2 / (r : ℝ)) := by positivity
  have hgrow := (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  obtain ⟨start, hstart⟩ := Filter.eventually_atTop.mp (hgrow.eventually (Filter.eventually_ge_atTop bound))
  refine ⟨max 1 start, fun L hL => ?_⟩
  have hLone : (1 : ℝ) ≤ L := by exact_mod_cast ((le_max_left 1 start).trans hL)
  have hLpos : (0 : ℝ) < L := zero_lt_one.trans_le hLone
  have hlarge : bound ≤ (L : ℝ) ^ (2 / (r : ℝ)) := hstart L ((le_max_right 1 start).trans hL)
  let x := (L : ℝ) ^ (1 / (r : ℝ))
  let b := ⌈x⌉₊
  have hx : 1 ≤ x := Real.one_le_rpow hLone (by positivity)
  have hble : x ≤ (b : ℝ) := Nat.le_ceil _
  have hbpos : 1 ≤ b := by exact_mod_cast (hx.trans hble)
  have hbmax : (b : ℝ) ≤ 2 * x := (Nat.ceil_lt_add_one (zero_le_one.trans hx)).le.trans (by linarith)
  have hxpow : x ^ r = (L : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, div_mul_cancel₀ _ hrpos.ne', Real.rpow_one]
  change L ≤ b ^ r ∧ _
  refine ⟨?_, fun Index inst hindex => ?_⟩
  · exact_mod_cast (show (L : ℝ) ≤ (b : ℝ) ^ r from hxpow ▸ pow_le_pow_left₀ (zero_le_one.trans hx) hble r)
  have hindex_exp : (8 : ℝ) / C ≤ 1 / r := by
    apply (div_le_div_iff₀ hCpos hrpos).mpr
    simpa only [one_mul] using (show (8 : ℝ) * r ≤ C by exact_mod_cast hC)
  have hidx : (Fintype.card Index : ℝ) ≤ x := hindex.trans (Real.rpow_le_rpow_of_exponent_le hLone hindex_exp)
  have heval_nat : evaluationAlphabet r b ≤ factor * b := by
    change r * b * (A + 1) ^ r + 1 ≤ (r * (A + 1) ^ r + 1) * b
    rw [add_mul, one_mul, mul_right_comm r ((A + 1) ^ r) b]
    exact Nat.add_le_add_left hbpos _
  have heval : (evaluationAlphabet r b : ℝ) ≤ (factor : ℝ) * (2 * x) :=
    (by exact_mod_cast heval_nat : (evaluationAlphabet r b : ℝ) ≤ (factor : ℝ) * (b : ℝ)).trans
      (mul_le_mul_of_nonneg_left hbmax (Nat.cast_nonneg _))
  have hx2 : x * x = (L : ℝ) ^ (2 / (r : ℝ)) := by
    dsimp [x]
    rw [← Real.rpow_add hLpos]
    congr 1
    ring
  change ((20 * Fintype.card (Label Index r (evaluationAlphabet r b)) : ℕ) : ℝ) ≤ _
  calc
    _ = 20 * (Fintype.card Index : ℝ) * (A : ℝ) * (evaluationAlphabet r b : ℝ) := by
      simp [Label, A, mul_assoc]
    _ ≤ 20 * x * (A : ℝ) * ((factor : ℝ) * (2 * x)) := by gcongr
    _ = bound * (x * x) := by dsimp [bound]; ring
    _ = bound * (L : ℝ) ^ (2 / (r : ℝ)) := by rw [hx2]
    _ ≤ (L : ℝ) ^ (2 / (r : ℝ)) * (L : ℝ) ^ (2 / (r : ℝ)) :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hLpos]
      congr 1
      ring

end HirschJournal.NativeStates
