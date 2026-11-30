module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crossing and stage counts for the journal manuscript

The arguments in §2 and §6 are separated from their geometric inputs here.
The crossings extracted by the polygon lemma supply a choice tree of parameter
intervals. The local estimates in §6 supply a row budget at each application.
-/

@[expose] public section

namespace HirschJournal

open scoped BigOperators
open Set

/-- The parameter interval of a path or of a portion of that path (§2).
The parameter increases along the path even if the distinguished coordinate does not. -/
structure Passage where
  left : ℝ
  right : ℝ
  left_lt_right : left < right

namespace Passage

def interior (p : Passage) : Set ℝ :=
  Ioo p.left p.right

def Within (p parent : Passage) : Prop :=
  parent.left ≤ p.left ∧ p.right ≤ parent.right

theorem interior_subset {p parent : Passage} (h : p.Within parent) :
    p.interior ⊆ parent.interior :=
  Ioo_subset_Ioo h.1 h.2

/-- Sharing a parameter endpoint does not affect the sum of interior break counts. -/
theorem disjoint_interiors_of_le {p q : Passage} (h : p.right ≤ q.left) :
    Disjoint p.interior q.interior := by
  rw [Set.disjoint_left]
  intro t ht hu
  exact (not_lt_of_ge h) (lt_trans hu.1 ht.2)

/-- Only breaks strictly inside a passage are charged to it (§2, Counting breaks).
The input finset lists the original path's break parameters. -/
noncomputable def interiorBreaks (breaks : Finset ℝ) (p : Passage) : Finset ℝ := by
  classical
  exact breaks.filter (· ∈ p.interior)

@[simp] theorem mem_interiorBreaks {breaks : Finset ℝ} {p : Passage} {t : ℝ} :
    t ∈ p.interiorBreaks breaks ↔ t ∈ breaks ∧ t ∈ p.interior := by
  classical
  simp [interiorBreaks]

noncomputable def breakCount (breaks : Finset ℝ) (p : Passage) : ℕ :=
  (p.interiorBreaks breaks).card

theorem breakCount_mono {small large : Finset ℝ} (p : Passage) (h : small ⊆ large) :
    p.breakCount small ≤ p.breakCount large := by
  apply Finset.card_le_card
  intro t ht
  rw [mem_interiorBreaks] at ht ⊢
  exact ⟨h ht.1, ht.2⟩

/-- Costs add for portions inside the parent with disjoint parameter interiors (§2). -/
theorem sum_breakCount_le {n : ℕ} (breaks : Finset ℝ) {parent : Passage}
    (parts : Fin n → Passage) (inside : ∀ i, (parts i).Within parent)
    (disjoint : Pairwise fun i j => Disjoint (parts i).interior (parts j).interior) :
    (∑ i, (parts i).breakCount breaks) ≤ parent.breakCount breaks := by
  classical
  unfold breakCount
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro t ht
    obtain ⟨i, _, hit⟩ := Finset.mem_biUnion.mp ht
    rw [mem_interiorBreaks] at hit ⊢
    exact ⟨hit.1, interior_subset (inside i) hit.2⟩
  · intro i _ j _ hij
    change Disjoint (interiorBreaks breaks (parts i)) (interiorBreaks breaks (parts j))
    rw [Finset.disjoint_left]
    intro t hit hjt
    exact Set.disjoint_left.mp (disjoint hij)
      (mem_interiorBreaks.mp hit).2 (mem_interiorBreaks.mp hjt).2

/-- A traversal of n passages which each cost D costs at least n * D (§2).
In particular this charges all episodes of a recovered full input. -/
theorem mul_le_breakCount {n D : ℕ} (breaks : Finset ℝ) {parent : Passage}
    (parts : Fin n → Passage) (inside : ∀ i, (parts i).Within parent)
    (disjoint : Pairwise fun i j => Disjoint (parts i).interior (parts j).interior)
    (cost : ∀ i, D ≤ (parts i).breakCount breaks) :
    n * D ≤ parent.breakCount breaks := by
  calc
    n * D = ∑ _i : Fin n, D := by simp
    _ ≤ ∑ i, (parts i).breakCount breaks := Finset.sum_le_sum fun i _ => cost i
    _ ≤ parent.breakCount breaks := sum_breakCount_le breaks parts inside disjoint

private theorem compactVisits {τ : ℝ → ℝ} {l r level : ℝ}
    (continuous : ContinuousOn τ (Icc l r)) :
    IsCompact (Icc l r ∩ τ ⁻¹' {level}) :=
  isCompact_Icc.of_isClosed_subset
    (continuous.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left

/-- Trim from the last visit to a before the first visit to b. Endpoint times need only
enclose the episode, and the portion may backtrack within it (§2, Counting breaks). -/
theorem trimIncreasing {τ : ℝ → ℝ} {parent : Passage} {a b : ℝ}
    (continuous : ContinuousOn τ (Icc parent.left parent.right))
    (ha : τ parent.left ≤ a) (hab : a < b) (hb : b ≤ τ parent.right) :
    ∃ part : Passage, part.Within parent ∧ τ part.left = a ∧ τ part.right = b ∧
      MapsTo τ (Icc part.left part.right) (Icc a b) ∧
      ∀ t ∈ Icc parent.left parent.right, τ t = b → part.right ≤ t := by
  obtain ⟨t, ht, htValue⟩ := intermediate_value_Icc parent.left_lt_right.le continuous
    (show b ∈ Icc (τ parent.left) (τ parent.right) from ⟨ha.trans hab.le, hb⟩)
  obtain ⟨r, first⟩ := (compactVisits continuous (level := b)).exists_isLeast
    (show (Icc parent.left parent.right ∩ τ ⁻¹' {b}).Nonempty from ⟨t, ht, htValue⟩)
  have hr : r ∈ Icc parent.left parent.right := first.1.1
  have hrValue : τ r = b := first.1.2
  have continuousToR : ContinuousOn τ (Icc parent.left r) :=
    continuous.mono (Icc_subset_Icc le_rfl hr.2)
  obtain ⟨u, hu, huValue⟩ := intermediate_value_Icc hr.1 continuousToR
    (show a ∈ Icc (τ parent.left) (τ r) from ⟨ha, hrValue ▸ hab.le⟩)
  obtain ⟨l, last⟩ := (compactVisits continuousToR (level := a)).exists_isGreatest
    (show (Icc parent.left r ∩ τ ⁻¹' {a}).Nonempty from ⟨u, hu, huValue⟩)
  have hl : l ∈ Icc parent.left r := last.1.1
  have hlValue : τ l = a := last.1.2
  have hlr : l < r := hl.2.lt_of_ne fun eq => hab.ne (hlValue.symm.trans (eq ▸ hrValue))
  refine ⟨⟨l, r, hlr⟩, ⟨hl.1, hr.2⟩, hlValue, hrValue, ?_, ?_⟩
  · intro s hs
    have hsParent : s ∈ Icc parent.left parent.right := ⟨hl.1.trans hs.1, hs.2.trans hr.2⟩
    refine ⟨?_, ?_⟩
    · by_contra! below
      have cont : ContinuousOn τ (Icc s r) :=
        continuous.mono (Icc_subset_Icc hsParent.1 hr.2)
      obtain ⟨v, hv, hvValue⟩ := intermediate_value_Icc hs.2 cont
        (show a ∈ Icc (τ s) (τ r) from ⟨below.le, hrValue ▸ hab.le⟩)
      have hvLeft : v ≤ l := last.2 ⟨⟨hsParent.1.trans hv.1, hv.2⟩, hvValue⟩
      have eq : v = s := le_antisymm (hvLeft.trans hs.1) hv.1
      exact below.ne (eq ▸ hvValue)
    · by_contra! above
      have cont : ContinuousOn τ (Icc parent.left s) :=
        continuous.mono (Icc_subset_Icc le_rfl hsParent.2)
      obtain ⟨v, hv, hvValue⟩ := intermediate_value_Icc hsParent.1 cont
        (show b ∈ Icc (τ parent.left) (τ s) from ⟨ha.trans hab.le, above.le⟩)
      have hrV : r ≤ v := first.2 ⟨⟨hv.1, hv.2.trans hsParent.2⟩, hvValue⟩
      have eq : v = s := le_antisymm hv.2 (hs.2.trans hrV)
      exact above.ne (eq ▸ hvValue).symm
  · intro s hs hsValue
    exact first.2 ⟨hs, hsValue⟩

/-- The portions selected by first and last visits follow the order of their episodes
even when the time coordinate backtracks (§2, Counting breaks). -/
theorem trimIncreasingEpisodes {n : ℕ} {τ : ℝ → ℝ} {parent : Passage}
    (continuous : ContinuousOn τ (Icc parent.left parent.right)) (episodes : Fin n → Passage)
    (leftBound : ∀ i, τ parent.left ≤ (episodes i).left)
    (rightBound : ∀ i, (episodes i).right ≤ τ parent.right) :
    ∃ parts : Fin n → Passage, (∀ i, (parts i).Within parent) ∧
      (∀ i, τ (parts i).left = (episodes i).left ∧ τ (parts i).right = (episodes i).right ∧
        MapsTo τ (Icc (parts i).left (parts i).right) (Icc (episodes i).left (episodes i).right)) ∧
      ∀ i j, (episodes i).right ≤ (episodes j).left → (parts i).right ≤ (parts j).left := by
  choose parts inside leftValue rightValue inEpisode first using fun i =>
    trimIncreasing continuous (leftBound i) (episodes i).left_lt_right (rightBound i)
  refine ⟨parts, inside, fun i => ⟨leftValue i, rightValue i, inEpisode i⟩, ?_⟩
  intro i j order
  have leftJ_le : (parts j).left ≤ parent.right :=
    (parts j).left_lt_right.le.trans (inside j).2
  have continuousToJ : ContinuousOn τ (Icc parent.left (parts j).left) :=
    continuous.mono (Icc_subset_Icc le_rfl leftJ_le)
  obtain ⟨t, ht, htValue⟩ := intermediate_value_Icc (inside j).1 continuousToJ
    (show (episodes i).right ∈ Icc (τ parent.left) (τ (parts j).left) from
      ⟨(leftBound i).trans (episodes i).left_lt_right.le, leftValue j ▸ order⟩)
  exact (first i t ⟨ht.1, ht.2.trans leftJ_le⟩ htValue).trans ht.2

/-- Independent episodes can be trimmed with disjoint parameter interiors. The endpoint
orientation of the entire crossing is arbitrary (§2, Counting breaks). -/
theorem trimSeparatedEpisodes {n : ℕ} {τ : ℝ → ℝ} {parent : Passage}
    (continuous : ContinuousOn τ (Icc parent.left parent.right)) (episodes : Fin n → Passage)
    (separated : Pairwise fun i j =>
      (episodes i).right ≤ (episodes j).left ∨ (episodes j).right ≤ (episodes i).left)
    (encloses :
      ((∀ i, τ parent.left ≤ (episodes i).left) ∧ (∀ i, (episodes i).right ≤ τ parent.right)) ∨
      ((∀ i, τ parent.right ≤ (episodes i).left) ∧ (∀ i, (episodes i).right ≤ τ parent.left))) :
    ∃ parts : Fin n → Passage, (∀ i, (parts i).Within parent) ∧
      Pairwise (fun i j => Disjoint (parts i).interior (parts j).interior) ∧
      ∀ i, MapsTo τ (Icc (parts i).left (parts i).right) (Icc (episodes i).left (episodes i).right) ∧
        ((τ (parts i).left = (episodes i).left ∧ τ (parts i).right = (episodes i).right) ∨
          (τ (parts i).left = (episodes i).right ∧ τ (parts i).right = (episodes i).left)) := by
  rcases encloses with ⟨leftBound, rightBound⟩ | ⟨leftBound, rightBound⟩
  · obtain ⟨parts, inside, crosses, ordered⟩ :=
      trimIncreasingEpisodes continuous episodes leftBound rightBound
    refine ⟨parts, inside, ?_, fun i => ⟨(crosses i).2.2, Or.inl ⟨(crosses i).1, (crosses i).2.1⟩⟩⟩
    intro i j ne
    rcases separated ne with order | order
    · exact disjoint_interiors_of_le (ordered i j order)
    · exact (disjoint_interiors_of_le (ordered j i order)).symm
  · let reflected (i : Fin n) : Passage :=
      ⟨-(episodes i).right, -(episodes i).left, neg_lt_neg (episodes i).left_lt_right⟩
    obtain ⟨parts, inside, crosses, ordered⟩ :=
      trimIncreasingEpisodes continuous.neg reflected
        (fun i => neg_le_neg (rightBound i)) (fun i => neg_le_neg (leftBound i))
    refine ⟨parts, inside, ?_, ?_⟩
    · intro i j ne
      rcases separated ne with order | order
      · exact (disjoint_interiors_of_le (ordered j i (neg_le_neg order))).symm
      · exact disjoint_interiors_of_le (ordered i j (neg_le_neg order))
    · intro i
      refine ⟨?_, Or.inr ⟨neg_inj.mp (crosses i).1, neg_inj.mp (crosses i).2.1⟩⟩
      intro t ht
      have bounds := (crosses i).2.2 ht
      exact ⟨le_of_neg_le_neg bounds.2, le_of_neg_le_neg bounds.1⟩

end Passage

/-- Combine trimming and disjointness with a uniform episode charge.
This applies to either full input and to the top slab in §2. -/
theorem traversalCost {n D : ℕ} {τ : ℝ → ℝ} {parent : Passage}
    (continuous : ContinuousOn τ (Icc parent.left parent.right)) (episodes : Fin n → Passage)
    (separated : Pairwise fun i j =>
      (episodes i).right ≤ (episodes j).left ∨ (episodes j).right ≤ (episodes i).left)
    (encloses :
      ((∀ i, τ parent.left ≤ (episodes i).left) ∧ (∀ i, (episodes i).right ≤ τ parent.right)) ∨
      ((∀ i, τ parent.right ≤ (episodes i).left) ∧ (∀ i, (episodes i).right ≤ τ parent.left)))
    (breaks : Finset ℝ)
    (cost : ∀ (i : Fin n) (part : Passage), part.Within parent →
      MapsTo τ (Icc part.left part.right) (Icc (episodes i).left (episodes i).right) →
      ((τ part.left = (episodes i).left ∧ τ part.right = (episodes i).right) ∨
        (τ part.left = (episodes i).right ∧ τ part.right = (episodes i).left)) →
      D ≤ part.breakCount breaks) :
    n * D ≤ parent.breakCount breaks := by
  obtain ⟨parts, inside, disjoint, crosses⟩ :=
    Passage.trimSeparatedEpisodes continuous episodes separated encloses
  exact Passage.mul_le_breakCount breaks parts inside disjoint fun i =>
    cost i (parts i) (inside i) (crosses i).1 (crosses i).2

/-- If each outer affine piece gives at most one recovered affine piece, a lower bound on
recovered breaks transfers to outer breaks. The affine-piece accounting includes both end
pieces, so a passage with b interior breaks has b + 1 pieces (§2, One stage and the cap). -/
theorem recoveredCost_le_outerCost {cost recoveredBreaks recoveredPieces outerBreaks : ℕ}
    (paid : cost ≤ recoveredBreaks)
    (recoveredNeeds : recoveredBreaks + 1 ≤ recoveredPieces)
    (onePerPiece : recoveredPieces ≤ outerBreaks + 1) :
    cost ≤ outerBreaks := by omega

/-- The crossing choices in §2. A full node recovers a clock or resource that already
pays Q^R * D. A terminal node reaches the preceding stage along the physical input.
Only a physical node continues the split, with Q children in the original parameter. -/
inductive CrossingChoices (breaks : Finset ℝ) (Q R D : ℕ) : ℕ → Passage → Prop
  | terminal (p : Passage) (paid : D ≤ p.breakCount breaks) :
      CrossingChoices breaks Q R D 0 p
  | full (remaining : ℕ) (p : Passage) (recoveredBreaks recoveredPieces : ℕ)
      (paid : Q ^ R * D ≤ recoveredBreaks)
      (recoveredNeeds : recoveredBreaks + 1 ≤ recoveredPieces)
      (onePerPiece : recoveredPieces ≤ p.breakCount breaks + 1) :
      CrossingChoices breaks Q R D remaining p
  | physical (remaining : ℕ) (p : Passage) (parts : Fin Q → Passage)
      (inside : ∀ i, (parts i).Within p)
      (disjoint : Pairwise fun i j => Disjoint (parts i).interior (parts j).interior)
      (child : ∀ i, CrossingChoices breaks Q R D remaining (parts i)) :
      CrossingChoices breaks Q R D (remaining + 1) p

namespace CrossingChoices

/-- A physical restriction projects the path in the same parameter. If projection
only removes breakpoints, a choice tree computed after projection can be charged
to the original path. -/
theorem mono {Q R D remaining : ℕ} {p : Passage} {small large : Finset ℝ}
    (choices : CrossingChoices small Q R D remaining p) (subset : small ⊆ large) :
    CrossingChoices large Q R D remaining p := by
  induction choices with
  | terminal p paid =>
      exact .terminal p (paid.trans (p.breakCount_mono subset))
  | full remaining p recoveredBreaks recoveredPieces paid recoveredNeeds onePerPiece =>
      exact .full remaining p recoveredBreaks recoveredPieces paid recoveredNeeds
        (onePerPiece.trans (Nat.add_le_add_right (p.breakCount_mono subset) 1))
  | physical remaining p parts inside disjoint _ ih =>
      exact .physical remaining p parts inside disjoint ih

/-- At an early full input the full charge covers every level still needed.
Otherwise sum over the disjoint children. The local claim uses the number of
splittings left at the node, which can be smaller than the stage depth R. -/
theorem cost {breaks : Finset ℝ} {Q R D remaining : ℕ} {p : Passage}
    (choices : CrossingChoices breaks Q R D remaining p) (hQ : 0 < Q)
    (depth_le : remaining ≤ R) :
    Q ^ remaining * D ≤ p.breakCount breaks := by
  induction choices with
  | terminal p paid => simpa using paid
  | full remaining p _ _ paid recoveredNeeds onePerPiece =>
      exact (Nat.mul_le_mul_right D (Nat.pow_le_pow_right hQ depth_le)).trans
        (recoveredCost_le_outerCost paid recoveredNeeds onePerPiece)
  | physical remaining p parts inside disjoint _ ih =>
      calc
        Q ^ (remaining + 1) * D = Q * (Q ^ remaining * D) := by rw [pow_succ]; ac_rfl
        _ ≤ p.breakCount breaks :=
          Passage.mul_le_breakCount breaks parts inside disjoint fun i =>
            ih i (Nat.le_of_succ_le depth_le)

/-- One stage multiplies the preceding crossing charge by N = Q^R (§2 and §6).
The zero-branching case has a vacuous charge at positive depth. At zero depth
the terminal charge is D, including when Q = 0. -/
theorem stageCost {breaks : Finset ℝ} {Q R D : ℕ} {p : Passage}
    (choices : CrossingChoices breaks Q R D R p) :
    Q ^ R * D ≤ p.breakCount breaks := by
  by_cases hQ : Q = 0
  · subst Q
    cases R with
    | zero =>
        cases choices with
        | terminal _ paid => simpa using paid
        | full =>
            rename_i _ _ paid recoveredNeeds onePerPiece
            exact recoveredCost_le_outerCost paid recoveredNeeds onePerPiece
    | succ R => simp
  · exact choices.cost (Nat.pos_of_ne_zero hQ) le_rfl

end CrossingChoices

/-- Starting at one break, successive stages give at least N^k breaks
per episode (§2). -/
theorem iteratedCrossingCost (N : ℕ) (D : ℕ → ℕ) (initial : 1 ≤ D 0)
    (step : ∀ j, N * D j ≤ D (j + 1)) (k : ℕ) :
    N ^ k ≤ D k := by
  induction k with
  | zero => simpa using initial
  | succ k ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left N ih).trans (step k)

/-- At the top, the N episode charges give N^(k+1) interior breaks (§2). -/
theorem slabCrossingCost {N k : ℕ} (D : ℕ → ℕ) (initial : 1 ≤ D 0)
    (step : ∀ j, N * D j ≤ D (j + 1)) (breaks : Finset ℝ) {slab : Passage}
    (episodes : Fin N → Passage) (inside : ∀ i, (episodes i).Within slab)
    (disjoint : Pairwise fun i j => Disjoint (episodes i).interior (episodes j).interior)
    (cost : ∀ i, D k ≤ (episodes i).breakCount breaks) :
    N ^ (k + 1) ≤ slab.breakCount breaks := by
  rw [pow_succ']
  exact (Nat.mul_le_mul_left N (iteratedCrossingCost N D initial step k)).trans
    (Passage.mul_le_breakCount breaks episodes inside disjoint cost)

/-- Section 6 counts local rows and both full inputs at each application. The
physical chain has one next input at each step, so these bounds add along it. -/
theorem physicalChainRows {R U P Q F : ℕ} (rows : ℕ → ℕ)
    (oneApplication : ∀ j < R, rows j ≤ rows (j + 1) + U * P + U * Q * F)
    (terminal : rows R ≤ F) :
    rows 0 ≤ F + R * U * P + R * U * Q * F := by
  induction R generalizing rows with
  | zero => simpa using terminal
  | succ R ih =>
      have tail : rows 1 ≤ F + R * U * P + R * U * Q * F :=
        ih (fun j => rows (j + 1))
          (fun j hj => oneApplication (j + 1) (Nat.succ_lt_succ hj)) terminal
      calc
        rows 0 ≤ rows 1 + U * P + U * Q * F := oneApplication 0 (Nat.succ_pos R)
        _ ≤ F + R * U * P + R * U * Q * F + U * P + U * Q * F := by gcongr
        _ = F + (R + 1) * U * P + (R + 1) * U * Q * F := by ring

/-- The shifted row recurrence from the explicit same-chain bound (§6, Uniformity
of the count). Positivity of Q is used to absorb the local rows. -/
theorem stageRowCount {R U P Q F : ℕ} (rows : ℕ → ℕ)
    (hQ : 1 ≤ Q)
    (oneApplication : ∀ j < R, rows j ≤ rows (j + 1) + U * P + U * Q * F)
    (terminal : rows R ≤ F) :
    rows 0 + P ≤ (1 + R * U * Q) * (F + P) := by
  have localRows : R * U * P ≤ R * U * Q * P := by
    calc
      R * U * P = R * U * 1 * P := by simp
      _ ≤ R * U * Q * P := by gcongr
  calc
    rows 0 + P ≤ F + R * U * P + R * U * Q * F + P :=
      Nat.add_le_add_right (physicalChainRows rows oneApplication terminal) P
    _ ≤ F + R * U * Q * P + R * U * Q * F + P := by gcongr
    _ = (1 + R * U * Q) * (F + P) := by ring

/-- Iterate the shifted stage recurrence, with the initial floors counted by UP (§6). -/
theorem iteratedStageRows {R U P Q : ℕ} (F : ℕ → ℕ)
    (initial : F 0 ≤ U * P)
    (step : ∀ j, F (j + 1) + P ≤ (1 + R * U * Q) * (F j + P)) (k : ℕ) :
    F k + P ≤ (U + 1) * P * (1 + R * U * Q) ^ k := by
  induction k with
  | zero =>
      calc
        F 0 + P ≤ U * P + P := Nat.add_le_add_right initial P
        _ = (U + 1) * P * (1 + R * U * Q) ^ 0 := by ring
  | succ k ih =>
      calc
        F (k + 1) + P ≤ (1 + R * U * Q) * (F k + P) := step k
        _ ≤ (1 + R * U * Q) * ((U + 1) * P * (1 + R * U * Q) ^ k) :=
          Nat.mul_le_mul_left _ ih
        _ = (U + 1) * P * (1 + R * U * Q) ^ (k + 1) := by rw [pow_succ]; ac_rfl

/-- The §6 row bound with all explicit powers of Q collected in one factor. -/
theorem iteratedStageRows_le_budget {R U P Q : ℕ} (hQ : 1 ≤ Q) (F : ℕ → ℕ)
    (initial : F 0 ≤ U * P)
    (step : ∀ j, F (j + 1) + P ≤ (1 + R * U * Q) * (F j + P)) (k : ℕ) :
    F k + P ≤ P * Q ^ k * (U + 1) * (1 + R * U) ^ k := by
  have factor : 1 + R * U * Q ≤ (1 + R * U) * Q := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right hQ _
  calc
    F k + P ≤ (U + 1) * P * (1 + R * U * Q) ^ k := iteratedStageRows F initial step k
    _ ≤ (U + 1) * P * ((1 + R * U) * Q) ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left factor k)
    _ = P * Q ^ k * (U + 1) * (1 + R * U) ^ k := by rw [mul_pow]; ac_rfl

/-- Starting over with at most N episodes, their count on a physical branch
is bounded by N times the product of the actual growth factors (§6). -/
theorem branchEpisodes {N : ℕ} (counts growth : ℕ → ℕ) (initial : counts 0 ≤ N)
    (step : ∀ j, counts (j + 1) ≤ counts j * growth j) (depth : ℕ) :
    counts depth ≤ N * ∏ j ∈ Finset.range depth, growth j := by
  induction depth with
  | zero => simpa using initial
  | succ depth ih =>
      calc
        counts (depth + 1) ≤ counts depth * growth depth := step depth
        _ ≤ (N * ∏ j ∈ Finset.range depth, growth j) * growth depth :=
          Nat.mul_le_mul_right _ ih
        _ = N * ∏ j ∈ Finset.range (depth + 1), growth j := by
          rw [Finset.prod_range_succ, mul_assoc]

/-- A product of growth factors at most Q fits even the padded capacity NQ (§6).
Apply this to each prefix and restart at every full input. -/
theorem branchEpisodes_le_capacity {N Q : ℕ} (counts growth : ℕ → ℕ)
    (initial : counts 0 ≤ N) (step : ∀ j, counts (j + 1) ≤ counts j * growth j)
    (depth : ℕ) (productBound : (∏ j ∈ Finset.range depth, growth j) ≤ Q) :
    counts depth ≤ N * Q :=
  (branchEpisodes counts growth initial step depth).trans (Nat.mul_le_mul_left N productBound)

/-- The depth of the largest resource signature after a increases (§6).
Adding h to both sides gives the recurrence without truncated subtraction. -/
theorem signatureDepth (h : ℕ) (depth : ℕ → ℕ) (initial : depth 0 = 0)
    (step : ∀ j, depth (j + 1) = h + 2 * depth j) (a : ℕ) :
    depth a = (2 ^ a - 1) * h := by
  have shifted : ∀ j, depth j + h = 2 ^ j * h := by
    intro j
    induction j with
    | zero => simp [initial]
    | succ j ih =>
        calc
          depth (j + 1) + h = 2 * (depth j + h) := by rw [step]; ring
          _ = 2 * (2 ^ j * h) := by rw [ih]
          _ = 2 ^ (j + 1) * h := by rw [pow_succ']; ring
  have positive : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
  have split := Nat.sub_add_cancel positive
  apply Nat.add_right_cancel (m := h)
  calc
    depth a + h = 2 ^ a * h := shifted a
    _ = ((2 ^ a - 1) + 1) * h := by rw [split]
    _ = (2 ^ a - 1) * h + h := by rw [Nat.add_mul, one_mul]

/-- The alphabet bound after a resource signature increases (§6).
The estimate V + 4VG ≤ 5VG uses the nonempty alphabet hypothesis. -/
theorem signatureAlphabet {V : ℕ} (alphabet : ℕ → ℕ) (initial : alphabet 0 = 1)
    (positive : ∀ j, 1 ≤ alphabet j)
    (step : ∀ j, alphabet (j + 1) ≤ V + 4 * V * alphabet j) (a : ℕ) :
    alphabet a ≤ (5 * V) ^ a := by
  induction a with
  | zero => simp [initial]
  | succ a ih =>
      have extra : V ≤ V * alphabet a := by
        simpa using Nat.mul_le_mul_left V (positive a)
      calc
        alphabet (a + 1) ≤ V + 4 * V * alphabet a := step a
        _ ≤ V * alphabet a + 4 * V * alphabet a := Nat.add_le_add_right extra _
        _ = (5 * V) * alphabet a := by ring
        _ ≤ (5 * V) * (5 * V) ^ a := Nat.mul_le_mul_left _ ih
        _ = (5 * V) ^ (a + 1) := by rw [pow_succ']

/-- The exponent identity at the end of §6, with R = k + 2. -/
theorem rowBudgetPower (Q k : ℕ) :
    (Q ^ (k + 2) * Q) * Q ^ (k + 1) = (Q ^ (k + 2)) ^ 2 := by
  calc
    (Q ^ (k + 2) * Q) * Q ^ (k + 1) = (Q ^ (k + 2) * Q ^ 1) * Q ^ (k + 1) := by simp
    _ = Q ^ ((k + 2) * 2) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    _ = (Q ^ (k + 2)) ^ 2 := pow_mul Q (k + 2) 2

/-- Once the residual factor is below Q, the row bound has room for the three
slab/cap rows. The manuscript obtains this inequality by taking large Q (§6). -/
theorem cappedRows_le_square {Q k U : ℕ} (hQ : 1 ≤ Q)
    (F : ℕ → ℕ)
    (initial : F 0 ≤ U * (Q ^ (k + 2) * Q))
    (step : ∀ j, F (j + 1) + Q ^ (k + 2) * Q ≤
      (1 + (k + 2) * U * Q) * (F j + Q ^ (k + 2) * Q))
    (reserve : (U + 1) * (1 + (k + 2) * U) ^ k < Q) :
    F k + 3 ≤ (Q ^ (k + 2)) ^ 2 := by
  let P := Q ^ (k + 2) * Q
  have iterated : F k + P ≤ P * Q ^ k * (U + 1) * (1 + (k + 2) * U) ^ k :=
    iteratedStageRows_le_budget hQ F initial step k
  have qTwo : 2 ≤ Q := by
    have : 0 < (U + 1) * (1 + (k + 2) * U) ^ k := by positivity
    omega
  have pLarge : 3 ≤ P := by
    dsimp [P]
    have h := Nat.pow_le_pow_left qTwo (k + 2)
    have h' : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      3 ≤ 2 ^ 2 * 2 := by decide
      _ ≤ Q ^ (k + 2) * Q := Nat.mul_le_mul (h'.trans h) qTwo
  calc
    F k + 3 ≤ F k + P := Nat.add_le_add_left pLarge _
    _ ≤ P * Q ^ k * (U + 1) * (1 + (k + 2) * U) ^ k := iterated
    _ = (P * Q ^ k) * ((U + 1) * (1 + (k + 2) * U) ^ k) := by ac_rfl
    _ ≤ P * Q ^ k * Q := Nat.mul_le_mul_left _ reserve.le
    _ = (Q ^ (k + 2)) ^ 2 := by
      rw [mul_assoc, ← pow_succ]
      exact rowBudgetPower Q k

open Filter

/-- Make the row and episode reserves in §6 precise along any unbounded base sequence,
including the permitted powers of L. The exponent is (R+1)c_t/r in the manuscript.
It is enough to majorize the integer budget U by a fixed constant times that power. -/
theorem eventualBudgetReserve (R k : ℕ) {C exponent : ℝ} (hC : 0 ≤ C)
    (nonneg : 0 ≤ exponent) (subpower : ((k : ℝ) + 1) * exponent < 1)
    (Q U : ℕ → ℕ) (unbounded : Tendsto Q atTop atTop)
    (envelope : ∀ᶠ n in atTop, (U n : ℝ) ≤ C * (Q n : ℝ) ^ exponent) :
    ∀ᶠ n in atTop, (U n + 1) * (1 + R * U n) ^ k < Q n := by
  let A := (C + 1) * (1 + (R : ℝ) * C) ^ k
  let δ := 1 - ((k : ℝ) + 1) * exponent
  have δpos : 0 < δ := sub_pos.mpr subpower
  have castUnbounded : Tendsto (fun n => (Q n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp unbounded
  have reserve : ∀ᶠ n in atTop, A < (Q n : ℝ) ^ δ :=
    ((tendsto_rpow_atTop δpos).comp castUnbounded).eventually_gt_atTop A
  filter_upwards [envelope, reserve, castUnbounded.eventually_ge_atTop (1 : ℝ)] with n hU hA hq
  have qpos : 0 < (Q n : ℝ) := zero_lt_one.trans_le hq
  have qpow : 1 ≤ (Q n : ℝ) ^ exponent := Real.one_le_rpow hq nonneg
  have first : (U n : ℝ) + 1 ≤ (C + 1) * (Q n : ℝ) ^ exponent := by
    rw [add_mul, one_mul]
    exact add_le_add hU qpow
  have second : 1 + (R : ℝ) * U n ≤ (1 + (R : ℝ) * C) * (Q n : ℝ) ^ exponent := by
    rw [add_mul, one_mul, mul_assoc]
    exact add_le_add qpow (mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg R))
  have combined :
      ((U n : ℝ) + 1) * (1 + (R : ℝ) * U n) ^ k < (Q n : ℝ) := by
    calc
      ((U n : ℝ) + 1) * (1 + (R : ℝ) * U n) ^ k ≤
          ((C + 1) * (Q n : ℝ) ^ exponent) *
            (((1 + (R : ℝ) * C) * (Q n : ℝ) ^ exponent) ^ k) := by gcongr
      _ = A * (Q n : ℝ) ^ (((k : ℝ) + 1) * exponent) := by
        rw [mul_pow]
        have mulExponent : (Q n : ℝ) ^ (((k : ℝ) + 1) * exponent) =
            ((Q n : ℝ) ^ exponent) ^ k * (Q n : ℝ) ^ exponent := by
          rw [add_mul, one_mul, Real.rpow_add qpos, mul_comm (k : ℝ) exponent,
            Real.rpow_mul qpos.le, Real.rpow_natCast]
        rw [mulExponent]
        unfold A
        ac_rfl
      _ < (Q n : ℝ) ^ δ * (Q n : ℝ) ^ (((k : ℝ) + 1) * exponent) :=
        mul_lt_mul_of_pos_right hA (Real.rpow_pos_of_pos qpos _)
      _ = (Q n : ℝ) := by
        rw [← Real.rpow_add qpos]
        have total : δ + ((k : ℝ) + 1) * exponent = 1 := by dsimp [δ]; ring
        rw [total, Real.rpow_one]
  exact_mod_cast combined

end HirschJournal
