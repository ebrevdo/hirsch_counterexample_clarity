module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-!
# The labels used to distinguish sites (§5.2)

The comparison on pairs is the one in Alon, Attiya, Dolev, Dubois,
Potop-Butucaru and Tixeuil, §4, Lemma 2. The journal fixes an orientation on
incomparable pairs and evaluates the site polynomials over the integers.
-/

@[expose] public section

namespace HirschJournal.SiteLabels

/-- A position in §5.2. With `k = 2*r` the ground set has `2*r*(2*r+1)+1` points. -/
structure Position (k : ℕ) where
  point : Fin (k * (k + 1) + 1)
  marks : Finset (Fin (k * (k + 1) + 1))
  card_marks : marks.card ≤ k
  fresh : point ∉ marks

instance (k : ℕ) : Finite (Position k) :=
  Finite.of_injective (fun x : Position k => (x.point, x.marks)) (by
    rintro ⟨p, s, _, _⟩ ⟨q, t, _, _⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl)

noncomputable instance (k : ℕ) : Fintype (Position k) := Fintype.ofFinite _

instance (k : ℕ) : Nonempty (Position k) :=
  ⟨⟨0, ∅, by simp, by simp⟩⟩

variable {k : ℕ}

/-- The comparison that forces an orientation, before resolving ties (§5.2). -/
def Forces (x y : Position k) : Prop := y.point ∈ x.marks ∧ x.point ∉ y.marks

/-- Resolve unforced comparisons using any fixed strict total order, as in §5.2. -/
def PointsTo (tie : Position k → Position k → Prop) (x y : Position k) : Prop :=
  Forces x y ∨ (¬ Forces y x ∧ tie x y)

/-- The orientation in §5.2 chooses exactly one direction for each pair of distinct positions. -/
theorem pointsTo_tournament (tie : Position k → Position k → Prop)
    (htie : ∀ x y, x ≠ y → (tie x y ↔ ¬ tie y x)) {x y : Position k} (hne : x ≠ y) :
    PointsTo tie x y ↔ ¬ PointsTo tie y x := by
  have incompatible : Forces x y → ¬ Forces y x := fun h h' => h.2 h'.1
  by_cases h : Forces x y
  · simp [PointsTo, h, incompatible h]
  by_cases h' : Forces y x
  · simp [PointsTo, h, h']
  simpa [PointsTo, h, h'] using htie x y hne

/-- The common predecessor in §5.2. Mark every chosen first entry and pick a new
first entry outside the union of the chosen marks and first entries. -/
theorem exists_common_predecessor (tie : Position k → Position k → Prop)
    (B : Finset (Position k)) (hB : B.card ≤ k) :
    ∃ x : Position k, x ∉ B ∧ ∀ y ∈ B, PointsTo tie x y := by
  classical
  let used := B.biUnion fun y => insert y.point y.marks
  have hused : used.card ≤ k * (k + 1) := calc
    used.card ≤ ∑ y ∈ B, (insert y.point y.marks).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ B, (k + 1) := Finset.sum_le_sum fun y _ =>
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right y.card_marks 1)
    _ = B.card * (k + 1) := by simp
    _ ≤ k * (k + 1) := Nat.mul_le_mul_right _ hB
  have hlt : used.card < (Finset.univ : Finset (Fin (k * (k + 1) + 1))).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Nat.lt_succ_of_le hused
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have avoid (y : Position k) (hy : y ∈ B) : i ∉ insert y.point y.marks :=
    fun h => hi (Finset.mem_biUnion.mpr ⟨y, hy, h⟩)
  have hfresh : i ∉ B.image Position.point := by
    rintro h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    exact avoid y hy (Finset.mem_insert_self _ _)
  let x : Position k := ⟨i, B.image Position.point, Finset.card_image_le.trans hB, hfresh⟩
  refine ⟨x, fun hx => hfresh (Finset.mem_image_of_mem _ hx), fun y hy => Or.inl ?_⟩
  exact ⟨Finset.mem_image_of_mem _ hy, fun h => avoid y hy (Finset.mem_insert_of_mem h)⟩

/-- The site test in §5.2. Two integer polynomials of degree below `r` have a
common list of `r` evaluation labels only if the polynomials are equal. -/
theorem polynomial_eq_of_shared_labels {r : ℕ} {p q : Polynomial ℤ}
    (hp : p.natDegree < r) (hq : q.natDegree < r) (positions : Finset ℤ)
    (hcard : r ≤ positions.card) (shared : ∀ i ∈ positions, p.eval i = q.eval i) : p = q :=
  Polynomial.eq_of_natDegree_lt_card_of_eval_eq' p q positions shared
    ((max_lt hp hq).trans_le hcard)

end HirschJournal.SiteLabels
