import HirschJournal.Pins

/-!
# Appendix A.2. Joint passage through all earlier screens

The empirical input to a screen is the collection of rank comparisons
at its own or earlier cutoffs. All conditions beyond these comparisons
are deterministic statements about the law.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.AppendixA2.RankGrid

variable {Key Site : Type} [Fintype (Key ⊕ Site)] {h : ℕ} (grid : RankGrid h)
  (permit : Site → ℝ) (permit_pos : ∀ j, 0 < permit j) (permit_le : ∀ j, permit j ≤ 1)
  {now : ℕ} (now_le : now ≤ h + 1) (now_pos : 0 < grid.below now)

abbrev state (Key Site : Type) (h : ℕ) := Coordinate Key Site h

private def nowLaw : Pins (Key ⊕ Site) (state Key Site h) := grid.law permit permit_pos permit_le now now_le now_pos

private theorem earlier_le (r : Fin (now + 1)) : r.val ≤ now := Nat.lt_succ_iff.mp r.isLt

private def pastLaw (r : Fin (now + 1)) : Pins (Key ⊕ Site) (state Key Site h) :=
  grid.law permit permit_pos permit_le r.val ((earlier_le r).trans now_le)
    (now_pos.trans_le (grid.decreasing (earlier_le r)))

variable (bad : (r : Fin (now + 1)) → Key → ((Key ⊕ Site) → Fin (r.val + 1) → Bool) → Prop)
  (threshold : Fin (now + 1) → ℕ → ℝ) (d : ℕ)

def check (r : Fin (now + 1)) (g : Key) (x : Pins.Draw (state Key Site h)) : Prop :=
  (grid.pastLaw permit permit_pos permit_le now_le now_pos r).screen
    (fun y => bad r g (fun i => observe r.val i (y i))) d (threshold r) x

/-- The raw pins for all keys and the screens at each cutoff through `now`. -/
def passesThrough (site : Key → Site) (B : Finset Key) (x : Pins.Draw (state Key Site h)) : Prop :=
  (grid.nowLaw permit permit_pos permit_le now_le now_pos).present (cutPins site B) x ∧
  ∀ r : Fin (now + 1), ∀ g ∈ B, grid.check permit permit_pos permit_le now_le now_pos bad threshold d r g x

omit [Fintype (Key ⊕ Site)] in
private theorem passed_earlier (r : Fin (now + 1)) {i : Key ⊕ Site} {x : Coordinate Key Site h i}
    (h : (grid.nowLaw permit permit_pos permit_le now_le now_pos).succeeds i x) :
    (grid.pastLaw permit permit_pos permit_le now_le now_pos r).succeeds i x := by
  cases i with
  | inl g => exact (earlier_le r).trans h
  | inr j => exact h

private theorem check_observed (r : Fin (now + 1)) (g : Key) :
    ∃ F : ((Key ⊕ Site) → Fin (r.val + 1) → Bool) → Prop,
      ∀ x, grid.check permit permit_pos permit_le now_le now_pos bad threshold d r g x ↔
        F (fun i => observe r.val i (x i)) := by
  let old : Pins (Key ⊕ Site) (state Key Site h) := grid.pastLaw permit permit_pos permit_le now_le now_pos r
  let E := fun x : Pins.Draw (state Key Site h) => bad r g (fun i => observe r.val i (x i))
  let F := fun o : (Key ⊕ Site) → Fin (r.val + 1) → Bool =>
    ¬bad r g o ∧ ∀ T : Finset (Key ⊕ Site), T.card ≤ d → (∀ i ∈ T, o i (Fin.last r.val) = true) →
      old.given E T ≤ threshold r T.card
  refine ⟨F,fun x => ?_⟩
  have hc (i : Key ⊕ Site) :
      old.succeeds i (x i) ↔ observe r.val i (x i) (Fin.last r.val) = true := by
    cases i with
    | inl k => exact decide_eq_true_iff.symm
    | inr j => rfl
  change (¬E x ∧ ∀ T : Finset (Key ⊕ Site), T.card ≤ d → old.present T x → _) ↔ F _
  constructor
  · rintro ⟨hbad, hCheck⟩
    exact ⟨hbad, fun T hT h => hCheck T hT (fun i hi => (hc i).mpr (h i hi))⟩
  · rintro ⟨hbad, hCheck⟩
    exact ⟨hbad, fun T hT h => hCheck T hT (fun i hi => (hc i).mp (h i hi))⟩

/-- Appendix A.2. Compatible subset thresholds suffice for a set of
keys to pass every screen jointly with probability at least half of its
raw pin weight. -/
theorem joint_passesThrough_of_compatible (site : Key → Site) (B : Finset Key)
    (hcard : (cutPins site B).card ≤ d)
    (mono : ∀ r, Monotone (threshold r)) (pos : ∀ r j, 0 < threshold r j)
    (cube : ∀ r j, j < d → threshold r j ≤ (threshold r (j + 1)) ^ 3)
    (small : ∀ r, threshold r d ≤ 1 / 2)
    (total : ∑ rg ∈ (Finset.univ : Finset (Fin (now + 1))).product B,
      (1 + 4 * ((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d) * threshold rg.1 d ≤ 1 / 2)
    (compatible : ∀ r g, g ∈ B → ∀ S : Finset (Key ⊕ Site), S ⊆ cutPins site B →
      (grid.pastLaw permit permit_pos permit_le now_le now_pos r).given
        (fun y => bad r g (fun i => observe r.val i (y i))) S ≤ threshold r S.card) :
    let q := grid.nowLaw permit permit_pos permit_le now_le now_pos
    q.weight (cutPins site B) / 2 ≤ q.prob
      (grid.passesThrough permit permit_pos permit_le now_le now_pos bad threshold d site B) := by
  intro q
  let P := cutPins site B
  let C := (Finset.univ : Finset (Fin (now + 1))).product B
  let keep := fun rg : Fin (now + 1) × Key => grid.check permit permit_pos permit_le now_le now_pos bad threshold d rg.1 rg.2
  let fail := fun rg : Fin (now + 1) × Key => fun x => ¬ keep rg x
  let bound := fun rg : Fin (now + 1) × Key => (1 + 4 * ((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d) * threshold rg.1 d
  have each (rg : Fin (now + 1) × Key) (hrg : rg ∈ C) : q.given (fail rg) P ≤ bound rg := by
    let old : Pins (Key ⊕ Site) (state Key Site h) := grid.pastLaw permit permit_pos permit_le now_le now_pos rg.1
    let E := fun x : Pins.Draw (state Key Site h) => bad rg.1 rg.2 (fun i => observe rg.1.val i (x i))
    have compat (S : Finset (Key ⊕ Site)) (sub : S ⊆ P) : old.given E S ≤ threshold rg.1 S.card := by
      exact compatible rg.1 rg.2 (Finset.mem_product.mp hrg).2 S sub
    have hbound := old.screen_failure_bound E d (threshold rg.1) (mono _) (pos _) (cube _) (small _) P hcard compat
    obtain ⟨F, hF⟩ := grid.check_observed permit permit_pos permit_le now_le now_pos bad threshold d rg.1 rg.2
    have he : fail rg = fun x => ¬ F (fun i => observe rg.1.val i (x i)) := by
      funext x
      exact propext (not_congr (hF x))
    have same := grid.earlier_screen_given permit permit_pos permit_le (earlier_le rg.1) now_le now_pos P (fun o => ¬ F o)
    change old.given _ P = q.given _ P at same
    change old.given (fail rg) P ≤ _ at hbound
    rw [he] at hbound ⊢
    exact same.symm.trans_le hbound
  have hchecks := q.joint_passage C keep P bound each total
  have hall : (fun x : Pins.Draw (state Key Site h) => ∀ rg ∈ C, keep rg x) =
      fun x => ∀ r : Fin (now + 1), ∀ g ∈ B,
        grid.check permit permit_pos permit_le now_le now_pos bad threshold d r g x := by
    funext x
    apply propext
    constructor
    · intro holds r g hg
      exact holds (r,g) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hg⟩)
    · rintro holds ⟨r,g⟩ hrg
      exact holds r g (Finset.mem_product.mp hrg).2
  rw [hall] at hchecks
  unfold Pins.given at hchecks
  have exactPin : (fun x => (∀ r : Fin (now + 1), ∀ g ∈ B,
      grid.check permit permit_pos permit_le now_le now_pos bad threshold d r g x) ∧ q.present P x) =
        grid.passesThrough permit permit_pos permit_le now_le now_pos bad threshold d site B := by
    funext x
    exact propext and_comm
  rw [exactPin] at hchecks
  have product := (le_div_iff₀ (q.weight_positive P)).mp hchecks
  linarith only [product]

/-- Appendix A.2. A set of keys that can pass every screen passes them
jointly with conditional probability at least one half given its pins,
provided the sum of the individual screen costs is at most one half. -/
theorem joint_passesThrough (site : Key → Site) (B : Finset Key)
    (hcard : (cutPins site B).card ≤ d)
    (mono : ∀ r, Monotone (threshold r)) (pos : ∀ r j, 0 < threshold r j)
    (cube : ∀ r j, j < d → threshold r j ≤ (threshold r (j + 1)) ^ 3)
    (small : ∀ r, threshold r d ≤ 1 / 2)
    (total : ∑ rg ∈ (Finset.univ : Finset (Fin (now + 1))).product B,
      (1 + 4 * ((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d) * threshold rg.1 d ≤ 1 / 2)
    (possible : ∃ x, grid.passesThrough permit permit_pos permit_le now_le now_pos bad threshold d site B x) :
    let q := grid.nowLaw permit permit_pos permit_le now_le now_pos
    q.weight (cutPins site B) / 2 ≤ q.prob
      (grid.passesThrough permit permit_pos permit_le now_le now_pos bad threshold d site B) := by
  obtain ⟨x,hx⟩ := possible
  apply grid.joint_passesThrough_of_compatible permit permit_pos permit_le now_le now_pos bad threshold d site B
    hcard mono pos cube small total
  intro r g hg S sub
  exact (hx.2 r g hg).2 S ((Finset.card_le_card sub).trans hcard)
    (fun i hi => grid.passed_earlier permit permit_pos permit_le now_le now_pos r (hx.1 i (sub hi)))

end HirschJournal.AppendixA2.RankGrid
