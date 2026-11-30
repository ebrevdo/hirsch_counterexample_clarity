import HirschJournal.Reflection
import HirschJournal.FixedSiteLaw

/-!
# Appendix A.1–A.4. The draw law under reflection

The rank coordinates remain the same and permission coordinates are
permuted with the sites. A reflection preserves the measure and each
success event at every cutoff.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} [Fintype V] {slots : ℕ} (G : Board V slots) {count : ℕ}
  (bound : ∀ u, G.layer u < 3*count)

omit [Fintype V] in
private theorem bounded_site (bound : ∀ u, G.layer u < 3*count) (u : V) : G.site u < count :=
  (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3)).mpr (by simpa [mul_comm] using bound u)

omit [Fintype V] in
private theorem mirror_site_cancel (u : V) : count-1-(G.reflect bound).site u = G.site u := by
  rw [G.reflect_site bound]
  have h := G.bounded_site bound u
  omega

private def mirrorTo (s : G.Site) : (G.reflect bound).Site := by
  refine ⟨count-1-s.val,?_⟩
  obtain ⟨u,_,eq⟩ := Finset.mem_image.mp s.prop
  exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,(G.reflect_site bound u).trans (congrArg (count-1-·) eq)⟩

private def mirrorFrom (s : (G.reflect bound).Site) : G.Site := by
  refine ⟨count-1-s.val,?_⟩
  obtain ⟨u,_,eq⟩ := Finset.mem_image.mp s.prop
  exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,(G.mirror_site_cancel bound u).symm.trans (congrArg (count-1-·) eq)⟩

/-- Reflection permutes the permission coordinates. -/
def mirrorSites : G.Site ≃ (G.reflect bound).Site where
  toFun := G.mirrorTo bound
  invFun := G.mirrorFrom bound
  left_inv s := by
    apply Subtype.ext
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp s.prop
    change count-1-(count-1-s.val) = s.val
    rw [← hu,← G.reflect_site bound,G.mirror_site_cancel bound]
  right_inv s := by
    apply Subtype.ext
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp s.prop
    change count-1-(count-1-s.val) = s.val
    rw [← hu,G.mirror_site_cancel bound,← G.reflect_site bound]

@[simp] theorem mirrorSiteName (u : V) : G.mirrorSites bound (G.siteName u) = (G.reflect bound).siteName u :=
  Subtype.ext (G.reflect_site bound u).symm

def mirrorPins : G.Pin ≃ (G.reflect bound).Pin := Equiv.sumCongr (Equiv.refl V) (G.mirrorSites bound)

abbrev RankDraw (G : Board V slots) (h : ℕ) := Pins.Draw (RankGrid.Coordinate V G.Site h)

/-- The reflected sample assigns the original permission to the permuted
site. Its key ranks are exactly the original ranks. -/
def mirrorDraw {h : ℕ} : G.RankDraw h ≃ (G.reflect bound).RankDraw h where
  toFun x
    | .inl g => x (.inl g)
    | .inr j => x (.inr ((G.mirrorSites bound).symm j))
  invFun x
    | .inl g => x (.inl g)
    | .inr j => x (.inr ((G.mirrorSites bound) j))
  left_inv x := by
    funext i
    cases i with
    | inl g => rfl
    | inr j =>
      change x (.inr ((G.mirrorSites bound).symm ((G.mirrorSites bound) j))) = x (.inr j)
      rw [Equiv.symm_apply_apply]
  right_inv x := by
    funext i
    cases i with
    | inl g => rfl
    | inr j =>
      change x (.inr ((G.mirrorSites bound) ((G.mirrorSites bound).symm j))) = x (.inr j)
      rw [Equiv.apply_symm_apply]

variable {h : ℕ} (grid : RankGrid h) {p : ℝ} (positive : 0 < p) (le : p ≤ 1)
  {r : ℕ} (rle : r ≤ h+1) (rpos : 0 < grid.below r)

def rateLaw : Pins G.Pin (RankGrid.Coordinate V G.Site h) :=
  grid.law (fun _ => p) (fun _ => positive) (fun _ => le) r rle rpos

section
attribute [local instance 10000] Classical.propDecidable

/-- Uniform site permissions and rank cutoffs are preserved. -/
theorem mirrorLaw_prob (E : G.RankDraw h → Prop) :
    ((G.reflect bound).rateLaw grid positive le rle rpos).prob
      (fun x => E ((G.mirrorDraw bound).symm x)) = (G.rateLaw grid positive le rle rpos).prob E := by
  let orig := G.rateLaw grid positive le rle rpos
  let mirror := (G.reflect bound).rateLaw grid positive le rle rpos
  let e := G.mirrorDraw (h:=h) bound
  have same (x : G.RankDraw h) : orig.mass x = mirror.mass (e x) := by
    unfold Pins.mass
    apply Fintype.prod_equiv (G.mirrorPins bound)
    intro i
    cases i with
    | inl g => rfl
    | inr s =>
      change orig.atom (.inr s) (x (.inr s)) =
        mirror.atom (.inr ((G.mirrorSites bound) s)) (x (.inr ((G.mirrorSites bound).symm ((G.mirrorSites bound) s))))
      rw [Equiv.symm_apply_apply]
      rfl
  change mirror.prob (fun x => E (e.symm x)) = orig.prob E
  symm
  unfold Pins.prob Pins.mean
  apply Fintype.sum_equiv e
  intro x
  rw [same]
  by_cases yes : E x <;> simp [Pins.ind,yes]

theorem mirrorLaw_prob_to (E : (G.reflect bound).RankDraw h → Prop) :
    (G.rateLaw grid positive le rle rpos).prob (fun x => E (G.mirrorDraw bound x)) =
      ((G.reflect bound).rateLaw grid positive le rle rpos).prob E := by
  have h := G.mirrorLaw_prob bound grid positive le rle rpos (fun x => E (G.mirrorDraw bound x))
  simpa only [Equiv.apply_symm_apply] using h.symm

theorem mirrorLaw_success (x : G.RankDraw h) (i : G.Pin) :
    (G.rateLaw grid positive le rle rpos).succeeds i (x i) ↔
      ((G.reflect bound).rateLaw grid positive le rle rpos).succeeds (G.mirrorPins bound i)
        (G.mirrorDraw bound x (G.mirrorPins bound i)) := by
  cases i with
  | inl g => rfl
  | inr s =>
    change (x (.inr s) : Bool) = true ↔
      (x (.inr ((G.mirrorSites bound).symm (G.mirrorSites bound s))) : Bool) = true
    rw [Equiv.symm_apply_apply]

theorem mirrorLaw_present (x : G.RankDraw h) (S : Finset G.Pin) :
    (G.rateLaw grid positive le rle rpos).present S x ↔
      ((G.reflect bound).rateLaw grid positive le rle rpos).present (S.map (G.mirrorPins bound).toEmbedding)
        (G.mirrorDraw bound x) := by
  constructor
  · intro hp i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact (G.mirrorLaw_success bound grid positive le rle rpos x j).mp (hp j hj)
  · intro hp i hi
    exact (G.mirrorLaw_success bound grid positive le rle rpos x i).mpr (hp _ (Finset.mem_map.mpr ⟨i,hi,rfl⟩))

theorem mirrorLaw_weight (S : Finset G.Pin) : (G.rateLaw grid positive le rle rpos).weight S =
    ((G.reflect bound).rateLaw grid positive le rle rpos).weight (S.map (G.mirrorPins bound).toEmbedding) := by
  rw [← Pins.prob_present,← Pins.prob_present,← G.mirrorLaw_prob_to bound grid positive le rle rpos]
  congr 1
  funext x
  exact propext (G.mirrorLaw_present bound grid positive le rle rpos x S)

/-- Prescribing pins commutes with reflecting the uniform site law. -/
theorem mirrorLaw_given (E : (G.reflect bound).RankDraw h → Prop) (S : Finset G.Pin) :
    (G.rateLaw grid positive le rle rpos).given (fun x => E (G.mirrorDraw bound x)) S =
      ((G.reflect bound).rateLaw grid positive le rle rpos).given E (S.map (G.mirrorPins bound).toEmbedding) := by
  rw [Pins.given,Pins.given,G.mirrorLaw_weight bound grid positive le rle rpos,
    ← G.mirrorLaw_prob_to bound grid positive le rle rpos]
  congr 2
  funext x
  exact propext (and_congr_right (fun _ => G.mirrorLaw_present bound grid positive le rle rpos x S))

/-- Appendix A.2. Normalizing the event to the original pin indices
preserves the complete screen, including every conditional threshold. -/
theorem mirrorLaw_screen (E : (G.reflect bound).RankDraw h → Prop) (d : ℕ) (α : ℕ → ℝ)
    (x : G.RankDraw h) :
    (G.rateLaw grid positive le rle rpos).screen (fun y => E (G.mirrorDraw bound y)) d α x ↔
      ((G.reflect bound).rateLaw grid positive le rle rpos).screen E d α (G.mirrorDraw bound x) := by
  let e := G.mirrorPins bound
  constructor
  · rintro ⟨good,check⟩
    refine ⟨good,fun T size present => ?_⟩
    let S := T.map e.symm.toEmbedding
    have eq : S.map e.toEmbedding = T := by
      unfold S
      rw [Finset.map_map]
      have inv : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl _ := by
        ext i
        exact e.apply_symm_apply i
      rw [inv,Finset.map_refl]
    have sizeS : S.card ≤ d := by simpa only [S,Finset.card_map] using size
    have presentS := (G.mirrorLaw_present bound grid positive le rle rpos x S).mpr (eq.symm ▸ present)
    have out := check S sizeS presentS
    rw [G.mirrorLaw_given bound grid positive le rle rpos E S,eq] at out
    simpa only [S,Finset.card_map] using out
  · rintro ⟨good,check⟩
    refine ⟨good,fun S size present => ?_⟩
    rw [G.mirrorLaw_given bound grid positive le rle rpos E S]
    have h := check (S.map e.toEmbedding) (by simpa only [Finset.card_map] using size)
      ((G.mirrorLaw_present bound grid positive le rle rpos x S).mp present)
    simpa only [Finset.card_map] using h

private theorem mirror_replacement (coords : Finset G.Pin) (fixed x : G.RankDraw h) :
    G.mirrorDraw bound (Pins.replace coords fixed x) =
      Pins.replace (coords.map (G.mirrorPins bound).toEmbedding) (G.mirrorDraw bound fixed) (G.mirrorDraw bound x) := by
  funext i
  have mapped (i : G.Pin) : G.mirrorPins bound i ∈ coords.map (G.mirrorPins bound).toEmbedding ↔ i ∈ coords := by
    constructor
    · intro hm
      obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp hm
      exact (G.mirrorPins bound).injective eq ▸ hj
    · intro hi
      exact Finset.mem_map.mpr ⟨i,hi,rfl⟩
  cases i with
  | inl g =>
    change (if (.inl g : G.Pin) ∈ coords then fixed (.inl g) else x (.inl g)) =
      if (.inl g : (G.reflect bound).Pin) ∈ coords.map (G.mirrorPins bound).toEmbedding then fixed (.inl g) else x (.inl g)
    exact if_congr (mapped (.inl g)).symm rfl rfl
  | inr s =>
    let j := (G.mirrorSites bound).symm s
    have hm : (.inr s : (G.reflect bound).Pin) ∈ coords.map (G.mirrorPins bound).toEmbedding ↔ (.inr j : G.Pin) ∈ coords := by
      have eq : G.mirrorPins bound (.inr j) = .inr s := congrArg Sum.inr ((G.mirrorSites bound).apply_symm_apply s)
      rw [← eq]
      exact mapped _
    change (if (.inr j : G.Pin) ∈ coords then fixed (.inr j) else x (.inr j)) =
      if (.inr s : (G.reflect bound).Pin) ∈ coords.map (G.mirrorPins bound).toEmbedding then fixed (.inr j) else x (.inr j)
    exact if_congr hm.symm rfl rfl

/-- Reflection preserves every fixed-values experiment, including the
actual assigned ranks and permission at a site that is ignored. -/
theorem mirror_fixed_prob (coords : Finset G.Pin) (fixed : G.RankDraw h)
    (E : (G.reflect bound).RankDraw h → Prop) :
    ((G.rateLaw grid positive le rle rpos).fixedLaw coords fixed).prob (fun x => E (G.mirrorDraw bound x)) =
      (((G.reflect bound).rateLaw grid positive le rle rpos).fixedLaw
        (coords.map (G.mirrorPins bound).toEmbedding) (G.mirrorDraw bound fixed)).prob E := by
  rw [Pins.fixedLaw_prob,Pins.fixedLaw_prob,← G.mirrorLaw_prob_to bound grid positive le rle rpos]
  congr 1
  funext x
  exact congrArg E (G.mirror_replacement bound coords fixed x)

end

end HirschJournal.Marking.Board
