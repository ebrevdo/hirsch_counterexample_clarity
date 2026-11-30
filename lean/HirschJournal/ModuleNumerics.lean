import HirschJournal.ModuleAlternative
import HirschJournal.NativeStates
import HirschJournal.Join

/-!
# Installing the numerical-state price tests

Every test is indexed by its site, index bundle and star. Its positive
coefficients are exactly the star's site labels. The selection used by
the local vertex proof is the actual numerical-state selection of §5.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler.Numerics

open NativeStates

variable {Site Index : Type} [Fintype Index] {r alphabet : ℕ}

abbrev Test (Site Index : Type) (r : ℕ) := Site × Index × Star r

def labelEmbedding (code : SiteCode Site r alphabet) (site : Site) (index : Index) :
    Position r ↪ Label Index r alphabet :=
  ⟨code.label site index, fun _ _ h => congrArg (fun i : Label Index r alphabet => i.2.1) h⟩

def positionWeight (τ : ℝ) (test : Star r) (p : Position r) : ℝ := by
  classical
  exact ((if p = test.leader then 1 else 0) + if p ∈ test.followers then τ else 0) /
    (1 + τ * (r - 1 : ℕ))

theorem positive_positionWeight {τ : ℝ} (hτ : 0 < τ) (test : Star r) (p : Position r) :
    0 < positionWeight τ test p ↔ p ∈ test.support := by
  classical
  have hden : 0 < 1 + τ * (r - 1 : ℕ) := by positivity
  rw [test.mem_support]
  by_cases hl : p = test.leader
  · subst p
    by_cases hf : test.leader ∈ test.followers
    · simp [positionWeight, hf, hden, show 0 < 1 + τ by positivity]
    · simp [positionWeight, hf, hden]
  · by_cases hf : p ∈ test.followers <;> simp [positionWeight, hl, hf, hden, hτ]

theorem nonnegative_positionWeight {τ : ℝ} (hτ : 0 < τ) (test : Star r) (p : Position r) :
    0 ≤ positionWeight τ test p := by
  classical
  unfold positionWeight
  apply div_nonneg _ (by positivity)
  split <;> split <;> positivity

theorem position_weightedPrice (τ : ℝ) (test : Star r) (u : Position r → ℝ) :
    ∑ p, positionWeight τ test p * u p = test.normalizedPrice τ u := by
  classical
  unfold positionWeight Star.normalizedPrice Star.rawPrice
  simp only [div_eq_mul_inv]
  simp_rw [mul_right_comm _ ((1 + τ * (r - 1 : ℕ))⁻¹) (u _)]
  rw [← Finset.sum_mul]
  congr 1
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_filter]
  simp [Finset.mul_sum]

def testWeight (code : SiteCode Site r alphabet) (τ : ℝ) (test : Test Site Index r) :
    Label Index r alphabet → ℝ :=
  Coordinate.extend (labelEmbedding code test.1 test.2.1) (positionWeight τ test.2.2)

theorem weighted_price (code : SiteCode Site r alphabet) (τ : ℝ) (test : Test Site Index r)
    (u : Label Index r alphabet → ℝ) :
    ∑ i, testWeight code τ test i * u i =
      test.2.2.normalizedPrice τ (u ∘ code.label test.1 test.2.1) := by
  have h := Coordinate.sum_extend (labelEmbedding code test.1 test.2.1) u
    (positionWeight τ test.2.2)
  simp_rw [mul_comm (u _)] at h
  rw [← position_weightedPrice]
  exact h

omit [Fintype Index] in
theorem positive_weight {τ : ℝ} (hτ : 0 < τ) (code : SiteCode Site r alphabet)
    (test : Test Site Index r) (i : Label Index r alphabet) :
    0 < testWeight code τ test i ↔ ∃ p ∈ test.2.2.support, code.label test.1 test.2.1 p = i := by
  classical
  let e := labelEmbedding code test.1 test.2.1
  by_cases h : ∃ p, e p = i
  · obtain ⟨p, rfl⟩ := h
    unfold testWeight
    change 0 < Coordinate.extend e (positionWeight τ test.2.2) (e p) ↔ _
    rw [Coordinate.extend_at, positive_positionWeight hτ]
    exact ⟨fun hp => ⟨p, hp, rfl⟩, fun ⟨q, hq, he⟩ => e.injective he ▸ hq⟩
  · unfold testWeight
    change 0 < Coordinate.extend e (positionWeight τ test.2.2) i ↔ _
    rw [Coordinate.extend_outside e _ h]
    exact iff_of_false (lt_irrefl 0) (fun ⟨p, _, hp⟩ => h ⟨p,hp⟩)

omit [Fintype Index] in
theorem weight_nonnegative {τ : ℝ} (hτ : 0 < τ) (code : SiteCode Site r alphabet)
    (test : Test Site Index r) (i : Label Index r alphabet) :
    0 ≤ testWeight code τ test i := by
  classical
  let e := labelEmbedding code test.1 test.2.1
  by_cases h : ∃ p, e p = i
  · obtain ⟨p, rfl⟩ := h
    change 0 ≤ Coordinate.extend e (positionWeight τ test.2.2) (e p)
    rw [Coordinate.extend_at]
    exact nonnegative_positionWeight hτ _ _
  · change 0 ≤ Coordinate.extend e (positionWeight τ test.2.2) i
    rw [Coordinate.extend_outside e _ h]

theorem weight_sum_one {τ : ℝ} (hτ : 0 < τ) (code : SiteCode Site r alphabet)
    (test : Test Site Index r) :
    ∑ i, testWeight code τ test i = 1 := by
  have h := weighted_price code τ test (fun _ => 1)
  simpa [Star.normalizedPrice, Star.rawPrice, test.2.2.count,
    div_self (show 1 + τ * (r - 1 : ℕ) ≠ 0 by positivity)] using h

/-- Transfer the normalized own-star conclusion to the physical label space. -/
theorem select_weighted_label (code : SiteCode Site r alphabet) (current : Site)
    {τ K e : ℝ} (hτ : 0 < τ) (index : Index)
    (select : ∀ price : Position r → ℝ, (∀ p, price p ≤ K) →
      (∀ test : Star r, test.normalizedPrice τ price ≤ 0) →
      ∃ p, price p ≤ 0 ∧ (price p < -e →
        ∀ test : Star r, p ∈ test.support → test.normalizedPrice τ price < 0))
    (u : Label Index r alphabet → ℝ) (hu : ∀ i, u i ≤ K)
    (tests : ∀ star, ∑ i, testWeight code τ (current,index,star) i * u i ≤ 0) :
    ∃ i ∈ Set.range (code.label current index), u i ≤ 0 ∧ (u i < -e →
      ∀ star, 0 < testWeight code τ (current,index,star) i →
        ∑ j, testWeight code τ (current,index,star) j * u j < 0) := by
  obtain ⟨p, hp, hstrict⟩ := select (u ∘ code.label current index) (fun p => hu _) (fun star => by
    simpa only [weighted_price] using tests star)
  refine ⟨code.label current index p, ⟨p,rfl⟩, hp, ?_⟩
  intro hlo star hweight
  obtain ⟨q, hq, he⟩ := (positive_weight hτ code (current,index,star) _).mp hweight
  have heq := (labelEmbedding code current index).injective he
  subst q
  simpa only [weighted_price] using hstrict hlo star hq

omit [Fintype Index] in
/-- Transfer the foreign-state conclusion to the physical weighted rows. -/
theorem foreign_positive_label (code : SiteCode Site r alphabet) {τ : ℝ} (hτ : 0 < τ)
    {current : Site} {own : Index} {state : Label Index r alphabet → ℝ}
    (foreign : ∀ s ≠ current, ∀ other : Index, ∀ star : Star r,
      MeetsBundle code s current other own star →
        ∃ p ∈ star.support, 1 ≤ state (code.label s other p))
    (test : Test Site Index r) (ht : test.1 ≠ current)
    (meets : ∃ i ∈ Set.range (code.label current own), 0 < testWeight code τ test i) :
    ∃ j, 0 < testWeight code τ test j ∧ state j ≠ 0 := by
  obtain ⟨i, ⟨q, rfl⟩, htest⟩ := meets
  obtain ⟨p, hp, he⟩ := (positive_weight hτ code test _).mp htest
  obtain ⟨w, hw, hstate⟩ := foreign test.1 ht test.2.1 test.2.2 ⟨p,hp,q,he⟩
  exact ⟨code.label test.1 test.2.1 w, (positive_weight hτ code test _).mpr ⟨w,hw,rfl⟩, by linarith⟩

/-- The numerical states and normalized stars directly instantiate the
local PriceScheme. The time shifts and ε bounds are the separate physical
choices of §4.1. -/
def priceScheme {C D K S B : Type}
    (code : SiteCode Site r alphabet) (current : Site) (τ upper : ℝ)
    (hτ : 0 < τ) (upperNonneg : 0 ≤ upper)
    (data : ModuleData (Label Index r alphabet) C D K (Test Site Index r) S B)
    (states : Set (Label Index r alphabet → ℝ))
    (shift : Site → ℝ) (remainder : ℝ)
    (testForm : data.testWeight = testWeight code τ)
    (shiftForm : ∀ t, data.testShift t = shift t.1)
    (childShift : data.childShift = shift current + remainder)
    (smallRemainder : 0 ≤ remainder ∧ remainder ≤ data.δ / 8)
    (siteBound : shift current + data.δ < data.K₀)
    (upperBound : ∀ s, data.K₀ - shift s - data.δ ≤ upper)
    (testScale : ∀ (t : Test Site Index r) i, 0 < testWeight code τ t i →
      -(1/2 : ℝ) / data.ε - shift t.1 - data.δ ≤ -upper / testWeight code τ t i)
    (choose : ∀ price : Position r → ℝ, (∀ p, price p ≤ upper) →
      (∀ test : Star r, test.normalizedPrice τ price ≤ 0) →
      ∃ p, price p ≤ 0 ∧ (price p < -(data.δ / 2) →
        ∀ test : Star r, p ∈ test.support → test.normalizedPrice τ price < 0))
    (bundleAt : ∀ state ∈ states, ∃ own : Index,
      (∀ p, state (code.label current own p) = 0) ∧
      ∀ s ≠ current, ∀ other : Index, ∀ star : Star r,
        MeetsBundle code s current other own star →
          ∃ p ∈ star.support, 1 ≤ state (code.label s other p)) :
    ModuleData.PriceScheme data states Site (Site × Index) := by
  refine {
    current := current
    testSite := Prod.fst
    testBundle := fun t => (t.1, t.2.1)
    bundleSite := Prod.fst
    labels := fun b => Set.range (code.label b.1 b.2)
    siteShift := shift current
    remainder := remainder
    upper := upper
    nonnegative := by rw [testForm]; exact weight_nonnegative hτ code
    weightSum := by rw [testForm]; exact weight_sum_one hτ code
    testSupported := ?_
    ownDisjoint := ?_
    shiftEq := childShift
    smallRemainder := smallRemainder
    siteBound := siteBound
    currentTestShift := fun t ht => (shiftForm t).trans (congrArg shift ht)
    nonnegativeUpper := upperNonneg
    upperBound := fun t => by rw [shiftForm]; exact upperBound t.1
    currentUpper := upperBound current
    testScale := by simpa only [testForm, shiftForm] using testScale
    stateBundle := ?_
    select := ?_ }
  · intro t i hp
    rw [testForm] at hp
    obtain ⟨p, _, he⟩ := (positive_weight hτ code t i).mp hp
    exact ⟨p, he⟩
  · rintro ⟨s,index⟩ ⟨t,other,star⟩ hs ht hd
    change s = current at hs
    change t = current at ht
    subst s
    subst t
    apply disjoint_bundles code current
    intro he
    change other = index at he
    subst other
    exact hd rfl
  · intro state hs
    obtain ⟨own, hz, hf⟩ := bundleAt state hs
    refine ⟨(current,own), rfl, ?_, ?_⟩
    · rintro _ ⟨p,rfl⟩
      exact hz p
    · rw [testForm]
      exact fun t ht hm => foreign_positive_label code hτ hf t ht hm
  · rintro ⟨s,index⟩ price hs hup htests
    change s = current at hs
    subst s
    simp only [testForm] at htests ⊢
    obtain ⟨i, hmem, hprice, hstrict⟩ := select_weighted_label code current hτ index choose
      price hup (fun star => htests (current,index,star) rfl rfl)
    refine ⟨i, hmem, hprice, fun low t hsite hbundle hweight => ?_⟩
    obtain ⟨t,rev,star⟩ := t
    change t = current at hsite
    subst t
    have h : rev = index := congrArg Prod.snd hbundle
    subst rev
    have hlo : price i < -(data.δ / 2) := by linarith
    exact hstrict hlo star hweight

/-- A common ε bound works for every strictly positive price weight in
the finite family. The weights have already been chosen at this step. -/
theorem choose_test_scale {Tests Labels : Type} [Finite Tests] [Finite Labels]
    (weight : Tests → Labels → ℝ) (shift : Tests → ℝ) (upper δ : ℝ) :
    ∃ eps₀ > 0, ∀ eps, 0 < eps → eps ≤ eps₀ → ∀ t i, 0 < weight t i →
      -(1/2 : ℝ) / eps - shift t - δ ≤ -upper / weight t i := by
  classical
  have he : ∀ᶠ bound : ℝ in Filter.atTop, ∀ t i, 0 < weight t i →
      2 * (upper / weight t i - shift t - δ) ≤ bound := by
    apply Filter.eventually_all.mpr
    intro t
    apply Filter.eventually_all.mpr
    intro i
    exact (Filter.eventually_ge_atTop (2 * (upper / weight t i - shift t - δ))).mono fun _ h _ => h
  obtain ⟨bound,hbound⟩ := Filter.eventually_atTop.mp he
  let B := max bound 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨1 / B, one_div_pos.mpr hB, fun eps hep hepBound t i hw => ?_⟩
  have h := hbound B (le_max_left _ _) t i hw
  have hInv : B ≤ 1 / eps := (le_div_iff₀ hep).mpr (by
    have he := (le_div_iff₀ hB).mp hepBound
    simpa only [mul_comm] using he)
  have hh : -(1/2 : ℝ) / eps = -(1 / eps) / 2 := by ring
  have hneg : -upper / weight t i = -(upper / weight t i) := neg_div _ _
  rw [hh, hneg]
  linarith

end HirschJournal.Scheduler.Numerics
