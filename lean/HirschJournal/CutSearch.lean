import HirschJournal.MarkingPaths
import HirschJournal.Pins

/-!
# Appendix A.2. The size-budgeted cut family

This file connects the bounded search and the finite pin distribution.
It keeps the preceding round's opening rule explicit so that its
induction hypothesis can later supply the old coverage estimate.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace HirschJournal.Marking
namespace Board

open HirschJournal.AppendixA2

variable {V : Type} [Fintype V] {slots : ℕ} (G : Board V slots)

/-- Use exactly the sites present on this finite board as permission indices. -/
abbrev Site := ↥((Finset.univ : Finset V).image G.site)

def siteName (g : V) : G.Site := ⟨G.site g, Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩⟩

abbrev Pin := V ⊕ G.Site

variable {G} {State : G.Pin → Type} [∀ i, Fintype (State i)] (law : Pins G.Pin State)
variable (area : Set ℕ) (live : V → Prop) (oldOpen : Pins.Draw State → Finset V)

/-- Old coverage from `g`, with all keys of `g`'s own site ignored. -/
def blocked (escape : ℕ) (g : V) (x : Pins.Draw State) : Prop :=
  G.covers area live escape g ((oldOpen x).filter fun k => G.site k ≠ G.site g)

/-- A key must have been open already and pass the current screen. -/
def screened (escape d : ℕ) (α : ℕ → ℝ) (x : Pins.Draw State) : Finset V :=
  (oldOpen x).filter fun g => law.screen (blocked area live oldOpen escape g) d α x

variable {law area live oldOpen} {escape d : ℕ} {α : ℕ → ℝ}

theorem screened_escape (x : Pins.Draw State) (g : V)
    (h : ¬ blocked area live oldOpen escape g x) :
    ∃ path, G.WestTest area escape g path ∧
      ∀ k ∈ G.charges live path, k ∈ screened law area live oldOpen escape d α x → G.site k = G.site g := by
  have miss : ∃ path, G.WestTest area escape g path ∧
      ∀ k ∈ G.charges live path, k ∉ (oldOpen x).filter (fun k => G.site k ≠ G.site g) := by
    by_contra! hall
    exact h (fun p hp => hall p hp)
  obtain ⟨path, hp, hm⟩ := miss
  refine ⟨path, hp, ?_⟩
  intro k hk hs
  by_contra hneq
  exact hm k hk (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, hneq⟩)

def passes (pass : Pins.Draw State → Finset V) (B : Finset V) (x : Pins.Draw State) : Prop := B ⊆ pass x

/-- The deterministic family of possible minimal cuts at a given start and
base budget. Any proper subset of a possible cut is possible. -/
def cutFamily (G : Board V slots) {State : G.Pin → Type} [∀ i, Fintype (State i)]
    (area : Set ℕ) (live : V → Prop) (pass : Pins.Draw State → Finset V)
    (base escape K : ℕ) (start : V) : Finset (Finset V) :=
  Finset.univ.filter fun B => B.card ≤ K ∧ G.minimalCut area live base escape start B ∧ ∃ x, passes pass B x

theorem passes_cut_count {escape d : ℕ} {α : ℕ → ℝ} (base K : ℕ) (start : V) (x : Pins.Draw State) :
    let pass := screened law area live oldOpen escape d α
    let branch := K * (Board.cutBudget base escape K + 3) + 1 + (escape + 3)
    ((G.cutFamily area live pass base escape K start).filter (fun B => passes pass B x)).card ≤
      ∑ n ∈ Finset.range (K + 1), branch ^ n := by
  intro pass branch
  have available (g : V) (hg : g ∈ pass x) : ∃ a, G.WestTest area escape g a ∧
      ∀ k ∈ G.charges live a, k ∈ pass x → G.site k = G.site g :=
    screened_escape x g ((Finset.mem_filter.mp hg).2.1)
  obtain ⟨nodes, hcard, hcuts, _⟩ := G.bounded_search (area := area) (live := live) (u := start)
    (pass x) base escape K available
  refine le_trans (Finset.card_le_card (t := nodes) ?_) hcard
  intro B hB
  obtain ⟨hf, hp⟩ := Finset.mem_filter.mp hB
  obtain ⟨_, hb, hm, _⟩ := Finset.mem_filter.mp hf
  exact hcuts B hp hb hm

private def rankKeys (T : Finset G.Pin) : Finset V := Finset.univ.filter fun g => Sum.inl g ∈ T

private theorem rankKeys_subset {T : Finset G.Pin} {B : Finset V}
    (h : T ⊆ cutPins G.siteName B) : rankKeys T ⊆ B := by
  intro g hg
  exact rankPin_mem G.siteName B g |>.mp (h ((Finset.mem_filter.mp hg).2))

private def requestedSite : G.Pin → ℕ
  | .inl g => G.site g
  | .inr j => j.val

/-- A fully screened subset requires every rank and site pin in its cut. -/
theorem passing_pins {pass : Pins.Draw State → Finset V}
    (pins : ∀ x g, g ∈ pass x → law.succeeds (.inl g) (x (.inl g)) ∧
      law.succeeds (.inr (G.siteName g)) (x (.inr (G.siteName g))))
    {B : Finset V} {x : Pins.Draw State} (h : passes pass B x) : law.present (cutPins G.siteName B) x := by
  intro p hp
  cases p with
  | inl g => exact (pins x g (h ((rankPin_mem G.siteName B g).mp hp))).1
  | inr j =>
    have hsite : j ∈ B.image G.siteName := by simpa [cutPins, Finset.mem_image] using hp
    obtain ⟨g, hg, eq⟩ := Finset.mem_image.mp hsite
    exact eq ▸ (pins x g (h hg)).2


/-- Appendix A.2. Count the passing cuts only on outcomes of old coverage.
Each jointly screenable cut contributes at least half of its pin weight. -/
theorem cutFamily_mass (base K : ℕ) (start : V) (e_le : escape ≤ base) (U : ℝ)
    (oldCoverage : law.prob (fun x => G.covers area live escape start (oldOpen x)) ≤ U)
    (joint : ∀ B ∈ G.cutFamily area live (screened law area live oldOpen escape d α) base escape K start,
      law.weight (cutPins G.siteName B) / 2 ≤ law.prob (passes (screened law area live oldOpen escape d α) B)) :
    let pass := screened law area live oldOpen escape d α
    let F := G.cutFamily area live pass base escape K start
    let N := ∑ n ∈ Finset.range (K + 1), (K * (cutBudget base escape K + 3) + 1 + (escape + 3)) ^ n
    (∑ B ∈ F, law.weight (cutPins G.siteName B)) ≤ 2 * N * U := by
  intro pass F N
  let E := fun x => G.covers area live escape start (oldOpen x)
  have necessary : ∀ B ∈ F, ∀ x, passes pass B x → E x ∧ law.present ∅ x := by
    intro B hB x hx
    refine ⟨?_, by simp [Pins.present]⟩
    intro path hpath
    have hmin := (Finset.mem_filter.mp hB).2.2.1
    have hbudget : escape ≤ cutBudget base escape B.card := e_le.trans (Nat.le_add_right _ _)
    obtain ⟨g,hg,hgB⟩ := hmin.1 path (hpath.more hbudget)
    exact ⟨g,hg,(Finset.mem_filter.mp (hx hgB)).1⟩
  have h := law.extension_from_count F (cutPins G.siteName) (passes pass) ∅ N E joint
    (passes_cut_count base K start) necessary
  have hgiven : law.given E ∅ = law.prob E := by
    apply law.given_away ∅
    intro x y h
    rw [show x = y from funext fun i => h i (Finset.notMem_empty i)]
  rw [hgiven, Pins.weight, Finset.prod_empty, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left oldCoverage (by positivity))

/-- Appendix A.2, the strict extensions of prescribed pins. The geometric
first-charge trigger is used on the union of all possible extensions,
formed before the draws. -/
theorem strict_extensions (base K : ℕ) (start : V) (p t : ℝ) (rPos : 0 ≤ p) (sPos : 0 ≤ t)
    (mono : Monotone α) (nonnegative : 0 ≤ α (2 * K))
    (rankRate : ∀ g : V, law.odds (.inl g) ≤ p)
    (siteRate : ∀ j : G.Site, law.odds (.inr j) ≤ t)
    (raw : ∀ x g, g ∈ screened law area live oldOpen escape (2 * K) α x →
      law.succeeds (.inl g) (x (.inl g)) ∧
      law.succeeds (.inr (G.siteName g)) (x (.inr (G.siteName g))))
    (joint : ∀ B ∈ G.cutFamily area live (screened law area live oldOpen escape (2 * K) α) base escape K start,
      law.weight (cutPins G.siteName B) / 2 ≤ law.prob (passes (screened law area live oldOpen escape (2 * K) α) B))
    (T : Finset G.Pin) :
    let pass := screened law area live oldOpen escape (2 * K) α
    let F := G.cutFamily area live pass base escape K start
    let N := ∑ n ∈ Finset.range (K + 1), (K * (cutBudget base escape K + 3) + 1 + (escape + 3)) ^ n
    (∑ B ∈ F.filter (fun B => T ⊂ cutPins G.siteName B), law.weight (cutPins G.siteName B)) ≤
      max t (2 * N * (((2 * K * (cutBudget base escape K + 3) : ℕ) : ℝ) * p + t + α (2 * K))) * law.weight T := by
  intro pass F N
  let Ext := F.filter (fun B => T ⊂ cutPins G.siteName B)
  let S := rankKeys T
  let Z := T.image (requestedSite (G := G))
  have hcard (B : Finset V) (hB : B ∈ Ext) : B.card ≤ K :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.1
  have hmin (B : Finset V) (hB : B ∈ Ext) : G.minimalCut area live base escape start B :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.2.1
  have strict (B : Finset V) (hB : B ∈ Ext) : T ⊂ cutPins G.siteName B := (Finset.mem_filter.mp hB).2
  have inside (B : Finset V) (hB : B ∈ Ext) : S ⊆ B := rankKeys_subset (strict B hB).subset
  change (∑ B ∈ Ext, law.weight (cutPins G.siteName B)) ≤ _
  by_cases hExt : Ext.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hExt, Finset.sum_empty]
    exact mul_nonneg (sPos.trans (le_max_left ..)) (law.weight_positive T).le
  obtain ⟨w, hw⟩ := hExt
  have cardT : T.card ≤ 2 * K := (Finset.card_le_card (strict w hw).subset).trans
    ((cutPins_card G.siteName w).trans (Nat.mul_le_mul_left _ (hcard w hw)))
  have cardZ : Z.card ≤ 2 * K := Finset.card_image_le.trans cardT
  have cardS : S.card ≤ K := (Finset.card_le_card (inside w hw)).trans (hcard w hw)
  by_cases hS : G.covers area live (cutBudget base escape S.card) start S
  · have collapse (B : Finset V) (hB : B ∈ Ext) : B = S := by
      by_contra hneq
      exact (hmin B hB).2 S (Finset.ssubset_iff_subset_ne.mpr ⟨inside B hB, Ne.symm hneq⟩) hS
    have hE : Ext = {S} := by
      ext B
      simp only [Finset.mem_singleton]
      refine ⟨collapse B, ?_⟩
      rintro rfl
      exact collapse w hw ▸ hw
    have ht : T ⊂ cutPins G.siteName S := strict S (collapse w hw ▸ hw)
    obtain ⟨i, hi, ifresh⟩ := Finset.exists_of_ssubset ht
    have ha : law.odds i ≤ t := by
      cases i with
      | inl g => exact (ifresh ((Finset.mem_filter.mp ((rankPin_mem G.siteName S g).mp hi)).2)).elim
      | inr j => exact siteRate j
    rw [hE, Finset.sum_singleton]
    apply (law.weight_le_missing_pin ht.subset hi ifresh).trans
    rw [mul_comm (law.weight T)]
    exact mul_le_mul_of_nonneg_right (ha.trans (le_max_left ..)) (law.weight_positive T).le
  · have hm : ∃ path, G.WestTest area (cutBudget base escape S.card) start path ∧
        ∀ g ∈ G.charges live path, g ∉ S := by
      by_contra! hh
      exact hS (fun path hp => hh path hp)
    obtain ⟨path, hp, hmiss⟩ := hm
    let eligible := Ext.biUnion id
    have eachEligible (B : Finset V) (hB : B ∈ Ext) : B ⊆ eligible :=
      fun g hg => Finset.mem_biUnion.mpr ⟨B, hB, hg⟩
    have deeper (B : Finset V) (hB : B ∈ Ext) : S.card + 1 ≤ B.card := by
      have proper : S ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨inside B hB, fun eq => hS (by simpa [eq] using (hmin B hB).1)⟩
      exact Nat.succ_le_of_lt (Finset.card_lt_card proper)
    obtain ⟨prefixKeys, prefixDis, prefixCount, first, firstData, forces⟩ :=
      G.extension_triggers (eligible := eligible) (Z := Z) (b₀ := escape) hp hmiss
    let rankPins := prefixKeys.image (Sum.inl : V → G.Pin)
    let sitePins := first.toList.toFinset.image (fun g => (Sum.inr (G.siteName g) : G.Pin))
    let fresh := rankPins ∪ sitePins
    have separate : Disjoint rankPins sitePins := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨y, _, he⟩ := Finset.mem_image.mp hj
      cases he
    have freshDisjoint : Disjoint T fresh := by
      apply Finset.disjoint_left.mpr
      intro i ht hf
      rcases Finset.mem_union.mp hf with hr | hs
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.disjoint_left.mp prefixDis hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
        apply (firstData g (List.mem_toFinset.mp hg)).2
        exact Finset.mem_image.mpr ⟨Sum.inr (G.siteName g), ht, rfl⟩
    let bad := fun x : Pins.Draw State => ∃ g ∈ first.toList, blocked area live oldOpen escape g x
    have badLimit : law.given bad T ≤ α (2 * K) := by
      cases hfirst : first with
      | none =>
        have zero : law.given bad T = 0 := by simp [bad, hfirst, Pins.given, Pins.prob, Pins.mean, Pins.ind]
        rw [zero]
        exact nonnegative
      | some g =>
        obtain ⟨hg, _⟩ := firstData g (by simp [hfirst])
        obtain ⟨B, hB, hgB⟩ := Finset.mem_biUnion.mp hg
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.2.2
        have checked := (Finset.mem_filter.mp (hx hgB)).2.2 T cardT
          (fun i hi => passing_pins raw hx _ ((strict B hB).subset hi))
        change law.given (blocked area live oldOpen escape g) T ≤ α T.card at checked
        exact (by simpa [bad, hfirst] using checked.trans (mono cardT))
    have hpass (B : Finset V) (hB : B ∈ Ext) : law.weight (cutPins G.siteName B) / 2 ≤ law.prob (passes pass B) :=
      joint B (Finset.mem_filter.mp hB).1
    have hcount (x : Pins.Draw State) : (Ext.filter (fun B => passes pass B x)).card ≤ N := by
      refine le_trans (Finset.card_le_card (t := F.filter (fun B => passes pass B x)) ?_)
        (passes_cut_count base K start x)
      intro B hB
      obtain ⟨he, hp⟩ := Finset.mem_filter.mp hB
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,hp⟩
    have necessary (B : Finset V) (hB : B ∈ Ext) (x : Pins.Draw State) (hpass : passes pass B x) :
        law.present T x ∧ (bad x ∨ ∃ i ∈ fresh, law.succeeds i (x i)) := by
      refine ⟨fun i hi => passing_pins raw hpass _ ((strict B hB).subset hi), ?_⟩
      have cover : G.covers area live (cutBudget base escape S.card + (escape + 3)) start B := by
        intro q hq
        apply (hmin B hB).1 q
        have le := cutBudget_mono (base := base) (escape := escape) (deeper B hB)
        exact hq.more (by simpa [cutBudget, Nat.succ_mul, Nat.add_assoc] using le)
      rcases forces B (pass x) (fun g => blocked area live oldOpen escape g x) (eachEligible B hB) hpass
        cover (fun g _ h => screened_escape x g h) with hhit | hhit
      · obtain ⟨g,hg,hgB⟩ := hhit
        exact Or.inr ⟨Sum.inl g, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨g,hg,rfl⟩), (raw x g (hpass hgB)).1⟩
      · obtain ⟨g,hg,h⟩ := hhit
        rcases h with hbad | hsite
        · exact Or.inl ⟨g,hg,hbad⟩
        · obtain ⟨k,hk,he⟩ := hsite
          have same : G.siteName k = G.siteName g := Subtype.ext he
          exact Or.inr ⟨Sum.inr (G.siteName g), Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨g,List.mem_toFinset.mpr hg,rfl⟩), same ▸ (raw x k (hpass hk)).2⟩
    have hbound := law.extension_from_triggers Ext (cutPins G.siteName) (passes pass) T fresh freshDisjoint N bad
      (α (2 * K)) hpass hcount necessary badLimit
    have rankCount : rankPins.card ≤ 2 * K * (cutBudget base escape K + 3) := Finset.card_image_le.trans
      (prefixCount.trans (Nat.mul_le_mul cardZ (Nat.add_le_add_right (cutBudget_mono cardS) _)))
    have rankOdds : ∑ i ∈ rankPins, law.odds i ≤ ((2 * K * (cutBudget base escape K + 3) : ℕ) : ℝ) * p := by
      calc
        _ ≤ ∑ _ ∈ rankPins, p := Finset.sum_le_sum fun i hi => by
          obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hi
          exact rankRate g
        _ ≤ _ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rankCount) rPos
    have siteOdds : ∑ i ∈ sitePins, law.odds i ≤ t := by
      cases hfirst : first with
      | none => simpa [sitePins, hfirst] using sPos
      | some g => simpa [sitePins, hfirst] using siteRate (G.siteName g)
    have hsum : (∑ i ∈ fresh, law.odds i) ≤ ((2 * K * (cutBudget base escape K + 3) : ℕ) : ℝ) * p + t := by
      dsimp only [fresh]
      rw [Finset.sum_union separate]
      exact add_le_add rankOdds siteOdds
    apply hbound.trans
    apply mul_le_mul_of_nonneg_right _ (law.weight_positive T).le
    apply le_trans _ (le_max_right ..)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hsum]

end Board
end HirschJournal.Marking
