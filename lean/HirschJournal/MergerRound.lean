import HirschJournal.HeavySelection
import HirschJournal.JointCoverage
import HirschJournal.FixedSiteLaw

/-!
# Appendix A.2–A.4. One merger round

The old and thinned experiments supply the two cut families. The
estimates on their weights determine the structural rule before either
the rank draws or the shared direction and terminal bits are read.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} [Fintype V] {slots : ℕ} {G : Board V slots} {area : Set ℕ}
  {live : V → Prop} {State : G.Pin → Type} [∀ i, Fintype (State i)] (law : Pins G.Pin State)

/-- At the initial cutoff a key needs both its rank pin and permission. -/
def initialOpen (G : Board V slots) {State : G.Pin → Type} [∀ i, Fintype (State i)]
    (law : Pins G.Pin State) (x : Pins.Draw State) : Finset V :=
  Finset.univ.filter fun g => law.succeeds (.inl g) (x (.inl g)) ∧
    law.succeeds (.inr (G.siteName g)) (x (.inr (G.siteName g)))

/-- Appendix A.1, round zero. A straight west path gives the one-site
coverage bound, also with an arbitrarily fixed and ignored site. -/
theorem one_site_base {u : V} (live : V → Prop) (coords : Finset G.Pin) (fixed : Pins.Draw State)
    (keep : V → Prop) (outside : ∀ g, keep g → Sum.inr (G.siteName g) ∉ coords) :
    (law.fixedLaw coords fixed).prob (fun x =>
      G.directionCover {G.site u} live false 4 u ((initialOpen G law x).filter keep)) ≤
      law.odds (.inr (G.siteName u)) := by
  obtain ⟨path,last,spine,ends⟩ := spine_to_end (G:=G) (area:={G.site u}) u (Set.mem_singleton _) false
  have test := DirectionalTest.of_walk spine.walk ends (e:=4) (fun s => (spine.west_cost s).trans (Nat.le_succ 3))
  have sources : ∀ m ∈ path, G.site m.source = G.site u := by
    intro m hm
    have inside : ∀ {x y : V} {p : List (Step V)}, G.Spine {G.site u} false x p y → m ∈ p → G.site m.source = G.site u := by
      intro x y p h
      induction h with
      | stop => simp
      | next hs _ _ _ ih =>
        intro hm
        rcases List.mem_cons.mp hm with rfl | hmore
        · exact hs
        · exact ih hmore
    exact inside spine hm
  let q := law.fixedLaw coords fixed
  let permission : G.Pin := .inr (G.siteName u)
  have charge_permission (x : Pins.Draw State) (covers : G.directionCover {G.site u} live false 4 u ((initialOpen G law x).filter keep)) :
      law.succeeds permission (x permission) ∧ permission ∉ coords := by
    obtain ⟨k,hk,opened⟩ := covers path test
    obtain ⟨move,hm,hcharge⟩ := List.mem_filterMap.mp hk
    have sameSite : G.siteName k = G.siteName u := Subtype.ext ((G.charge_site hcharge).trans (sources move hm))
    obtain ⟨openRaw,wanted⟩ := Finset.mem_filter.mp opened
    have success := (Finset.mem_filter.mp openRaw).2.2
    have samePin : (Sum.inr (G.siteName k) : G.Pin) = permission := congrArg Sum.inr sameSite
    exact samePin ▸ And.intro success (outside k wanted)
  by_cases ignored : permission ∈ coords
  · apply (q.prob_mono (G:=fun _ => False) (fun x hx => (charge_permission x hx).2 ignored)).trans
    have zero : Pins.ind (fun _ : Pins.Draw State => False) = fun _ => 0 := by
      funext x
      unfold Pins.ind
      exact ite_eq_right id
    change q.mean (Pins.ind (fun _ => False)) ≤ _
    rw [zero,q.mean_const]
    exact (law.positive permission).le
  · calc
      _ ≤ q.prob (q.present {permission}) := by
        apply q.prob_mono
        intro x covers
        have success := (charge_permission x covers).1
        intro i hi
        rcases Finset.mem_singleton.mp hi with rfl
        exact Or.inr success
      _ = _ := by
        rw [q.prob_present,Pins.weight,Finset.prod_singleton]
        exact law.fixedLaw_odds_outside fixed ignored

 /-- An admissible heavy cut can be selected in any way that supplies a
member of the actual remaining family. The slot-based selector used for
names is one such choice. -/
abbrev CutSelector (V : Type) [Fintype V] (slots : ℕ) :=
  ∀ (board : Board V slots) (area : Set ℕ) (live : V → Prop) (base longer K : ℕ) (v : V)
    (family : Finset (Finset V)),
    (∃ D : board.Chosen area live base longer K v, D.keys ∈ family) →
      {D : board.Chosen area live base longer K v // D.keys ∈ family}

def arbitraryCutSelector : CutSelector V slots :=
  fun _ _ _ _ _ _ _ _ available => ⟨available.choose,available.choose_spec⟩

/-- The rank-independent plan computed from the fixed cut weights. The
empty default is used if the local data admit no admissible heavy cut. -/
def choosePlan {base longer K : ℕ} (F : V → Finset (Finset V)) (threshold : ℝ)
    (select : CutSelector V slots := arbitraryCutSelector) :
    G.Plan area live base longer K := fun v =>
  if G.site v ∈ area ∧ G.shore true v ∧ threshold ≤ ∑ B ∈ F v, law.weight (cutPins G.siteName B) then
    if h : ∃ D : G.Chosen area live base longer K v, D.keys ∈ F v
      then some (select G area live base longer K v (F v) h).val else none
  else none

/-- The light-key bound follows from extraction and the mass of the fixed
family at the longer base budget. -/
private theorem cover_from_extraction {start : V} {wide : ℕ} (family : Finset (Finset V))
    (pass thin : Pins.Draw State → Finset V) (among : ∀ x, thin x ⊆ pass x)
    (raw : ∀ x g, g ∈ pass x → law.succeeds (.inl g) (x (.inl g)) ∧
      law.succeeds (.inr (G.siteName g)) (x (.inr (G.siteName g))))
    {E : ℝ} (h : law.prob (fun x => G.covers area live wide start (thin x) ∧
        ¬ ∃ B ∈ family, B ⊆ thin x) ≤ E) :
    law.prob (fun x => G.covers area live wide start (thin x)) ≤
      E + ∑ B ∈ family, law.weight (cutPins G.siteName B) := by
  let exception := fun x => G.covers area live wide start (thin x) ∧ ¬∃ B ∈ family, B ⊆ thin x
  let found := fun x => ∃ B ∈ family, law.present (cutPins G.siteName B) x
  have cost : law.prob found ≤ ∑ B ∈ family, law.weight (cutPins G.siteName B) := by
    simpa only [law.prob_present] using (law.prob_union family (fun B => law.present (cutPins G.siteName B)))
  apply le_trans _ ((law.prob_or exception found).trans (add_le_add h cost))
  apply law.prob_mono
  intro x hc
  by_cases has : ∃ B ∈ family, B ⊆ thin x
  · obtain ⟨B,hB,sub⟩ := has
    exact Or.inr ⟨B,hB,passing_pins raw (sub.trans (among x))⟩
  · exact Or.inl ⟨hc,has⟩

/-- The conditional statement needed at a single merger. `E₀,E₁` are the
bounded-search errors, `R₀,R₁` bound cuts from the two bases hit by both
spines, and `ε` is the strict-extension bound at the larger base. -/
theorem merger_round {base longer wide K R : ℕ} (budget : base ≤ longer)
    (westBudget : 5 + (wide + 3) ≤ R) (eastBudget : 5 + (longer + 6) ≤ R)
    (F₀ F₁ : V → Finset (Finset V)) (old pass thin : Pins.Draw State → Finset V)
    (opened : ∀ x, pass x ⊆ old x) (among : ∀ x, thin x ⊆ pass x)
    (raw : ∀ x g, g ∈ pass x → law.succeeds (.inl g) (x (.inl g)) ∧
      law.succeeds (.inr (G.siteName g)) (x (.inr (G.siteName g))))
    (escape : ∀ x g, g ∈ pass x → ∃ path, G.WestTest area base g path ∧
      ∀ k ∈ G.charges live path, k ∈ pass x → G.site k = G.site g)
    (joint : ∀ B, B.card ≤ K → (∃ x, passes pass B x) → law.weight (cutPins G.siteName B) / 2 ≤ law.prob (passes pass B))
    {p threshold ε U E₀ E₁ R₀ R₁ M t : ℝ} (pnon : 0 ≤ p) (εnon : 0 ≤ ε)
    (positive : 0 ≤ threshold + E₁) (small : U ≤ 1/4)
    (rankRate : ∀ x g, g ∈ thin x → law.odds (.inl g) ≤ p)
    (merged : ∀ g, G.site g ∈ area → law.prob (fun x => G.covers area live base g (old x)) ≤ U)
    (cover₀ : ∀ v, G.site v ∈ area → G.shore true v → ∀ B ∈ F₀ v,
      B.card ≤ K ∧ G.covers area live base v B)
    (cover₁ : ∀ v, G.site v ∈ area → G.shore true v → ∀ B ∈ F₁ v,
      B.card ≤ K ∧ G.covers area live longer v B ∧ ∃ x, passes pass B x)
    (ext₁ : ∀ v, G.site v ∈ area → G.shore true v → ∀ T : Finset G.Pin, T.Nonempty →
      (∑ B ∈ (F₁ v).filter (fun B => T ⊂ cutPins G.siteName B), law.weight (cutPins G.siteName B)) ≤ ε * law.weight T)
    (mass₀ : ∀ v, G.site v ∈ area → G.shore true v → ∑ B ∈ F₀ v, law.weight (cutPins G.siteName B) ≤ M)
    (rare₀ : ∀ v, G.site v ∈ area → G.shore true v →
      ∑ B ∈ (F₀ v).filter (G.eastHit area live v), law.weight (cutPins G.siteName B) ≤ R₀)
    (rare₁ : ∀ v, G.site v ∈ area → G.shore true v →
      ∑ B ∈ (F₁ v).filter (G.eastHit area live v), law.weight (cutPins G.siteName B) ≤ R₁)
    (extract₀ : ∀ v, G.site v ∈ area → G.shore true v → law.prob (fun x =>
      G.covers area live longer v (thin x) ∧ ¬∃ B ∈ F₀ v, B ⊆ thin x) ≤ E₀)
    (extract₁ : ∀ v, G.site v ∈ area → G.shore true v → law.prob (fun x =>
      G.covers area live wide v (thin x) ∧ ¬∃ B ∈ F₁ v, B ⊆ thin x) ≤ E₁)
    (discard : R₁ + 16*((2:ℝ)^(2*K)-1)*ε*U < threshold)
    (target : 2*p + max (threshold+E₁) (E₀+R₀+K*p*M) ≤ t)
    (select : CutSelector V slots := arbitraryCutSelector) :
    let plan : G.Plan area live base longer K := choosePlan law F₁ threshold select
    (∀ u v, live u → G.basic u true = some v →
        (1 / 2 : ℝ) ^ (K+2) ≤ (fairTable (fun _ : Option V => true)).prob (fun bits => after plan bits u)) ∧
      (∀ v, G.site v ∈ area → G.shore true v → (plan v = none ↔
        ∑ B ∈ F₁ v, law.weight (cutPins G.siteName B) < threshold)) ∧
      ∀ bits u, G.site u ∈ area →
        law.prob (fun x => G.directionCover area (after plan bits) (bits none) R u (thin x)) ≤ t := by
  let large := fun v => G.site v ∈ area ∧ G.shore true v ∧ threshold ≤ ∑ B ∈ F₁ v, law.weight (cutPins G.siteName B)
  have valid (v : V) (h : large v) : ∃ D : G.Chosen area live base longer K v, D.keys ∈ F₁ v := by
    have ⟨hi,hs,hw⟩ := h
    exact heavy_cut_from_weights law hi hs budget (F₁ v) pass old (fun B hb => (cover₁ v hi hs B hb).1)
      (fun B hb => (cover₁ v hi hs B hb).2.1) (fun B hb => (cover₁ v hi hs B hb).2.2) opened raw joint threshold hw
      εnon small (ext₁ v hi hs) merged (rare₁ v hi hs) discard
  let plan : G.Plan area live base longer K := choosePlan law F₁ threshold select
  refine ⟨fun _ _ hu he => after_prob plan hu he, ?_, ?_⟩
  · intro v inside shore
    have no (m : ¬ large v) : plan v = none := by
      unfold plan choosePlan
      rw [ite_eq_right m]
    have some (m : large v) : (plan v).isSome := by
      unfold plan choosePlan
      rw [ite_eq_left m,dite_eq_left (valid v m)]
      rfl
    constructor
    · intro h
      by_contra! ge
      change plan v = none at h
      have hs := some ⟨inside,shore,ge⟩
      rw [h] at hs
      cases hs
    · exact fun less => no (fun h => (not_le_of_gt less) h.2.2)
  intro bits u inside
  have light (v : V) (hi : G.site v ∈ area) (hs : G.shore true v) (hp : plan v = none) :
      law.prob (fun x => G.covers area live wide v (thin x)) ≤ max (threshold+E₁) (E₀+R₀+K*p*M) := by
    have mass : ∑ B ∈ F₁ v, law.weight (cutPins G.siteName B) ≤ threshold := by
      by_contra! h
      have yes : large v := ⟨hi,hs,h.le⟩
      unfold plan choosePlan at hp
      rw [ite_eq_left yes,dite_eq_left (valid v yes)] at hp
      cases hp
    have hh := cover_from_extraction law (F₁ v) pass thin among raw (extract₁ v hi hs)
    exact hh.trans (by linarith only [mass, le_max_left (threshold+E₁) (E₀+R₀+K*p*M)])
  have heavy (v : V) (hi : G.site v ∈ area) (hs : G.shore true v) (_ : (plan v).isSome) :
      law.prob (fun x => G.covers area live longer v (thin x) ∧ G.eastHit area live v (thin x)) ≤
        max (threshold+E₁) (E₀+R₀+K*p*M) := by
    exact (joint_coverage_bound law (F₀ v) pass thin among raw (cover₀ v hi hs) escape pnon rankRate
      (mass₀ v hi hs) (rare₀ v hi hs) (extract₀ v hi hs)).trans (le_max_right ..)
  have h := round_coverage plan bits law thin pnon (positive.trans (le_max_left ..))
    (fun x g hg => ⟨(raw x g (among x hg)).1,rankRate x g hg⟩) light heavy westBudget eastBudget inside
  exact h.trans target

/-- Appendix A.4. At a fixed and ignored site, use the same plan chosen
from the original cut weights. Only extracted cuts avoiding the fixed
coordinates contribute, and their pin weights retain their original values. -/
theorem merger_coverage_ignored {base longer wide K R : ℕ} (plan : G.Plan area live base longer K)
    (westBudget : 5 + (wide + 3) ≤ R) (eastBudget : 5 + (longer + 6) ≤ R)
    (F₀ F₁ : V → Finset (Finset V)) (coords : Finset G.Pin) (fixed : Pins.Draw State)
    (pass thin : Pins.Draw State → Finset V) (among : ∀ x, thin x ⊆ pass x)
    (raw : ∀ x g, g ∈ pass x → law.succeeds (.inl g) (x (.inl g)) ∧
      law.succeeds (.inr (G.siteName g)) (x (.inr (G.siteName g))))
    (outside : ∀ x g, g ∈ pass x → Sum.inl g ∉ coords)
    (escape : ∀ x g, g ∈ pass x → ∃ path, G.WestTest area base g path ∧
      ∀ k ∈ G.charges live path, k ∈ pass x → G.site k = G.site g)
    {p threshold E₀ E₁ R₀ M t : ℝ} (pnon : 0 ≤ p) (positive : 0 ≤ threshold + E₁)
    (rankRate : ∀ x g, g ∈ thin x → law.odds (.inl g) ≤ p)
    (lightMass : ∀ v, G.site v ∈ area → G.shore true v → plan v = none →
      ∑ B ∈ F₁ v, law.weight (cutPins G.siteName B) ≤ threshold)
    (cover₀ : ∀ v, G.site v ∈ area → G.shore true v → ∀ B ∈ F₀ v,
      B.card ≤ K ∧ G.covers area live base v B)
    (mass₀ : ∀ v, G.site v ∈ area → G.shore true v → ∑ B ∈ F₀ v, law.weight (cutPins G.siteName B) ≤ M)
    (rare₀ : ∀ v, G.site v ∈ area → G.shore true v →
      ∑ B ∈ (F₀ v).filter (G.eastHit area live v), law.weight (cutPins G.siteName B) ≤ R₀)
    (extract₀ : ∀ v, G.site v ∈ area → G.shore true v → (law.fixedLaw coords fixed).prob (fun x =>
      G.covers area live longer v (thin x) ∧
        ¬∃ B ∈ (F₀ v).filter (fun B => Disjoint (cutPins G.siteName B) coords), B ⊆ thin x) ≤ E₀)
    (extract₁ : ∀ v, G.site v ∈ area → G.shore true v → (law.fixedLaw coords fixed).prob (fun x =>
      G.covers area live wide v (thin x) ∧
        ¬∃ B ∈ (F₁ v).filter (fun B => Disjoint (cutPins G.siteName B) coords), B ⊆ thin x) ≤ E₁)
    (target : 2*p + max (threshold+E₁) (E₀+R₀+K*p*M) ≤ t) :
    ∀ bits u, G.site u ∈ area → (law.fixedLaw coords fixed).prob (fun x =>
      G.directionCover area (after plan bits) (bits none) R u (thin x)) ≤ t := by
  let q := law.fixedLaw coords fixed
  let cut := fun B : Finset V => Disjoint (cutPins G.siteName B) coords
  let w := fun B : Finset V => law.weight (cutPins G.siteName B)
  let wFixed := fun B : Finset V => q.weight (cutPins G.siteName B)
  have rawFixed x g (hg : g ∈ pass x) : q.succeeds (.inl g) (x (.inl g)) ∧
      q.succeeds (.inr (G.siteName g)) (x (.inr (G.siteName g))) :=
    ⟨Or.inr (raw x g hg).1,Or.inr (raw x g hg).2⟩
  have fixedRate x g (hg : g ∈ thin x) : q.odds (.inl g) ≤ p := by
    change (law.fixedLaw coords fixed).odds (.inl g) ≤ p
    rw [law.fixedLaw_odds_outside fixed (outside x g (among x hg))]
    exact rankRate x g hg
  have mass (S T : Finset (Finset V)) (sub : S ⊆ T) (only : ∀ B ∈ S, cut B) :
      ∑ B ∈ S, wFixed B ≤ ∑ B ∈ T, w B := by
    have eq : ∑ B ∈ S, wFixed B = ∑ B ∈ S, w B :=
      Finset.sum_congr rfl (fun B hB => law.fixedLaw_weight_outside fixed (only B hB))
    rw [eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun B _ _ => (law.weight_positive _).le)
  have filtered (F : Finset (Finset V)) : ∑ B ∈ F.filter cut, wFixed B ≤ ∑ B ∈ F, w B :=
    mass _ _ (Finset.filter_subset ..) (fun _ h => (Finset.mem_filter.mp h).2)
  have light (v : V) (inArea : G.site v ∈ area) (shore : G.shore true v) (planNone : plan v = none) :
      q.prob (fun x => G.covers area live wide v (thin x)) ≤ max (threshold+E₁) (E₀+R₀+K*p*M) := by
    have out := cover_from_extraction q ((F₁ v).filter cut) pass thin among rawFixed (extract₁ v inArea shore)
    exact out.trans (by
      have b := (filtered (F₁ v)).trans (lightMass v inArea shore planNone)
      linarith only [b,le_max_left (threshold+E₁) (E₀+R₀+K*p*M)])
  have heavy (v : V) (inArea : G.site v ∈ area) (shore : G.shore true v) (_ : (plan v).isSome) :
      q.prob (fun x => G.covers area live longer v (thin x) ∧ G.eastHit area live v (thin x)) ≤
        max (threshold+E₁) (E₀+R₀+K*p*M) := by
    let S := (F₀ v).filter cut
    let hit := G.eastHit area live v
    have sub : S.filter hit ⊆ (F₀ v).filter hit := Finset.filter_subset_filter _ (Finset.filter_subset ..)
    have rare := (mass (S.filter hit) ((F₀ v).filter hit) sub (fun _ h =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2)).trans (rare₀ v inArea shore)
    have wide := (filtered (F₀ v)).trans (mass₀ v inArea shore)
    exact (joint_coverage_bound q S pass thin among rawFixed
      (fun B hB => cover₀ v inArea shore B (Finset.mem_filter.mp hB).1) escape pnon fixedRate
      wide rare (extract₀ v inArea shore)).trans (le_max_right ..)
  intro bits u inside
  have h := round_coverage plan bits q thin pnon (positive.trans (le_max_left ..))
    (fun x g hg => ⟨(rawFixed x g (among x hg)).1,fixedRate x g hg⟩) light heavy westBudget eastBudget inside
  exact h.trans target

end HirschJournal.Marking.Board
