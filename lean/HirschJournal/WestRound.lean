import HirschJournal.GatePassage
import HirschJournal.GateInduction
import HirschJournal.TwoSpineTotal

/-!
# Appendix A.2–A.4. Estimates on the actual cut families of one west merger

The cut count, weight of strict extensions, and both-spine weight are
derived for the deterministic families built by the same evaluator.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

/-- Maximum number of nodes in the bounded search. -/
def searchCount (base b K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (K+1), (K*(cutBudget base b K+3)+1+(b+3))^j

/-- The explicit constant for the three strict-extension triggers. -/
def extensionCap (base b K : ℕ) (p permission αmax : ℝ) : ℝ :=
  max permission (2*(searchCount base b K)*(((2*K*(cutBudget base b K+3) : ℕ) : ℝ)*p+permission+αmax))

/-- The explicit sum of the home-child and strictly western weights. -/
def rarityCap (a K : ℕ) (ε p t U : ℝ) : ℝ :=
  let constant := 16*((2:ℝ)^(2*K)-1)
  constant*(1+ε)*t + (a:ℝ)*K*(K*((1+ε)*p)+2*(constant*ε*t)+2*K*(constant*ε*U))

variable {V : Type} [Fintype V] {slots h : ℕ} {G : Board V slots} {area : Set ℕ} {live : V → Prop}
  (law : G.RankLaw (h:=h)) (old : G.RankDraw h → Finset V)

/-- Both base budgets use the same joint-passage estimate from the actual
screen history. This gives all cut weights required by the direction rule. -/
theorem west_cut_estimates {a β K f : ℕ} (base : β+3 ≤ f)
    (lo hi : Fin a → ℕ) (idx : V → Fin a)
    (siteIdx : ∀ g, G.site g ∈ area → G.site g ∈ Set.Ico (lo (idx g)) (hi (idx g)))
    (childrenInside : ∀ j, Set.Ico (lo j) (hi j) ⊆ area)
    (childrenOrder : ∀ i j, i < j → hi i ≤ lo j)
    (α : ℕ → ℝ) (mono : Monotone α) (αnon : 0 ≤ α (2*K))
    {ε p permission t U : ℝ} (eps : extensionCap f (β+3) K p permission (α (2*K)) ≤ ε)
    (εnon : 0 ≤ ε) (pnon : 0 ≤ p) (permNon : 0 ≤ permission) (tnon : 0 ≤ t) (Unon : 0 ≤ U)
    (tSmall : t ≤ 1/4) (uSmall : U ≤ 1/4)
    (rankRate : ∀ g : V, law.odds (.inl g) ≤ p) (siteRate : ∀ j, law.odds (.inr j) ≤ permission)
    (rawOld : ∀ x g, g ∈ old x → law.succeeds (.inl g) (x (.inl g)) ∧
      law.succeeds (.inr (G.siteName g)) (x (.inr (G.siteName g))))
    (childCover : ∀ j g, G.site g ∈ Set.Ico (lo j) (hi j) →
      law.prob (fun x => G.covers (Set.Ico (lo j) (hi j)) live β g (old x)) ≤ t)
    (mergedCover : ∀ g, G.site g ∈ area → law.prob (fun x => G.covers area live (β+3) g (old x)) ≤ U) :
    let pass := screened law area live old (β+3) (2*K) α
    let F := fun g => G.cutFamily area live pass f (β+3) K g
    let w := fun B => law.weight (cutPins G.siteName B)
    (∀ B, B.card ≤ K → (∃ x, passes pass B x) → w B/2 ≤ law.prob (passes pass B)) →
    ∀ g, G.site g ∈ area →
      (∑ B ∈ F g, w B) ≤ 2*(searchCount f (β+3) K)*U ∧
      (∀ T : Finset G.Pin, (∑ B ∈ (F g).filter (fun B => T ⊂ cutPins G.siteName B), w B) ≤ ε*law.weight T) ∧
      (∑ B ∈ (F g).filter (G.eastHit area live g), w B) ≤ rarityCap a K ε p t U := by
  intro pass F w joint g inside
  have opened (x : G.RankDraw h) : pass x ⊆ old x := Finset.filter_subset ..
  have raw (x : G.RankDraw h) (g : V) (hg : g ∈ pass x) := rawOld x g (opened x hg)
  have data (B : Finset V) (hb : B ∈ F g) : B.card ≤ K ∧ G.minimalCut area live f (β+3) g B ∧
      ∃ x, passes pass B x := by
    change B ∈ G.cutFamily area live pass f (β+3) K g at hb
    simpa only [cutFamily,Finset.mem_filter,Finset.mem_univ,true_and] using hb
  have jt (B : Finset V) (hb : B ∈ F g) : w B/2 ≤ law.prob (passes pass B) :=
    joint B (data B hb).1 (data B hb).2.2
  have mass := cutFamily_mass (law:=law) (area:=area) (live:=live) (oldOpen:=old) (d:=2*K) (α:=α)
    f K g base U (mergedCover g inside) jt
  have ext (T : Finset G.Pin) : (∑ B ∈ (F g).filter (fun B => T ⊂ cutPins G.siteName B), w B) ≤ ε * law.weight T := by
    have hh := strict_extensions (law:=law) (area:=area) (live:=live) (oldOpen:=old) (α:=α)
      f K g p permission pnon permNon mono αnon rankRate siteRate raw jt T
    have out := hh.trans (mul_le_mul_of_nonneg_right eps (law.weight_positive T).le)
    convert out using 1
    apply Finset.sum_congr
    · ext B
      simp only [Finset.mem_filter,F,pass]
    · intro B _
      rfl
  refine ⟨mass,ext,?_⟩
  let straddles := (F g).filter (G.eastHit area live g)
  have hs (B : Finset V) (hb : B ∈ straddles) := data B (Finset.mem_filter.mp hb).1
  have restricted (T : Finset G.Pin) (_ : T.Nonempty) :
      (∑ B ∈ straddles.filter (fun B => T ⊂ cutPins G.siteName B), w B) ≤ ε * law.weight T := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun B _ _ => (law.weight_positive _).le)).trans (ext T)
    exact Finset.filter_subset_filter _ (Finset.filter_subset ..)
  exact two_spine_weight law inside base lo hi idx siteIdx childrenInside childrenOrder
    straddles pass old (fun B hb => (hs B hb).1) (fun B hb => (hs B hb).2.1)
    (fun B hb => (hs B hb).2.2) (fun B hb => (Finset.mem_filter.mp hb).2) opened raw joint
    εnon pnon tnon Unon rankRate restricted tSmall uSmall childCover mergedCover

variable {r : ℕ} (grid : RankGrid h) {permit : ℝ} (permitPos : 0 < permit) (permitLe : permit ≤ 1)
  (later : r+1 ≤ h+1) (positive : 0 < grid.below (r+1))

/-- The deterministic one-round gate bound, with both cutoff probabilities
expressed on the single draw. The same plan works after fixing any ignored
site whose keys are removed by `keep`. -/
theorem west_coverage_actual {b K R : ℕ} (βwide : cutBudget (cutBudget b b K) b K+13 ≤ R)
    (α : ℕ → ℝ) (oldObs : G.Reveal r → Finset V) (coords : Finset G.Pin) (fixed : G.RankDraw h)
    (keep : V → Prop) (outside : ∀ g, keep g → (Sum.inl g : G.Pin) ∉ coords)
    (avoid : ∀ B : Finset V, (∀ g ∈ B, keep g) → Disjoint (cutPins G.siteName B) coords)
    {U ε M rare errorShort errorLong threshold target : ℝ} (Usmall : U ≤ 1/4) (epsNon : 0 ≤ ε)
    (errorPos : 0 ≤ threshold + errorLong) (select : CutSelector V slots := arbitraryCutSelector) :
    let law := grid.law (fun _ : G.Site => permit) (fun _ => permitPos) (fun _ => permitLe)
      r ((Nat.le_succ _).trans later) (positive.trans_le (grid.decreasing (Nat.le_succ _)))
    let late := grid.law (fun _ : G.Site => permit) (fun _ => permitPos) (fun _ => permitLe) (r+1) later positive
    let old := oldObs ∘ G.rankObservation r
    let pass := screened law area live old b (2*K) α
    let F₀ := fun g => G.cutFamily area live pass b b K g
    let longer := cutBudget b b K
    let F₁ := fun g => G.cutFamily area live pass longer b K g
    let w := fun B => law.weight (cutPins G.siteName B)
    let p := grid.below r
    let ζ := grid.below (r+1)/p
    let thin := fun x : G.RankDraw h => (pass x).filter (fun g => keep g ∧ late.succeeds (.inl g) (x (.inl g)))
    (∀ x g, g ∈ old x → law.succeeds (.inl g) (x (.inl g)) ∧ law.succeeds (.inr (G.siteName g)) (x (.inr (G.siteName g)))) →
    (∀ B, B.card ≤ K → (∃ x, passes pass B x) → w B/2 ≤ law.prob (passes pass B)) →
    (∀ g, G.site g ∈ area → law.prob (fun x => G.covers area live b g (old x)) ≤ U) →
    (∀ g, G.site g ∈ area → (law.fixedLaw coords fixed).prob (fun x => G.covers area live b g ((old x).filter keep)) ≤ U) →
    (∀ g, G.site g ∈ area → (∑ B ∈ F₀ g, w B) ≤ M) →
    (∀ g, G.site g ∈ area → ∀ T : Finset G.Pin, T.Nonempty → (∑ B ∈ (F₁ g).filter (fun B => T ⊂ cutPins G.siteName B), w B) ≤ ε*law.weight T) →
    (∀ g, G.site g ∈ area → (∑ B ∈ (F₀ g).filter (G.eastHit area live g), w B) ≤ rare) →
    (∀ g, G.site g ∈ area → (∑ B ∈ (F₁ g).filter (G.eastHit area live g), w B) ≤ rare) →
    (searchCount b b K * ζ^K * U ≤ errorShort) → (searchCount longer b K * ζ^K * U ≤ errorLong) →
    (rare + 16*((2:ℝ)^(2*K)-1)*ε*U < threshold) →
    (2*p + max (threshold+errorLong) (errorShort+rare+K*p*M) ≤ target) →
    ∀ bits u, G.site u ∈ area → (law.fixedLaw coords fixed).prob (fun x =>
      G.directionCover area (after (G.westPlan law live old area b K α threshold select) bits) (bits none) R u (thin x)) ≤ target := by
  intro law late old pass F₀ longer F₁ w p ζ thin rawOld joint merged fixedMerged mass ext rare₀ rare₁ E₀ E₁ discard targetBound
  let full := fun x : G.RankDraw h => (pass x).filter (fun g => late.succeeds (.inl g) (x (.inl g)))
  let wide := cutBudget longer b K
  let plan := G.westPlan law live old area b K α threshold select
  have ppos : 0 < p := positive.trans_le (grid.decreasing (Nat.le_succ _))
  have ζnon : 0 ≤ ζ := div_nonneg positive.le ppos.le
  have rankRate (g : V) : law.odds (.inl g) ≤ p := (grid.rank_cdf r ((Nat.le_succ _).trans later)).le
  have oldRank (x : G.RankDraw h) (g : V) (hg : g ∈ old x) : r ≤ (x (.inl g) : Fin (h+1)).val :=
    (rawOld x g hg).1
  have opened (x : G.RankDraw h) : pass x ⊆ old x := Finset.filter_subset ..
  have raw (x : G.RankDraw h) (g : V) (hg : g ∈ pass x) := rawOld x g (opened x hg)
  have escape (x : G.RankDraw h) (g : V) (hg : g ∈ pass x) :=
    screened_escape (law:=law) (d:=2*K) (α:=α) x g (Finset.mem_filter.mp hg).2.1
  have extract (base : ℕ) (hbase : b ≤ base) (g : V) (inside : G.site g ∈ area)
      (coords : Finset G.Pin) (keep : V → Prop) (outside : ∀ k, keep k → (Sum.inl k : G.Pin) ∉ coords)
      (avoid : ∀ B : Finset V, (∀ k ∈ B, keep k) → Disjoint (cutPins G.siteName B) coords)
      (oldBound : (law.fixedLaw coords fixed).prob (fun x => G.covers area live b g ((old x).filter keep)) ≤ U) :
      (law.fixedLaw coords fixed).prob (fun x => G.covers area live (cutBudget base b K) g
          ((pass x).filter (fun k => keep k ∧ late.succeeds (.inl k) (x (.inl k)))) ∧
        ¬∃ B ∈ (G.cutFamily area live pass base b K g).filter (fun B => Disjoint (cutPins G.siteName B) coords),
          B ⊆ (pass x).filter (fun k => keep k ∧ late.succeeds (.inl k) (x (.inl k)))) ≤ searchCount base b K*ζ^K*U := by
    have h := screened_extraction_fixed (area:=area) (live:=live) (start:=g) grid (fun _ => permit)
      (fun _ => permitPos) (fun _ => permitLe) (Nat.le_succ r) later positive base b K hbase α oldObs oldRank coords fixed keep outside avoid
    -- The law at either cutoff uses the same masses on the underlying bins.
    exact h.trans (mul_le_mul_of_nonneg_left oldBound (mul_nonneg (by positivity) (pow_nonneg ζnon _)))
  have totalExtract (base : ℕ) (hbase : b ≤ base) (g : V) (inside : G.site g ∈ area) :
      law.prob (fun x => G.covers area live (cutBudget base b K) g (full x) ∧
        ¬∃ B ∈ G.cutFamily area live pass base b K g, B ⊆ full x) ≤ searchCount base b K*ζ^K*U := by
    have localCover : (law.fixedLaw ∅ fixed).prob (fun x => G.covers area live b g ((old x).filter (fun _ => True))) ≤ U := by
      simpa only [law.fixedLaw_empty_prob,Finset.filter_true] using merged g inside
    have h := extract base hbase g inside ∅ (fun _ => True) (fun _ _ => Finset.notMem_empty _)
      (fun _ _ => Finset.disjoint_empty_right _) localCover
    simpa only [law.fixedLaw_empty_prob,true_and,Finset.disjoint_empty_right,Finset.filter_true,full] using h
  have longerBound : b ≤ longer := Nat.le_add_right ..
  have westBudget : 5+(wide+3) ≤ R := by
    rw [show 5+(wide+3)=wide+8 by ring]
    exact (Nat.add_le_add_left (Nat.le_add_right 8 5) wide).trans βwide
  have eastBudget : 5+(longer+6) ≤ R := by
    have lw : longer ≤ wide := Nat.le_add_right ..
    rw [show 5+(longer+6)=longer+11 by ring]
    exact (Nat.add_le_add lw (Nat.le_add_right 11 2)).trans βwide
  have info (base : ℕ) (g : V) (B : Finset V) (mem : B ∈ G.cutFamily area live pass base b K g) :
      B.card ≤ K ∧ G.covers area live base g B ∧ ∃ x, passes pass B x := by
    simp only [cutFamily,Finset.mem_filter,Finset.mem_univ,true_and] at mem
    obtain ⟨card,cut,possible⟩ := mem
    exact ⟨card,fun p h => cut.1 p (h.more (Nat.le_add_right ..)),possible⟩
  have core := merger_round law longerBound westBudget eastBudget F₀ F₁ old pass full opened
    (fun _ => Finset.filter_subset ..) raw escape joint ppos.le epsNon errorPos Usmall
    (fun _ g _ => rankRate g) merged
    (fun g _ _ B hb => ⟨(info b g B hb).1,(info b g B hb).2.1⟩)
    (fun g _ _ B hb => info longer g B hb) (fun g h _ T hT => ext g h T hT)
    (fun g h _ => mass g h) (fun g h _ => rare₀ g h) (fun g h _ => rare₁ g h)
    (fun g h _ => (totalExtract b le_rfl g h).trans E₀)
    (fun g h _ => (totalExtract longer longerBound g h).trans E₁) discard targetBound select
  have light (g : V) (inside : G.site g ∈ area) (shore : G.shore true g) (none : plan g = none) :=
    ((core.2.1 g inside shore).mp none).le
  let eligible := fun x : G.RankDraw h => (pass x).filter keep
  have choose (x : G.RankDraw h) : thin x ⊆ eligible x := fun g h =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩
  exact merger_coverage_ignored law plan westBudget eastBudget F₀ F₁ coords fixed eligible thin choose
    (fun x g h => raw x g (Finset.mem_filter.mp h).1) (fun x g h => outside g (Finset.mem_filter.mp h).2)
    (fun x g h => by
      obtain ⟨path,hp,miss⟩ := escape x g (Finset.mem_filter.mp h).1
      exact ⟨path,hp,fun k hc he => miss k hc (Finset.mem_filter.mp he).1⟩)
    ppos.le errorPos (fun x g h => rankRate g) light
    (fun g _ _ B hb => ⟨(info b g B hb).1,(info b g B hb).2.1⟩)
    (fun g inside _ => mass g inside) (fun g inside _ => rare₀ g inside)
    (fun g h _ => (extract b le_rfl g h coords keep outside avoid (fixedMerged g h)).trans E₀)
    (fun g h _ => (extract longer longerBound g h coords keep outside avoid (fixedMerged g h)).trans E₁) targetBound

end HirschJournal.Marking.Board
