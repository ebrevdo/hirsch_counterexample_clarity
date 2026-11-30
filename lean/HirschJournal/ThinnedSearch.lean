import HirschJournal.Thinning
import HirschJournal.CutSearch
import HirschJournal.FixedSiteLaw

/-!
# Appendix A.2. The thinned search error

The search at a given observation is fixed before seeing tighter rank
cutoffs. Failure to extract a minimal cut forces a `K`-key selection in
that search. The early coverage event is measurable in the same coarser
observations.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} [Fintype V] {slots : ℕ} {G : Board V slots} {area : Set ℕ} {live : V → Prop}
  {h : ℕ} (grid : RankGrid h) (permit : G.Site → ℝ)
  (permit_pos : ∀ j, 0 < permit j) (permit_le : ∀ j, permit j ≤ 1)
  {early late : ℕ} (order : early ≤ late) (late_le : late ≤ h + 1) (late_pos : 0 < grid.below late)

abbrev Reveal (G : Board V slots) (early : ℕ) := G.Pin → Fin (early + 1) → Bool

abbrev RankState (G : Board V slots) (h : ℕ) := Pins.Draw (RankGrid.Coordinate V G.Site h)

/-- The actual screen factors through the observation available before
reading any tighter rank bins. -/
theorem screened_observation {r : ℕ} (r_le : r ≤ h+1) (r_pos : 0 < grid.below r)
    (old : G.Reveal r → Finset V) (escape d : ℕ) (α : ℕ → ℝ) :
    let law := grid.law permit permit_pos permit_le r r_le r_pos
    let obs := fun x : G.RankState h => fun i => RankGrid.observe r i (x i)
    ∃ seen : G.Reveal r → Finset V, (∀ o, seen o ⊆ old o) ∧
      ∀ x, seen (obs x) = screened law area live (old ∘ obs) escape d α x := by
  intro law obs
  let pass := screened law area live (old ∘ obs) escape d α
  have successful (x : G.RankState h) (i : G.Pin) : law.succeeds i (x i) ↔ obs x i (Fin.last r) = true := by
    rcases i with g | site
    · exact decide_eq_true_iff.symm
    · rfl
  have same {x y : G.RankState h} (eq : obs x = obs y) : pass x = pass y := by
    have equalE (g : V) : blocked area live (old ∘ obs) escape g x ↔
        blocked area live (old ∘ obs) escape g y := by
      simp only [blocked,Function.comp_apply,eq]
    have present (T : Finset G.Pin) : law.present T x ↔ law.present T y := by
      unfold Pins.present
      simp only [successful,eq]
    ext g
    change g ∈ screened law area live (old ∘ obs) escape d α x ↔
      g ∈ screened law area live (old ∘ obs) escape d α y
    constructor
    · intro entry
      have hx := Finset.mem_filter.mp entry
      exact Finset.mem_filter.mpr ⟨by simpa only [Function.comp_apply,eq] using hx.1,
        mt (equalE g).mpr hx.2.1,
        fun T hc ht => hx.2.2 T hc ((present T).mpr ht)⟩
    · intro entry
      have hy := Finset.mem_filter.mp entry
      exact Finset.mem_filter.mpr ⟨by simpa only [Function.comp_apply,← eq] using hy.1,
        mt (equalE g).mp hy.2.1,
        fun T hc ht => hy.2.2 T hc ((present T).mp ht)⟩
  let seen := fun o => if hx : ∃ x, obs x = o then pass hx.choose else ∅
  refine ⟨seen,?_,?_⟩
  · intro o
    by_cases h : ∃ x, obs x = o
    · rw [show seen o = pass h.choose by simp only [seen,dite_eq_left h]]
      intro g hg
      have here : g ∈ old (obs h.choose) := (Finset.mem_filter.mp hg).1
      exact h.choose_spec ▸ here
    · simp only [seen,dite_eq_right h,Finset.empty_subset]
  · intro x
    have h : ∃ y, obs y = obs x := ⟨x,rfl⟩
    simp only [seen,dite_eq_left h]
    exact same h.choose_spec

include order in
/-- Appendix A.2. The probability that the thinned keys cover at the final
budget without supplying a small cut is at most the bounded-search size
multiplied by `ζ^K` and old coverage probability. -/
theorem search_extraction_error {start : V} (base escape K : ℕ) (hbase : escape ≤ base)
    (old seen : G.Reveal early → Finset V)
    (older : ∀ o, seen o ⊆ old o)
    (olderRanks : ∀ x : G.RankState h, ∀ g ∈ seen (fun i => RankGrid.observe early i (x i)),
      early ≤ (x (.inl g) : Fin (h+1)).val)
    (available : ∀ x : G.RankState h, ∀ g ∈ seen (fun i => RankGrid.observe early i (x i)),
      ∃ p, G.WestTest area escape g p ∧ ∀ k ∈ G.charges live p,
        k ∈ seen (fun i => RankGrid.observe early i (x i)) → G.site k = G.site g) :
    let obs := fun x : G.RankState h => fun i => RankGrid.observe early i (x i)
    let q : Pins G.Pin (RankGrid.Coordinate V G.Site h) := grid.law permit permit_pos permit_le late late_le late_pos
    let thin := fun x => (seen (obs x)).filter (fun g => q.succeeds (.inl g) (x (.inl g)))
    let family := G.cutFamily area live (seen ∘ obs) base escape K start
    let N := ∑ n ∈ Finset.range (K+1), (K * (cutBudget base escape K+3) + 1 +(escape+3)) ^ n
    q.prob (fun x => G.covers area live (cutBudget base escape K) start (thin x) ∧
      ¬∃ B ∈ family, B ⊆ thin x) ≤ N * (grid.below late / grid.below early) ^ K *
      q.prob (fun x => G.covers area live escape start (old (obs x))) := by
  intro obs q thin family N
  let good := fun o : G.Reveal early => G.covers area live escape start (old o)
  let legal := fun (o : G.Reveal early) (nodes : Finset (Finset V)) => nodes.card ≤ N ∧
    (∀ S ⊆ seen o, G.covers area live (cutBudget base escape K) start S →
        (∃ B ∈ nodes, B ⊆ S ∧ B.card ≤ K ∧ G.minimalCut area live base escape start B) ∨
        ∃ T ∈ nodes, T ⊆ S ∧ T.card = K)
  let nodes := fun o => if h : ∃ f, legal o f then h.choose else ∅
  have valid (x : G.RankState h) : legal (obs x) (nodes (obs x)) := by
    obtain ⟨f, hcard, _, hsearch⟩ := G.bounded_search (area := area) (live := live) (u := start)
      (seen (obs x)) base escape K (available x)
    have he : ∃ f, legal (obs x) f := ⟨f,hcard,hsearch⟩
    simpa only [nodes,dite_eq_left he] using he.choose_spec
  have count (o : G.Reveal early) : (nodes o).card ≤ N := by
    by_cases h : ∃ f, legal o f
    · simpa only [nodes,dite_eq_left h] using h.choose_spec.1
    · simp [nodes,h]
  let selects := fun o : G.Reveal early =>
    if good o then (nodes o).filter (fun S => S.card = K ∧ S ⊆ seen o) else ∅
  have pick (o : G.Reveal early) (S : Finset V) (hp : S ∈ selects o) : S.card = K ∧ S ⊆ seen o := by
    by_cases h : good o
    · change S ∈ (if good o then (nodes o).filter _ else ∅) at hp
      rw [ite_eq_left h] at hp
      exact (Finset.mem_filter.mp hp).2
    · simp [selects,h] at hp
  have size : ∀ o S, S ∈ selects o → S.card = K := fun o S hp => (pick o S hp).1
  have limit : ∀ o, (selects o).card ≤ N := by
    intro o
    by_cases ho : good o
    · unfold selects
      rw [ite_eq_left ho]
      exact (Finset.card_filter_le ..).trans (count o)
    · simp [selects,ho]
  have oldCover : ∀ o, (selects o).Nonempty → good o := by
    intro o h
    by_contra no
    simp [selects,no] at h
  have ranks : ∀ x : G.RankState h, ∀ S, S ∈ selects (obs x) → ∀ g ∈ S,
      early ≤ (x (.inl g) : Fin (h+1)).val := by
    intro x S hS g hg
    exact olderRanks x g ((pick (obs x) S hS).2 hg)
  have bound := grid.thinning_bound permit permit_pos permit_le order late_le late_pos selects good N K size limit oldCover ranks
  apply le_trans _ bound
  apply q.prob_mono
  intro x hx
  have thinSub : thin x ⊆ seen (obs x) := Finset.filter_subset ..
  have oldCovers : good (obs x) := by
    intro p hp
    have hle : escape ≤ cutBudget base escape K := hbase.trans (Nat.le_add_right ..)
    obtain ⟨g,hg,ht⟩ := hx.1 p (hp.more hle)
    exact ⟨g,hg,older _ (thinSub ht)⟩
  rcases (valid x).2 (thin x) thinSub hx.1 with small | large
  · obtain ⟨B, _, hB, hsize, hmin⟩ := small
    have mem : B ∈ family := by
      unfold family cutFamily
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨hsize,hmin,x,hB.trans thinSub⟩
    exact (hx.2 ⟨B,mem,hB⟩).elim
  · obtain ⟨S,hS,hsub,hK⟩ := large
    have selected : S ∈ selects (obs x) := by
      unfold selects
      rw [ite_eq_left oldCovers]
      exact Finset.mem_filter.mpr ⟨hS,hK,hsub.trans thinSub⟩
    refine ⟨S,selected,?_⟩
    intro i hi
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp (hsub hg)).2

include order in
/-- Appendix A.2. The revealed search and the thinning bound remain valid
after fixing a site and excluding its keys. A cut extracted in this
experiment belongs to the original deterministic family. -/
theorem search_extraction_error_fixed {start : V} (base escape K : ℕ) (hbase : escape ≤ base)
    (old seen : G.Reveal early → Finset V) (older : ∀ o, seen o ⊆ old o)
    (olderRanks : ∀ x : G.RankState h, ∀ g ∈ seen (fun i => RankGrid.observe early i (x i)),
      early ≤ (x (.inl g) : Fin (h+1)).val)
    (available : ∀ x : G.RankState h, ∀ g ∈ seen (fun i => RankGrid.observe early i (x i)),
      ∃ p, G.WestTest area escape g p ∧ ∀ k ∈ G.charges live p,
        k ∈ seen (fun i => RankGrid.observe early i (x i)) → G.site k = G.site g)
    (coords : Finset G.Pin) (fixed : G.RankState h) (keep : V → Prop)
    (outside : ∀ g, keep g → (Sum.inl g : G.Pin) ∉ coords)
    (avoid : ∀ B : Finset V, (∀ g ∈ B, keep g) → Disjoint (cutPins G.siteName B) coords) :
    let obs := fun x : G.RankState h => fun i => RankGrid.observe early i (x i)
    let q : Pins G.Pin (RankGrid.Coordinate V G.Site h) := grid.law permit permit_pos permit_le late late_le late_pos
    let thin := fun x => (seen (obs x)).filter (fun g => keep g ∧ q.succeeds (.inl g) (x (.inl g)))
    let family := (G.cutFamily area live (seen ∘ obs) base escape K start).filter
      (fun B => Disjoint (cutPins G.siteName B) coords)
    let N := ∑ n ∈ Finset.range (K+1), (K * (cutBudget base escape K+3) + 1 +(escape+3)) ^ n
    (q.fixedLaw coords fixed).prob (fun x => G.covers area live (cutBudget base escape K) start (thin x) ∧
      ¬∃ B ∈ family, B ⊆ thin x) ≤ N * (grid.below late / grid.below early) ^ K *
      (q.fixedLaw coords fixed).prob (fun x => G.covers area live escape start ((old (obs x)).filter keep)) := by
  intro obs q thin family N
  let assign (o : G.Reveal early) : G.Reveal early := fun i =>
    if i ∈ coords then RankGrid.observe early i (fixed i) else o i
  have replaceObs (x : G.RankState h) : assign (obs x) = obs (Pins.replace coords fixed x) := by
    funext i
    by_cases hi : i ∈ coords <;> simp [assign,obs,Pins.replace,hi]
  let old' (o : G.Reveal early) := (old (assign o)).filter keep
  let seen' (o : G.Reveal early) := (seen (assign o)).filter keep
  let thin' (x : G.RankState h) := (seen' (obs x)).filter (fun g => q.succeeds (.inl g) (x (.inl g)))
  let family' := G.cutFamily area live (seen' ∘ obs) base escape K start
  have older' (o : G.Reveal early) : seen' o ⊆ old' o :=
    Finset.filter_subset_filter _ (older (assign o))
  have rank' (x : G.RankState h) (g : V) (hg : g ∈ seen' (obs x)) : early ≤ (x (.inl g) : Fin (h+1)).val := by
    obtain ⟨inSeen,good⟩ := Finset.mem_filter.mp hg
    rw [replaceObs] at inSeen
    have rank := olderRanks (Pins.replace coords fixed x) g inSeen
    simpa [Pins.replace,outside g good] using rank
  have available' (x : G.RankState h) (g : V) (hg : g ∈ seen' (obs x)) :
      ∃ p, G.WestTest area escape g p ∧ ∀ k ∈ G.charges live p, k ∈ seen' (obs x) → G.site k = G.site g := by
    have inSeen := (Finset.mem_filter.mp hg).1
    rw [replaceObs] at inSeen
    obtain ⟨path,test,miss⟩ := available (Pins.replace coords fixed x) g inSeen
    refine ⟨path,test,fun k charge hk => miss k charge ?_⟩
    change k ∈ seen (obs (Pins.replace coords fixed x))
    rw [← replaceObs]
    exact (Finset.mem_filter.mp hk).1
  have sameThin (x : G.RankState h) : thin' x = thin (Pins.replace coords fixed x) := by
    ext g
    simp only [thin',seen',thin,Finset.mem_filter,replaceObs,and_assoc]
    constructor
    · rintro ⟨hs,hk,hp⟩
      exact ⟨hs,hk,by simpa [Pins.replace,outside g hk] using hp⟩
    · rintro ⟨hs,hk,hp⟩
      exact ⟨hs,hk,by simpa [Pins.replace,outside g hk] using hp⟩
  have included : family' ⊆ family := by
    intro B hb
    unfold family' cutFamily at hb
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hb
    obtain ⟨card,minimal,x,passes⟩ := hb
    have eligible (g : V) (hg : g ∈ B) := Finset.mem_filter.mp (passes hg)
    refine Finset.mem_filter.mpr ⟨?_,avoid B (fun g hg => (eligible g hg).2)⟩
    unfold cutFamily
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨card,minimal,Pins.replace coords fixed x,fun g hg => ?_⟩
    change g ∈ seen (obs (Pins.replace coords fixed x))
    rw [← replaceObs]
    exact (eligible g hg).1
  have bound := search_extraction_error (start:=start) grid permit permit_pos permit_le order late_le late_pos base escape K
    hbase old' seen' older' rank' available'
  change q.prob (fun x => G.covers area live (cutBudget base escape K) start (thin' x) ∧
    ¬∃ B ∈ family', B ⊆ thin' x) ≤ N * (grid.below late / grid.below early)^K *
      q.prob (fun x => G.covers area live escape start (old' (obs x))) at bound
  rw [q.fixedLaw_prob,q.fixedLaw_prob]
  have sameOld : (fun x => G.covers area live escape start ((old (obs (Pins.replace coords fixed x))).filter keep)) =
      fun x => G.covers area live escape start (old' (obs x)) := by
    funext x
    simp only [old',replaceObs]
  rw [sameOld]
  apply le_trans _ bound
  apply q.prob_mono
  intro x hx
  change G.covers area live (cutBudget base escape K) start (thin (Pins.replace coords fixed x)) ∧ _ at hx
  rw [sameThin]
  exact ⟨hx.1,fun ⟨B,hB,sub⟩ => hx.2 ⟨B,included hB,sub⟩⟩

include order in
/-- The fixed-site extraction bound for the actual deterministic screen.
Only the preceding open set needs to be known from the coarser bins. -/
theorem screened_extraction_fixed {start : V} (base escape K : ℕ) (hbase : escape ≤ base)
    (α : ℕ → ℝ) (old : G.Reveal early → Finset V)
    (oldRank : ∀ x : G.RankState h, ∀ g ∈ old (fun i => RankGrid.observe early i (x i)),
      early ≤ (x (.inl g) : Fin (h+1)).val)
    (coords : Finset G.Pin) (fixed : G.RankState h) (keep : V → Prop)
    (outside : ∀ g, keep g → (Sum.inl g : G.Pin) ∉ coords)
    (avoid : ∀ B : Finset V, (∀ g ∈ B, keep g) → Disjoint (cutPins G.siteName B) coords) :
    let obs := fun x : G.RankState h => fun i => RankGrid.observe early i (x i)
    let oldLaw : Pins G.Pin (RankGrid.Coordinate V G.Site h) :=
      grid.law permit permit_pos permit_le early (order.trans late_le) (late_pos.trans_le (grid.decreasing order))
    let q : Pins G.Pin (RankGrid.Coordinate V G.Site h) := grid.law permit permit_pos permit_le late late_le late_pos
    let pass := screened oldLaw area live (old ∘ obs) escape (2*K) α
    let thin := fun x => (pass x).filter (fun g => keep g ∧ q.succeeds (.inl g) (x (.inl g)))
    let family := (G.cutFamily area live pass base escape K start).filter
      (fun B => Disjoint (cutPins G.siteName B) coords)
    let N := ∑ n ∈ Finset.range (K+1), (K * (cutBudget base escape K+3) + 1 +(escape+3)) ^ n
    (q.fixedLaw coords fixed).prob (fun x => G.covers area live (cutBudget base escape K) start (thin x) ∧
      ¬∃ B ∈ family, B ⊆ thin x) ≤ N * (grid.below late / grid.below early) ^ K *
      (q.fixedLaw coords fixed).prob (fun x => G.covers area live escape start ((old (obs x)).filter keep)) := by
  intro obs oldLaw q pass thin family N
  obtain ⟨seen,older,same⟩ := screened_observation (area:=area) (live:=live) grid permit permit_pos permit_le
    (order.trans late_le) (late_pos.trans_le (grid.decreasing order)) old escape (2*K) α
  have cast (x : G.RankState h) : seen (obs x) = pass x := same x
  have olderRank (x : G.RankState h) (g : V) (hg : g ∈ seen (obs x)) :
      early ≤ (x (.inl g) : Fin (h+1)).val := oldRank x g (older _ hg)
  have escapeSeen (x : G.RankState h) (g : V) (hg : g ∈ seen (obs x)) :
      ∃ p, G.WestTest area escape g p ∧ ∀ k ∈ G.charges live p, k ∈ seen (obs x) → G.site k = G.site g := by
    have entry : g ∈ pass x := (cast x) ▸ hg
    obtain ⟨p,hp,hm⟩ := screened_escape (law:=oldLaw) x g ((Finset.mem_filter.mp entry).2.1)
    exact ⟨p,hp,fun k hc hk => hm k hc ((cast x) ▸ hk)⟩
  have h := search_extraction_error_fixed (start:=start) grid permit permit_pos permit_le
    order late_le late_pos base escape K hbase old seen older olderRank escapeSeen coords fixed keep outside avoid
  have eq : seen ∘ obs = pass := funext cast
  change (q.fixedLaw coords fixed).prob (fun x => G.covers area live (cutBudget base escape K) start
      (((seen ∘ obs) x).filter (fun g => keep g ∧ q.succeeds (.inl g) (x (.inl g)))) ∧
        ¬∃ B ∈ (G.cutFamily area live (seen ∘ obs) base escape K start).filter
          (fun B => Disjoint (cutPins G.siteName B) coords),
          B ⊆ ((seen ∘ obs) x).filter (fun g => keep g ∧ q.succeeds (.inl g) (x (.inl g)))) ≤
      N * (grid.below late / grid.below early) ^ K *
        (q.fixedLaw coords fixed).prob (fun x => G.covers area live escape start ((old (obs x)).filter keep)) at h
  rw [eq] at h
  exact h

end HirschJournal.Marking.Board
