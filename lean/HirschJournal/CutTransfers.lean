import HirschJournal.MarkingPaths

/-!
# Appendix A.3. Transfer of coverage along the two spines

A child's missed west test remains a missed merged test when straight west
charges beyond that child cannot belong to the cut. Counting by actual
source sites keeps the budget at the child's budget plus three.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking.Board

variable {V : Type} {slots : ℕ} {G : Board V slots} {area larger : Set ℕ}
  {u v : V} {path : List (Step V)} {d : Bool} {live : V → Prop}

private theorem move_rank {m : Step V} (h : G.valid m) : G.rank m.source < G.rank m.destination := by
  rcases h with e | ⟨hn, k, hk⟩
  · exact G.basic_rank e
  · exact G.candidate_rank hk hn

theorem Walk.ranks (h : G.Walk area u path v) : G.rank u ≤ G.rank v := by
  induction h with
  | stop => rfl
  | next _ hm _ ih => exact (move_rank hm).le.trans ih

theorem Walk.charge_rank (h : G.Walk area u path v) {g : V} (hg : g ∈ G.charges live path) :
    G.rank u < G.rank g := by
  induction h with
  | stop => simp [charges] at hg
  | @next m moves last h₁ h₂ h₃ ih =>
    obtain ⟨p, hp, hb⟩ := List.mem_filterMap.mp hg
    rcases List.mem_cons.mp hp with he | ht
    · exact G.basic_rank (he ▸ G.charge_basic hb)
    · exact (move_rank h₂).trans (ih (List.mem_filterMap.mpr ⟨p, ht, hb⟩))

theorem Walk.widen (h : G.Walk area u path v) (sub : area ⊆ larger) : G.Walk larger u path v := by
  induction h with
  | stop => exact .stop _
  | next hi hm _ ih => exact .next (sub hi) hm ih

theorem Walk.sources (h : G.Walk area u path v) (m : Step V) (hm : m ∈ path) : G.site m.source ∈ area := by
  induction h with
  | stop => simp at hm
  | @next head rest last h₁ h₂ _ ih =>
    rcases List.mem_cons.mp hm with h | h
    · exact h.symm ▸ h₁
    · exact ih h

theorem Walk.charge_inside (h : G.Walk area u path v) {g : V} (hg : g ∈ G.charges live path) : G.site g ∈ area := by
  obtain ⟨m, hm, hc⟩ := List.mem_filterMap.mp hg
  exact (G.charge_site hc).symm ▸ h.sources m hm

private theorem Walk.start_inside (h : G.Walk area u path v) (nonempty : path ≠ []) : G.site u ∈ area := by
  cases h with
  | stop => exact (nonempty rfl).elim
  | next h _ _ => exact h

private theorem Walk.nil_endpoint (h : G.Walk area u [] v) : u = v := by
  cases h
  rfl

theorem Walk.last_exit (h : G.Walk area u path v) (hi : G.site u ∈ area) (ho : G.site v ∉ area) :
    ∃ m ∈ path, G.valid m ∧ m.destination = v ∧ G.site m.source ∈ area := by
  induction h with
  | stop => exact (ho hi).elim
  | @next m moves last h₁ h₂ ht ih =>
    by_cases h : G.site m.destination ∈ area
    · obtain ⟨p, hp, hm, he, hin⟩ := ih h ho
      exact ⟨p, List.mem_cons_of_mem _ hp, hm, he, hin⟩
    · by_cases he : moves = []
      · subst moves
        exact ⟨m, List.mem_cons_self .., h₂, ht.nil_endpoint, h₁⟩
      · exact (h (ht.start_inside he)).elim

theorem crossing_shore {m : Step V} (hb : G.basic m.source m.direction = some m.destination)
    (different : G.site m.destination ≠ G.site m.source) : G.shore (!m.direction) m.destination := by
  cases hd : m.direction
  · have he := G.west (hd ▸ hb)
    simp only [site] at different
    simp only [shore, Bool.not_false, ite_eq_left]
    omega
  · have he := G.east (hd ▸ hb)
    simp only [site] at different
    simp only [shore, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    omega

theorem charge_shore {m : Step V} {g : V} (h : G.charge live m = some g) : G.shore m.direction g := by
  have hf : G.flagged live m.source m.direction := by
    by_contra hn
    simp [charge, hn] at h
  obtain ⟨k,v,hk,_⟩ := hf
  have shape := (G.candidate_shape hk).1
  cases hd : m.direction
  · have he := G.west (hd ▸ G.charge_basic h)
    simp [shore]
    omega
  · have he := G.east (hd ▸ G.charge_basic h)
    simp [shore]
    omega

theorem Spine.west_sources (h : G.Spine area false u path v) (m : Step V) (hm : m ∈ path) :
    G.layer m.source ≤ G.layer u := by
  induction h with
  | stop => simp at hm
  | @next head moves last hi hd hb ht ih =>
    rcases List.mem_cons.mp hm with he | hp
    · exact he ▸ le_rfl
    · have dec := G.west hb
      exact (ih hp).trans (by omega)

theorem Spine.west_moves (h : G.Spine area false u path v) (m : Step V) (hm : m ∈ path) :
    m.direction = false := by
  induction h with
  | stop => simp at hm
  | @next head moves last hi hd hb ht ih =>
    rcases List.mem_cons.mp hm with he | hp
    · exact he.symm ▸ hd
    · exact ih hp

private theorem Spine.west_nodup (h : G.Spine area false u path v) :
    (path.map (fun m => G.layer m.source)).Nodup := by
  induction h with
  | stop => simp
  | @next head moves last hi hd hb ht ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hm
    obtain ⟨m, hmem, equal⟩ := List.mem_map.mp hm
    change G.layer m.source = G.layer head.source at equal
    have hl := ht.west_sources m hmem
    have dec := G.west hb
    omega

/-- Straight west adds at most three moves at each new site. -/
theorem Spine.west_cost (h : G.Spine area false u path v) (s : ℕ) : G.cost s path ≤ 3 := by
  let t := (path.filter fun m => G.site m.source = s).map (fun m => G.layer m.source)
  have sublist : t.Sublist (path.map (fun m => G.layer m.source)) := List.Sublist.map _ List.filter_sublist
  have distinct : t.Nodup := sublist.nodup h.west_nodup
  have siteBounds : t.toFinset ⊆ Finset.Ico (3*s) (3*s+3) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    have he : G.layer m.source / 3 = s := of_decide_eq_true (List.mem_filter.mp hm).2
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  calc
    G.cost s path = t.length := by simp [cost, t]
    _ = t.toFinset.card := (List.toFinset_card_of_nodup distinct).symm
    _ ≤ (Finset.Ico (3*s) (3*s+3)).card := Finset.card_le_card siteBounds
    _ = 3 := by simp

/-- In a finite acyclic board a spine reaches a leaf or exits the block. -/
theorem spine_to_end [Fintype V] (start : V) (hi : G.site start ∈ area) (d : Bool) :
    ∃ path last, G.Spine area d start path last ∧ G.Ends area d last := by
  have total : (Finset.univ : Finset V).Nonempty := ⟨start, Finset.mem_univ _⟩
  obtain ⟨greatest, _, maxRank⟩ := (Finset.univ : Finset V).exists_max_image G.rank total
  have cap (x : V) : G.rank x ≤ G.rank greatest := maxRank x (Finset.mem_univ _)
  let rem := fun x => G.rank greatest - G.rank x
  suffices H : ∀ n (x : V), rem x = n → G.site x ∈ area →
      ∃ path last, G.Spine area d x path last ∧ G.Ends area d last by
    exact H _ start rfl hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x eq hx
    cases hstep : G.basic x d with
    | none =>
      have hl : G.leaf x := by
        cases d
        · unfold leaf
          cases he : G.basic x true
          · rfl
          · have hh := (G.both_or_neither x).mp (by simp [he])
            simp [hstep] at hh
        · exact hstep
      exact ⟨[],x,.stop x,Or.inl ⟨hx,hl⟩⟩
    | some y =>
      let m : Step V := ⟨x,d,y⟩
      by_cases hy : G.site y ∈ area
      · have small : rem y < n := by
          have h := G.basic_rank hstep
          have bound := cap y
          dsimp [rem] at *
          omega
        obtain ⟨path, last, hp, hlast⟩ := ih (rem y) small y rfl hy
        exact ⟨m :: path,last,.next (m := m) hx rfl hstep hp,hlast⟩
      · exact ⟨[m],y,.next (m := m) hx rfl hstep (.stop y),Or.inr ⟨hy,crossing_shore (m := m) hstep
          (fun e => hy (e.symm ▸ hx))⟩⟩


theorem cost_zero (G : Board V slots) (path : List (Step V)) (s : ℕ)
    (outside : ∀ m ∈ path, G.site m.source ≠ s) : G.cost s path = 0 := by
  have he : (path.filter fun m => G.site m.source = s) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro m hm
    obtain ⟨hl, hs⟩ := List.mem_filter.mp hm
    exact outside m hl (of_decide_eq_true hs)
  simp [cost, he]

/-- Appendix A.3. Restrict a cut to the child containing its westernmost
west-shore key. A missed child test could be extended to a missed merged
test. Its initial east spine adds at most three moves per site, and the west
continuation uses only sites strictly to the west of the child. -/
theorem child_restriction [Fintype V] {lo hi β : ℕ} {B : Finset V}
    (childInside : Set.Ico lo hi ⊆ area) (starts : G.site u ∈ Set.Ico lo hi)
    (westmost : ∀ k ∈ B, G.shore false k → lo ≤ G.site k)
    (coversMerged : G.covers area live (β + 3) u B) :
    G.covers (Set.Ico lo hi) live β u (B.filter fun k => G.site k ∈ Set.Ico lo hi) := by
  intro path hp
  by_contra missed
  obtain ⟨endpt, walk, ending⟩ := hp.walk
  have clean : ∀ g ∈ G.charges live path, g ∉ B := by
    intro g hg hB
    exact missed ⟨g,hg,Finset.mem_filter.mpr ⟨hB,walk.charge_inside hg⟩⟩
  have lifted := walk.widen childInside
  have length := hp.cost
  rcases ending with leaf | exit
  · have pathMerged : G.WestTest area (β + 3) u path :=
      ⟨u,endpt,[],path,rfl,.stop u,lifted,Or.inl ⟨childInside leaf.1,leaf.2⟩,length⟩
    obtain ⟨g,hg,hB⟩ := coversMerged path pathMerged
    exact clean g hg hB
  · have left : G.site endpt < lo := by
      obtain ⟨m, _, validity, eq, hins⟩ := walk.last_exit starts exit.1
      have outside : G.site m.destination ≠ G.site m.source := fun same => exit.1 (eq ▸ (same.symm ▸ hins))
      rcases validity with basic | ⟨_, k, hk⟩
      · have direction : m.direction = false := by
          cases hd : m.direction
          · rfl
          · have hw := crossing_shore basic outside
            have he := exit.2
            rw [← eq] at he
            simp [shore, hd] at hw he
            omega
        have moves := G.west (direction ▸ basic)
        have nonincrease : G.site m.destination ≤ G.site m.source := Nat.div_le_div_right (by omega)
        have toLeft : ¬ lo ≤ G.site m.destination := fun h => exit.1 (eq ▸ ⟨h, nonincrease.trans_lt hins.2⟩)
        exact eq ▸ lt_of_not_ge toLeft
      · have same := congrArg (· / 3) (G.candidate_shape hk).2.1
        exact (outside same).elim
    by_cases hinside : G.site endpt ∈ area
    · obtain ⟨tail,last,spine,stop⟩ := spine_to_end endpt hinside false
      have tailSources : ∀ m ∈ tail, G.site m.source < lo := by
        intro m hm
        exact (Nat.div_le_div_right (spine.west_sources m hm)).trans_lt left
      have costTogether (s : ℕ) : G.cost s (path ++ tail) ≤ β + 3 := by
        rw [cost_append]
        by_cases hsite : s < lo
        · have hz := cost_zero G path s (fun m hm ne => hsite.not_ge (ne ▸ (walk.sources m hm).1))
          rw [hz, zero_add]
          exact (spine.west_cost s).trans (Nat.le_add_left _ _)
        · have hz := cost_zero G tail s (fun m hm ne => hsite (ne ▸ tailSources m hm))
          rw [hz, add_zero]
          exact length s
      have pathMerged : G.WestTest area (β + 3) u (path ++ tail) :=
        ⟨u,last,[],path ++ tail,rfl,.stop u,lifted.append spine.walk,stop,costTogether⟩
      obtain ⟨g,hg,hB⟩ := coversMerged _ pathMerged
      rw [charges_append] at hg
      rcases List.mem_append.mp hg with hg | hg
      · exact clean g hg hB
      · obtain ⟨m,hm,hc⟩ := List.mem_filterMap.mp hg
        have hwest : G.shore false g := (spine.west_moves m hm) ▸ charge_shore hc
        exact (westmost g hB hwest).not_gt ((G.charge_site hc).symm ▸ tailSources m hm)
    · have pathMerged : G.WestTest area (β + 3) u path :=
        ⟨u,endpt,[],path,rfl,.stop u,lifted,Or.inr ⟨hinside,exit.2⟩,length⟩
      obtain ⟨g,hg,hB⟩ := coversMerged path pathMerged
      exact clean g hg hB

/-- Appendix A.3. At a charge on a short test prefix missing `B`, redirection
transfers the larger-budget covering property to the charged key. -/
theorem coverage_after_charge {short continuation : ℕ} {B : Finset V} {pre rest : List (Step V)}
    {move : Step V} {g : V} (hp : G.WestTest area short u (pre ++ move :: rest))
    (hc : G.charge live move = some g)
    (clean : ∀ k ∈ G.charges live (pre ++ [move]), k ∉ B)
    (coversRoot : G.covers area live (short + (continuation + 3)) u B) :
    G.covers area live continuation g B := by
  intro tail ht
  obtain ⟨path, htest, he⟩ := splice_at_charge hp hc ht
  obtain ⟨y, hy, hB⟩ := coversRoot path htest
  rw [he] at hy
  exact ⟨y, (List.mem_append.mp hy).resolve_left (fun hm => clean y hm hB), hB⟩


/-- Appendix A.3. On a short witness for a necessary key, `pre` misses
the cut and `move` first charges the key. In the pair argument, `seen` lists
the charges through this move. -/
structure Necessity (G : Board V slots) (area : Set ℕ) (live : V → Prop)
    (base escape : ℕ) (start : V) (B : Finset V) (key : V) where
  pre : List (Step V)
  move : Step V
  tail : List (Step V)
  path : G.WestTest area (cutBudget base escape (B.card - 1)) start (pre ++ move :: tail)
  charge : G.charge live move = some key
  misses : ∀ k ∈ G.charges live pre, k ∉ B

/-- Appendix A.3, comparing two cuts. Inclusion minimality with the budgets of A.2 yields a
short witness for each key, with a full appendable budget left after the
first charge to the key. -/
theorem necessity_exists {base escape : ℕ} {B : Finset V} {key : V}
    (min : G.minimalCut area live base escape u B) (hm : key ∈ B) :
    Nonempty (G.Necessity area live base escape u B key) := by
  have fail := min.2 _ (Finset.erase_ssubset hm)
  have short : ∃ path, G.WestTest area (cutBudget base escape (B.card - 1)) u path ∧
      ∀ g ∈ G.charges live path, g ∉ B.erase key := by
    rw [Finset.card_erase_of_mem hm] at fail
    by_contra! all
    exact fail (fun path hp => all path hp)
  obtain ⟨path,hp,hmiss⟩ := short
  obtain ⟨g,hg,hgB⟩ := min.1 path (hp.more (cutBudget_mono (Nat.sub_le ..)))
  have he : g = key := by
    by_contra ne
    exact hmiss g hg (Finset.mem_erase.mpr ⟨ne,hgB⟩)
  subst g
  obtain ⟨pre,m,rest,g,eq,hc,hg,_,before⟩ := first_eligible {key} ∅
    (show ∃ g ∈ G.charges live path, g ∈ ({key} : Finset V) ∧ G.site g ∉ (∅ : Finset ℕ) from
      ⟨key,hg,Finset.mem_singleton_self _,Finset.notMem_empty _⟩)
  have he : g = key := Finset.mem_singleton.mp hg
  subst g
  refine ⟨⟨pre,m,rest,eq ▸ hp,hc,?_⟩⟩
  intro k hk hB
  by_cases he : k = key
  · exact Finset.notMem_empty _ (before k hk (Finset.mem_singleton.mpr he))
  · have hp : k ∈ G.charges live path := by
      rw [eq, charges_append]
      exact List.mem_append_left _ hk
    exact hmiss k hp (Finset.mem_erase.mpr ⟨he,hB⟩)

namespace Necessity

variable {base escape : ℕ} {B : Finset V} {key : V}
  (witness : G.Necessity area live base escape u B key)

/-- Charges through and including the necessary key, in order. -/
def seen : List V := G.charges live (witness.pre ++ [witness.move])

private theorem seen_eq : witness.seen = G.charges live witness.pre ++ [key] := by
  rw [seen, charges_append]
  congr 1
  simp [charges, witness.charge]

private theorem enough (hm : key ∈ B) :
    cutBudget base escape (B.card - 1) + (escape + 3) = cutBudget base escape B.card := by
  have cardPositive : 0 < B.card := Finset.card_pos.mpr ⟨key,hm⟩
  have cardEq : B.card - 1 + 1 = B.card := by omega
  nth_rw 2 [← cardEq]
  simp [cutBudget, Nat.succ_mul, Nat.add_assoc]

/-- A witness prefix missing a cut of the same size transfers coverage to
its necessary key. -/
theorem miss_transfer {D : Finset V} (hm : key ∈ B) (same : D.card = B.card)
    (cover : G.covers area live (cutBudget base escape D.card) u D)
    (missing : ∀ y ∈ witness.seen, y ∉ D) : G.covers area live escape key D := by
  apply coverage_after_charge witness.path witness.charge missing
  rwa [enough hm, ← same]

/-- A hit on a disjoint cut occurs before the first necessary-key charge.
Redirecting to the hit transfers the witness cut's coverage there. -/
theorem hit_transfer {D : Finset V} (hm : key ∈ B) (disjoint : Disjoint B D)
    (cover : G.covers area live (cutBudget base escape B.card) u B) {y : V}
    (hit : y ∈ witness.seen) (hy : y ∈ D) : G.covers area live escape y B := by
  rw [witness.seen_eq] at hit
  have hpre : y ∈ G.charges live witness.pre := (List.mem_append.mp hit).resolve_right (fun h =>
    Finset.disjoint_left.mp disjoint ((List.mem_singleton.mp h).symm ▸ hm) hy)
  obtain ⟨move,hmove,hc⟩ := List.mem_filterMap.mp hpre
  obtain ⟨pre, rest, eq⟩ := List.mem_iff_append.mp hmove
  have hpath : G.WestTest area (cutBudget base escape (B.card - 1)) u
      (pre ++ move :: (rest ++ witness.move :: witness.tail)) := by
    simpa only [eq, List.append_assoc, List.cons_append] using witness.path
  apply coverage_after_charge hpath hc
  · intro g hg
    apply witness.misses
    rw [eq, show pre ++ move :: rest = (pre ++ [move]) ++ rest by simp, charges_append]
    exact List.mem_append_left _ hg
  · rwa [enough hm]

end Necessity

end HirschJournal.Marking.Board
