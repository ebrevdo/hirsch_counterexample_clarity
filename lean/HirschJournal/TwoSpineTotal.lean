import HirschJournal.TwoSpineLaw

/-!
# Appendix A.3. Total mass of the two-spine cuts

Choose the westernmost west-shore key of each cut. The starting child is
handled at the fixed start. A different child is strictly to its west,
and each combination of a western child and a cut size is bounded by the
corresponding ordered-pair estimate.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} [Fintype V] {slots : ℕ} {G : Board V slots} {area : Set ℕ}
  {live : V → Prop} {State : G.Pin → Type} [∀ i, Fintype (State i)] (law : Pins G.Pin State)

private theorem west_key {start : V} {B : Finset V} {e : ℕ} (hi : G.site start ∈ area) (he : 3 ≤ e)
    (cov : G.covers area live e start B) :
    ∃ g ∈ B, G.shore false g ∧ G.site g ≤ G.site start := by
  obtain ⟨path,last,spine,ends⟩ := spine_to_end start hi false
  have tested : G.WestTest area e start path :=
    ⟨start,last,[],path,rfl,.stop _,spine.walk,ends,fun s => (spine.west_cost s).trans he⟩
  obtain ⟨g,hg,hB⟩ := cov path tested
  obtain ⟨m,hm,hc⟩ := List.mem_filterMap.mp hg
  exact ⟨g,hB,(spine.west_moves m hm) ▸ charge_shore hc,
    (G.charge_site hc).symm ▸ Nat.div_le_div_right (spine.west_sources m hm)⟩

omit [Fintype V] in
private theorem key_in_area {base escape : ℕ} {start : V} {B : Finset V}
    (min : G.minimalCut area live base escape start B) {g : V} (hg : g ∈ B) : G.site g ∈ area := by
  obtain ⟨w⟩ := necessity_exists min hg
  obtain ⟨_,hp,_⟩ := w.path.walk
  apply hp.charge_inside
  exact List.mem_filterMap.mpr ⟨w.move,List.mem_append_right _ (List.mem_cons_self ..),w.charge⟩

/-- Appendix A.3. The total mass is bounded by a starting-child term of
order `t`, and at most `aK` western groups. For `ε = a⁻²` this has the
manuscript's order `t + a(p + U/a²)`. -/
theorem two_spine_weight {a β base K : ℕ} {start : V}
    (startInside : G.site start ∈ area) (baseBound : β + 3 ≤ base)
    (lo hi : Fin a → ℕ) (idx : V → Fin a)
    (siteIdx : ∀ g, G.site g ∈ area → G.site g ∈ Set.Ico (lo (idx g)) (hi (idx g)))
    (childrenInside : ∀ j : Fin a, Set.Ico (lo j) (hi j) ⊆ area)
    (childrenOrder : ∀ i j : Fin a, i < j → hi i ≤ lo j)
    (family : Finset (Finset V)) (pass old : Pins.Draw State → Finset V)
    (size : ∀ B ∈ family, B.card ≤ K) (min : ∀ B ∈ family, G.minimalCut area live base (β + 3) start B)
    (possible : ∀ B ∈ family, ∃ x, passes pass B x)
    (straddles : ∀ B ∈ family, G.eastHit area live start B)
    (oldOpen : ∀ x, pass x ⊆ old x)
    (raw : ∀ x g, g ∈ pass x → law.succeeds (.inl g) (x (.inl g)) ∧
      law.succeeds (.inr (G.siteName g)) (x (.inr (G.siteName g))))
    (joint : ∀ B, B.card ≤ K → (∃ x, passes pass B x) → law.weight (cutPins G.siteName B) / 2 ≤ law.prob (passes pass B))
    {ε p t U : ℝ} (εnon : 0 ≤ ε) (pnon : 0 ≤ p) (tnon : 0 ≤ t) (Unon : 0 ≤ U)
    (rankRate : ∀ g : V, law.odds (.inl g) ≤ p)
    (hExt : ∀ T : Finset G.Pin, T.Nonempty →
      (∑ B ∈ family.filter (fun B => T ⊂ cutPins G.siteName B), law.weight (cutPins G.siteName B)) ≤ ε * law.weight T)
    (tSmall : t ≤ 1 / 4) (uSmall : U ≤ 1 / 4)
    (childCover : ∀ j g, G.site g ∈ Set.Ico (lo j) (hi j) →
      law.prob (fun x => G.covers (Set.Ico (lo j) (hi j)) live β g (old x)) ≤ t)
    (mergedCover : ∀ g, G.site g ∈ area → law.prob (fun x => G.covers area live (β + 3) g (old x)) ≤ U) :
    let const := 16 * ((2 : ℝ) ^ (2*K) - 1)
    (∑ B ∈ family, law.weight (cutPins G.siteName B)) ≤ const*(1+ε)*t + (a:ℝ)*K *
      (K*((1+ε)*p) + 2*(const*ε*t) + 2*K*(const*ε*U)) := by
  intro const
  let weight := fun B => law.weight (cutPins G.siteName B)
  have non (B : Finset V) : 0 ≤ weight B := (law.weight_positive _).le
  have constNon : 0 ≤ const := mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  have epsExt {F : Finset (Finset V)} (sub : F ⊆ family) (T : Finset G.Pin) (hT : T.Nonempty) :
      (∑ B ∈ F.filter (fun B => T ⊂ cutPins G.siteName B), weight B) ≤ ε * law.weight T := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun B _ _ => non B)) (hExt T hT)
    intro B hB
    obtain ⟨hh,hB⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨sub hh,hB⟩
  have chooseWest (B : Finset V) (hB : B ∈ family) :
      ∃ g ∈ B, G.site g ≤ G.site start ∧ ∀ k ∈ B, G.shore false k → G.site g ≤ G.site k := by
    have hcover := (min B hB).1
    obtain ⟨g,hg,hs,hwest⟩ := west_key startInside
      ((Nat.le_add_left _ _).trans (baseBound.trans (Nat.le_add_right _ _))) hcover
    let west := B.filter (G.shore false)
    obtain ⟨z,hz,hm⟩ := west.exists_min_image G.site ⟨g,Finset.mem_filter.mpr ⟨hg,hs⟩⟩
    exact ⟨z,(Finset.mem_filter.mp hz).1,(hm _ (Finset.mem_filter.mpr ⟨hg,hs⟩)).trans hwest,
      fun k hk hs => hm _ (Finset.mem_filter.mpr ⟨hk,hs⟩)⟩
  let westKey := fun B : Finset V => if h : B ∈ family then (chooseWest B h).choose else start
  have west (B : Finset V) (hB : B ∈ family) : westKey B ∈ B ∧ G.site (westKey B) ≤ G.site start ∧
      ∀ k ∈ B, G.shore false k → G.site (westKey B) ≤ G.site k := by
    simpa only [westKey,dite_eq_left hB] using (chooseWest B hB).choose_spec
  let home := idx start
  let Fhome := family.filter (fun B => idx (westKey B) = home)
  let classes := (Finset.univ : Finset (Fin a × Fin K))
  let bucket := fun tag : Fin a × Fin K => family.filter (fun B => tag.1 < home ∧ idx (westKey B) = tag.1 ∧ B.card = tag.2.val+1)
  have groupCover (B : Finset V) (hb : B ∈ family) : B ∈ Fhome ∨ ∃ j ∈ classes, B ∈ bucket j := by
    let j := idx (westKey B)
    have located := siteIdx (westKey B) (key_in_area (min B hb) (west B hb).1)
    have homeLocated := siteIdx start startInside
    have not_above : j ≤ home := by
      apply le_of_not_gt
      intro h
      exact (homeLocated.2).not_ge ((childrenOrder _ _ h).trans (located.1.trans (west B hb).2.1))
    rcases not_above.eq_or_lt with eq | lt
    · exact Or.inl (Finset.mem_filter.mpr ⟨hb,eq⟩)
    · have positive : 0 < B.card := Finset.card_pos.mpr ⟨westKey B,(west B hb).1⟩
      let k : Fin K := ⟨B.card-1,Nat.lt_of_lt_of_le (Nat.sub_lt positive (by norm_num)) (size B hb)⟩
      have eq : B.card = k.val+1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr positive.ne')).symm
      exact Or.inr ⟨(j,k),Finset.mem_univ _,Finset.mem_filter.mpr ⟨hb,lt,rfl,eq⟩⟩
  have homeMass : ∑ B ∈ Fhome, weight B ≤ const*(1+ε)*t := by
    let I := Set.Ico (lo home) (hi home)
    let subcut := fun B : Finset V => B.filter (fun g => G.site g ∈ I)
    let E := fun x => G.covers I live β start (old x)
    have startHome : G.site start ∈ I := siteIdx start startInside
    have hsub : ∀ B ∈ Fhome, subcut B ⊆ B := fun B _ => Finset.filter_subset ..
    have cover (B : Finset V) (hB : B ∈ Fhome) : G.covers I live β start (subcut B) := by
      obtain ⟨hm,hh⟩ := Finset.mem_filter.mp hB
      have chosenInHome : G.site (westKey B) ∈ I := by
        change G.site (westKey B) ∈ Set.Ico (lo home) (hi home)
        rw [← hh]
        exact siteIdx _ (key_in_area (min B hm) (west B hm).1)
      have coverMerged : G.covers area live (β+3) start B := by
        intro path hp
        apply (min B hm).1 path
        exact hp.more (baseBound.trans (Nat.le_add_right _ _))
      intro path hp
      obtain ⟨g,hg,hgB⟩ := child_restriction (childrenInside home) startHome
        (fun k hk sh => chosenInHome.1.trans ((west B hm).2.2 k hk sh)) coverMerged path hp
      simp only [Finset.mem_filter] at hgB
      exact ⟨g,hg,Finset.mem_filter.mpr hgB⟩
    have conditional (B : Finset V) (hB : B ∈ Fhome) : 1/2 ≤ law.given E (cutPins G.siteName (subcut B)) := by
      obtain ⟨x,hx⟩ := possible B (Finset.mem_filter.mp hB).1
      have count := (Finset.card_le_card (hsub B hB)).trans (size B (Finset.mem_filter.mp hB).1)
      apply given_cover law pass (joint _ count ⟨x,(hsub B hB).trans hx⟩) raw
      intro y hyes path hp
      obtain ⟨g,hg,hcut⟩ := cover B hB path hp
      exact ⟨g,hg,oldOpen y (hyes hcut)⟩
    have hsize (B : Finset V) (hB : B ∈ Fhome) : (cutPins G.siteName (subcut B)).card ≤ 2*K :=
      (cutPins_card ..).trans (Nat.mul_le_mul_left _ ((Finset.card_le_card (hsub B hB)).trans (size B (Finset.mem_filter.mp hB).1)))
    have spread := law.assignment_spread Fhome (cutPins G.siteName) (cutPins G.siteName ∘ subcut)
      (cutPins_injective G.siteName).injOn (fun B hb => cutPins_subset G.siteName (hsub B hb))
      (epsExt (Finset.filter_subset ..))
    have he := childCover home start startHome
    have hh := law.fixed_key_mass Fhome (cutPins G.siteName) (cutPins G.siteName ∘ subcut)
      hsize (by linarith) spread E (he.trans tSmall) conditional
    exact hh.trans (mul_le_mul_of_nonneg_left he (mul_nonneg constNon (by linarith)))
  let groupCap := K*((1+ε)*p) + 2*(const*ε*t) + 2*K*(const*ε*U)
  have groupNon : 0 ≤ groupCap := by dsimp [groupCap]; positivity
  have groupMass (tag : Fin a × Fin K) : ∑ B ∈ bucket tag, weight B ≤ groupCap := by
    by_cases lt : tag.1 < home
    · let sub : bucket tag ⊆ family := Finset.filter_subset ..
      apply western_group_law law pass old (childrenInside tag.1)
        ((childrenOrder _ _ lt).trans (siteIdx start startInside).1) (bucket tag) westKey
        (fun B hB => (Finset.mem_filter.mp hB).2.2.2) (Nat.succ_le_of_lt tag.2.isLt)
        (fun B hB => min B (sub hB)) (fun B hB => possible B (sub hB)) (fun B hB => straddles B (sub hB))
      · intro B hB
        have index := (Finset.mem_filter.mp hB).2.2.1
        exact ⟨(west B (sub hB)).1,index ▸ siteIdx _ (key_in_area (min B (sub hB)) (west B (sub hB)).1)⟩
      · intro B hB g hg hshore
        have index := (Finset.mem_filter.mp hB).2.2.1
        have child : G.site (westKey B) ∈ Set.Ico (lo tag.1) (hi tag.1) :=
          index ▸ siteIdx _ (key_in_area (min B (sub hB)) (west B (sub hB)).1)
        exact child.1.trans ((west B (sub hB)).2.2 g hg hshore)
      · exact oldOpen
      · exact raw
      · exact joint
      · exact εnon
      · exact pnon
      · exact tnon
      · exact Unon
      · exact rankRate
      · exact epsExt sub
      · exact tSmall
      · exact uSmall
      · exact childCover tag.1
      · exact mergedCover
    · have empty : bucket tag = ∅ := by ext; simp [bucket,lt]
      simpa [empty] using groupNon
  have partition : (∑ B ∈ family, weight B) ≤ (∑ B ∈ Fhome, weight B) +
      ∑ tag ∈ classes, ∑ B ∈ bucket tag, weight B := by
    have inner (tag : Fin a × Fin K) : ∑ B ∈ bucket tag, weight B =
        ∑ B ∈ family, if B ∈ bucket tag then weight B else 0 := by
      rw [← Finset.sum_filter]
      have eq : family.filter (· ∈ bucket tag) = bucket tag := Finset.filter_mem_eq_of_subset (Finset.filter_subset ..)
      rw [eq]
    have outer : ∑ B ∈ Fhome, weight B = ∑ B ∈ family, if B ∈ Fhome then weight B else 0 := by
      rw [← Finset.sum_filter,Finset.filter_mem_eq_of_subset (Finset.filter_subset ..)]
    simp only [inner,outer]
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro B hB
    have nonnegative (tag : Fin a × Fin K) : 0 ≤ if B ∈ bucket tag then weight B else 0 := by
      split
      · exact non B
      · exact le_rfl
    rcases groupCover B hB with hm | ⟨tag,htag,hgroup⟩
    · rw [ite_eq_left hm]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun g _ => nonnegative g)
    · have hh := Finset.single_le_sum (f := fun tag => if B ∈ bucket tag then weight B else 0)
        (fun g _ => nonnegative g) htag
      rw [ite_eq_left hgroup] at hh
      exact hh.trans (le_add_of_nonneg_left (by split; exact non B; exact le_rfl))
  apply partition.trans
  apply add_le_add homeMass
  apply (Finset.sum_le_sum fun tag _ => groupMass tag).trans_eq
  simp only [classes, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rfl

end HirschJournal.Marking.Board
