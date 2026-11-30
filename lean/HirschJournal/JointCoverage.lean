import HirschJournal.TerminalSwitch

/-!
# Appendix A.3. Old west coverage and an east-spine hit

A passing cut missing the east spine can only interfere after following
that spine to a thinned key and taking its screened escape. The cut must
then supply a different key at the same site, leaving one extra rank pin.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} [Fintype V] {slots : ℕ} {G : Board V slots} {area : Set ℕ}
  {live : V → Prop} {State : G.Pin → Type} [∀ i, Fintype (State i)] (law : Pins G.Pin State)

omit [Fintype V] in
private theorem east_hit_same_site {start g h : V}
    (hg : G.eastHit area live start {g}) (hh : G.eastHit area live start {h})
    (eq : G.site g = G.site h) : g = h := by
  obtain ⟨p,u,hp,g',hcharge,hkey⟩ := hg
  obtain ⟨q,v,hq,h',hcharge',hkey'⟩ := hh
  have e := Finset.mem_singleton.mp hkey
  have e' := Finset.mem_singleton.mp hkey'
  subst g' h'
  obtain ⟨gr,gi,gs⟩ := hp.east_charge hcharge
  obtain ⟨hr,hi,hs⟩ := hq.east_charge hcharge'
  have layerEq : G.layer g = G.layer h := by
    change G.layer g / 3 = G.layer h / 3 at eq
    simp [shore] at gs hs
    have ng := Nat.div_add_mod (G.layer g) 3
    have nh := Nat.div_add_mod (G.layer h) 3
    rw [eq, gs] at ng
    rw [hs] at nh
    exact ng.symm.trans nh
  exact (gr.suffix hr layerEq.le).eq_of_layer layerEq

omit [Fintype V] in
private theorem extra_at_same_site {start g : V} {base : ℕ} {B : Finset V}
    (hit : G.eastHit area live start {g}) (missing : ¬G.eastHit area live start B)
    (cover : G.covers area live base start B)
    (escape : ∃ p, G.WestTest area base g p ∧ ∀ k ∈ G.charges live p, k ∈ B → G.site k = G.site g) :
    g ∉ B ∧ G.site g ∈ B.image G.site := by
  obtain ⟨p,z,hp,y,hy,hyG⟩ := hit
  have eq : y = g := Finset.mem_singleton.mp hyG
  subst y
  have hnot : g ∉ B := fun hB => missing ⟨p,z,hp,g,hy,hB⟩
  obtain ⟨front,hfront⟩ := (hp.east_charge hy).1.spine
  have hc := covers_at_east_suffix hfront (fun k hk hB => missing ⟨front,g,hfront,k,hk,hB⟩) cover
  obtain ⟨tail,ht,hSame⟩ := escape
  obtain ⟨k,hk,hB⟩ := hc tail ht
  exact ⟨hnot,Finset.mem_image.mpr ⟨k,hB,hSame k hk hB⟩⟩

/-- Appendix A.3, equation `journal-both`. The joint event costs the
extraction error, the mass of cuts hit by both spines, and one rank pin
for each of at most `K` sites in each remaining extracted cut. -/
theorem joint_coverage_bound {start : V} {base long K : ℕ}
    (family : Finset (Finset V)) (pass thin : Pins.Draw State → Finset V)
    (among : ∀ x, thin x ⊆ pass x)
    (raw : ∀ x g, g ∈ pass x → law.succeeds (.inl g) (x (.inl g)) ∧
      law.succeeds (.inr (G.siteName g)) (x (.inr (G.siteName g))))
    (cover : ∀ B ∈ family, B.card ≤ K ∧ G.covers area live base start B)
    (escape : ∀ x g, g ∈ pass x → ∃ path, G.WestTest area base g path ∧
      ∀ k ∈ G.charges live path, k ∈ pass x → G.site k = G.site g)
    {p E R M : ℝ} (pn : 0 ≤ p)
    (rate : ∀ x g, g ∈ thin x → law.odds (.inl g) ≤ p)
    (mass : ∑ B ∈ family, law.weight (cutPins G.siteName B) ≤ M)
    (rare : ∑ B ∈ family.filter (G.eastHit area live start), law.weight (cutPins G.siteName B) ≤ R)
    (extract : law.prob (fun x => G.covers area live long start (thin x) ∧
      ¬∃ B ∈ family, B ⊆ thin x) ≤ E) :
    law.prob (fun x => G.covers area live long start (thin x) ∧ G.eastHit area live start (thin x)) ≤ E+R+K*p*M := by
  let bad := fun x => G.covers area live long start (thin x) ∧ ¬∃ B ∈ family, B ⊆ thin x
  let straddles := family.filter (G.eastHit area live start)
  let both := fun x => ∃ B ∈ straddles, law.present (cutPins G.siteName B) x
  let possible := fun B : Finset V => Finset.univ.filter fun g => g ∉ B ∧ G.eastHit area live start {g} ∧
    G.site g ∈ B.image G.site ∧ law.odds (.inl g) ≤ p
  let e := fun B x => law.present (cutPins G.siteName B) x ∧ ∃ g ∈ possible B, law.succeeds (.inl g) (x (.inl g))
  let leftover := fun x => ∃ B ∈ family, e B x
  have bothBound : law.prob both ≤ R := by
    apply (law.prob_union straddles (fun B => law.present (cutPins G.siteName B))).trans
    simp only [law.prob_present]
    exact rare
  have possibleCount (B : Finset V) (hB : B ∈ family) : (possible B).card ≤ K := by
    have keyInjective : Set.InjOn G.site ↑(possible B) := by
      intro g hg h hh eq
      exact east_hit_same_site (Finset.mem_filter.mp hg).2.2.1 (Finset.mem_filter.mp hh).2.2.1 eq
    have size := Finset.card_image_iff.mpr keyInjective
    have sub : (possible B).image G.site ⊆ B.image G.site := by
      intro y hy
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hg).2.2.2.1
    rw [← size]
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (cover B hB).1)
  have each (B : Finset V) (hB : B ∈ family) : law.prob (e B) ≤ K * p * law.weight (cutPins G.siteName B) := by
    let E₀ := fun g x => law.present (cutPins G.siteName B) x ∧ law.succeeds (.inl g) (x (.inl g))
    have he : law.prob (e B) ≤ ∑ g ∈ possible B, law.prob (E₀ g) := by
      apply le_trans _ (law.prob_union (possible B) E₀)
      apply law.prob_mono
      rintro x ⟨first,g,hg,last⟩
      exact ⟨g,hg,first,last⟩
    have independentCost (g : V) (hg : g ∈ possible B) : law.prob (E₀ g) ≤ p * law.weight (cutPins G.siteName B) := by
      let i : G.Pin := .inl g
      have hi : i ∉ cutPins G.siteName B := fun h => (Finset.mem_filter.mp hg).2.1 ((rankPin_mem _ _ _).mp h)
      have hh : (fun x => law.succeeds (.inl g) (x (.inl g))) = law.present {i} := by
        funext x
        apply propext
        simp [Pins.present,i]
      unfold E₀
      have joint := law.prob_both (cutPins G.siteName B) {i}
      rw [← hh] at joint
      rw [joint,Finset.union_comm,Finset.singleton_union, Pins.weight,Finset.prod_insert hi]
      exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hg).2.2.2.2 (law.weight_positive _).le
    apply he.trans
    apply (Finset.sum_le_sum independentCost).trans
    rw [Finset.sum_const,nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (possibleCount B hB))
      (mul_nonneg pn (law.weight_positive _).le)
  have leftoverBound : law.prob leftover ≤ K*p*M := by
    apply ((law.prob_union family e).trans (Finset.sum_le_sum each)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left mass (mul_nonneg (by positivity) pn)
  have o : law.prob (fun x => (bad x ∨ both x) ∨ leftover x) ≤ E+R+K*p*M :=
    (law.prob_or _ _).trans (add_le_add ((law.prob_or bad both).trans (add_le_add extract bothBound)) leftoverBound)
  apply le_trans _ o
  apply law.prob_mono
  intro x h
  by_cases hExtract : ∃ B ∈ family, B ⊆ thin x
  · obtain ⟨B,hB,hThin⟩ := hExtract
    have hpass : passes pass B x := hThin.trans (among x)
    have hPinned := passing_pins raw hpass
    by_cases hit : G.eastHit area live start B
    · exact Or.inl (Or.inr ⟨B,Finset.mem_filter.mpr ⟨hB,hit⟩,hPinned⟩)
    · obtain ⟨path,last,spine,g,hg,gThin⟩ := h.2
      have singleton : G.eastHit area live start {g} := ⟨path,last,spine,g,hg,Finset.mem_singleton_self _⟩
      obtain ⟨tail,hTail,hSame⟩ := escape x g (among x gThin)
      obtain ⟨outside,sameSite⟩ := extra_at_same_site singleton hit (cover B hB).2
        ⟨tail,hTail,fun k hk hB => hSame k hk (hpass hB)⟩
      exact Or.inr ⟨B,hB,hPinned,g,Finset.mem_filter.mpr ⟨Finset.mem_univ _, outside,singleton,sameSite,rate x g gThin⟩,
        (raw x g (among x gThin)).1⟩
  · exact Or.inl (Or.inl ⟨h.1,hExtract⟩)

end HirschJournal.Marking.Board
