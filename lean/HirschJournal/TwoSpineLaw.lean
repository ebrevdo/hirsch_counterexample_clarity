import HirschJournal.CutSearch
import HirschJournal.TwoSpineGeometry

/-!
# Appendix A.3. Fixed-key estimates for the western size classes

Intersecting pairs use the rank pin of a shared key. In the missed-prefix
case the child restriction omits the east-spine hit, which lies outside
the child. In the disjoint-hit case the earliest key is erased. Both
proper subsets give the strict-extension saving from Appendix A.2.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} [Fintype V] {slots : ℕ} {G : Board V slots} {area : Set ℕ}
  {live : V → Prop} {State : G.Pin → Type} [∀ i, Fintype (State i)] (law : Pins G.Pin State)

/-- The east spine charges a member of the cut, without merely passing
through it. -/
def eastHit (G : Board V slots) (area : Set ℕ) (live : V → Prop) (start : V) (B : Finset V) : Prop :=
  ∃ path last, G.Spine area true start path last ∧ ∃ g ∈ G.charges live path, g ∈ B

omit [Fintype V] in
private theorem east_sources {path : List (Step V)} {start last : V}
    (h : G.Spine area true start path last) (m : Step V) (hm : m ∈ path) :
    G.layer start ≤ G.layer m.source := by
  induction h with
  | stop => simp at hm
  | @next first tail last hi hd he ht ih =>
    rcases List.mem_cons.mp hm with hm | hm
    · exact hm ▸ le_rfl
    · have step : G.layer first.source ≤ G.layer first.destination := by
        rw [G.east he]
        exact Nat.le_succ _
      exact step.trans (ih hm)

omit [Fintype V] in
private theorem east_charge_site {path : List (Step V)} {start last g : V}
    (h : G.Spine area true start path last) (hg : g ∈ G.charges live path) :
    G.site start ≤ G.site g := by
  obtain ⟨m, hm, hc⟩ := List.mem_filterMap.mp hg
  exact (G.charge_site hc).symm ▸ Nat.div_le_div_right (east_sources h m hm)

omit [Fintype V] in
private theorem charge_necessity_inside {base escape : ℕ} {start : V} {B : Finset V}
    (minimum : G.minimalCut area live base escape start B) {g : V} (hg : g ∈ B) : G.site g ∈ area := by
  obtain ⟨w⟩ := necessity_exists minimum hg
  obtain ⟨_,hp,_⟩ := w.path.walk
  apply hp.charge_inside
  exact List.mem_filterMap.mpr ⟨w.move,List.mem_append_right _ (List.mem_cons_self ..), w.charge⟩

variable (pass old : Pins.Draw State → Finset V)

theorem given_cover {E : Pins.Draw State → Prop} {B : Finset V}
    (lower : law.weight (cutPins G.siteName B) / 2 ≤ law.prob (passes pass B))
    (raw : ∀ x g, g ∈ pass x → law.succeeds (.inl g) (x (.inl g)) ∧
      law.succeeds (.inr (G.siteName g)) (x (.inr (G.siteName g))))
    (forces : ∀ x, passes pass B x → E x) : 1 / 2 ≤ law.given E (cutPins G.siteName B) := by
  unfold Pins.given
  apply (le_div_iff₀ (law.weight_positive _)).mpr
  calc
    _ = law.weight (cutPins G.siteName B) / 2 := by ring
    _ ≤ _ := lower.trans (law.prob_mono fun x hx => ⟨forces _ hx, passing_pins raw hx⟩)

/-- Appendix A.3. The bound in one strictly western child and one size class.
Only the common parameters of Appendix A.2 and the child and merged
coverage bounds enter the right-hand side. -/
theorem western_group_law {start : V} {lo hi β base j K : ℕ}
    (childInside : Set.Ico lo hi ⊆ area) (left : hi ≤ G.site start)
    (family : Finset (Finset V)) (westKey : Finset V → V)
    (sameSize : ∀ B ∈ family, B.card = j) (size : j ≤ K)
    (min : ∀ B ∈ family, G.minimalCut area live base (β + 3) start B)
    (possible : ∀ B ∈ family, ∃ x, passes pass B x)
    (straddles : ∀ B ∈ family, G.eastHit area live start B)
    (west : ∀ B ∈ family, westKey B ∈ B ∧ G.site (westKey B) ∈ Set.Ico lo hi)
    (westmost : ∀ B ∈ family, ∀ g ∈ B, G.shore false g → lo ≤ G.site g)
    (opens : ∀ x, pass x ⊆ old x)
    (raw : ∀ x g, g ∈ pass x → law.succeeds (.inl g) (x (.inl g)) ∧
      law.succeeds (.inr (G.siteName g)) (x (.inr (G.siteName g))))
    (joint : ∀ B, B.card ≤ K → (∃ x, passes pass B x) → law.weight (cutPins G.siteName B) / 2 ≤ law.prob (passes pass B))
    {ε p t U : ℝ} (epsNonnegative : 0 ≤ ε) (pNonnegative : 0 ≤ p) (tNonnegative : 0 ≤ t) (uNonnegative : 0 ≤ U)
    (rankRate : ∀ g : V, law.odds (.inl g) ≤ p)
    (hExt : ∀ T : Finset G.Pin, T.Nonempty →
      (∑ B ∈ family.filter (fun B => T ⊂ cutPins G.siteName B), law.weight (cutPins G.siteName B)) ≤ ε * law.weight T)
    (tSmall : t ≤ 1 / 4) (uSmall : U ≤ 1 / 4)
    (childCover : ∀ g, G.site g ∈ Set.Ico lo hi →
      law.prob (fun x => G.covers (Set.Ico lo hi) live β g (old x)) ≤ t)
    (mergedCover : ∀ g, G.site g ∈ area → law.prob (fun x => G.covers area live (β + 3) g (old x)) ≤ U) :
    let penalty := 16 * ((2 : ℝ) ^ (2*K) - 1) * ε
    (∑ B ∈ family, law.weight (cutPins G.siteName B)) ≤ K * ((1+ε)*p) + 2 * (penalty*t) + 2 * K * (penalty*U) := by
  intro penalty
  let weight := fun B => law.weight (cutPins G.siteName B)
  have penaltyNonnegative : 0 ≤ penalty := by
    dsimp [penalty]
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))) epsNonnegative
  have shrink {F : Finset (Finset V)} (sub : F ⊆ family) (assign : Finset V → Finset V)
      (proper : ∀ B ∈ F, assign B ⊂ B) (E : Pins.Draw State → Prop) (μ : ℝ)
      (hμ : law.prob E ≤ μ) (small : μ ≤ 1 / 4)
      (force : ∀ B ∈ F, ∀ x, passes pass (assign B) x → E x) :
      (∑ B ∈ F, weight B) ≤ penalty * μ := by
    have hx : ∀ P : Finset G.Pin, P.Nonempty →
        (∑ B ∈ F.filter (fun B => P ⊂ cutPins G.siteName B), law.weight (cutPins G.siteName B)) ≤ ε * law.weight P := by
      intro P hp
      apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun B _ _ => (law.weight_positive _).le)) (hExt P hp)
      intro B hB
      have ⟨mem,hB⟩ := Finset.mem_filter.mp hB
      exact Finset.mem_filter.mpr ⟨sub mem,hB⟩
    have hconditional (B : Finset V) (hB : B ∈ F) : 1 / 2 ≤ law.given E (cutPins G.siteName (assign B)) := by
      obtain ⟨x, px⟩ := possible B (sub hB)
      have count := (Finset.card_le_card (proper B hB).subset).trans ((sameSize B (sub hB)).le.trans size)
      exact given_cover law pass (joint _ count ⟨x,(proper B hB).subset.trans px⟩) raw (force B hB)
    have hmass := mass_of_proper_assignments law G.siteName F assign epsNonnegative
      (fun B hB => (sameSize B (sub hB)).le.trans size) proper hx E (hμ.trans small) hconditional
    exact hmass.trans (mul_le_mul_of_nonneg_left hμ penaltyNonnegative)
  apply western_group childInside family westKey weight (fun B _ => (law.weight_positive _).le)
    sameSize size min (fun B hB g hg => charge_necessity_inside (min B hB) hg) west westmost ((1+ε)*p)
    (penalty*t) (penalty*U) (mul_nonneg (by linarith) pNonnegative)
    (mul_nonneg penaltyNonnegative tNonnegative) (mul_nonneg penaltyNonnegative uNonnegative)
  · intro g
    refine (mass_through_key law G.siteName family hExt g).trans ?_
    exact mul_le_mul_of_nonneg_left (rankRate g) (by linarith)
  · intro g hg
    let assigned := fun B : Finset V => B.filter (fun k => G.site k ∈ Set.Ico lo hi)
    let F := family.filter (fun B => G.covers (Set.Ico lo hi) live β g (assigned B))
    have proper (B : Finset V) (hB : B ∈ F) : assigned B ⊂ B := by
      obtain ⟨path,last,hp,k,hk,hkB⟩ := straddles B (Finset.mem_filter.mp hB).1
      have beyond := left.trans (east_charge_site hp hk)
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro eq
      have hm : k ∈ assigned B := eq.symm ▸ hkB
      exact (Finset.mem_filter.mp hm).2.2.not_ge beyond
    apply shrink (F := F) (Finset.filter_subset _ _) assigned proper _ t (childCover g hg) tSmall
    intro B hB x hpass path hp
    obtain ⟨k,hk,hkB⟩ := (Finset.mem_filter.mp hB).2 path hp
    exact ⟨k,hk,opens x (hpass hkB)⟩
  · intro y hy
    let F := family.filter (fun B => ∃ z ∈ B, G.covers area live (β+3) y (B.erase z))
    have hs (B : Finset V) (hB : B ∈ F) : ∃ z ∈ B, G.covers area live (β+3) y (B.erase z) :=
      (Finset.mem_filter.mp hB).2
    let assigned := fun B : Finset V => if h : B ∈ F then B.erase (hs B h).choose else ∅
    have proper (B : Finset V) (hB : B ∈ F) : assigned B ⊂ B := by
      simpa only [assigned, dite_eq_left hB] using Finset.erase_ssubset (hs B hB).choose_spec.1
    apply shrink (F := F) (Finset.filter_subset _ _) assigned proper _ U (mergedCover y hy) uSmall
    intro B hB x hpass path hp
    obtain ⟨k,hk,hkB⟩ := (hs B hB).choose_spec.2 path hp
    exact ⟨k,hk,opens x (hpass (by simpa [assigned, hB] using hkB))⟩

end HirschJournal.Marking.Board
