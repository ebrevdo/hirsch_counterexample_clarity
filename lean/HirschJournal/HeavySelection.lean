import HirschJournal.TerminalSwitch

/-!
# Appendix A.4. Select a heavy cut using Appendix A.2–A.3

Two classes of cuts are discarded. The two-spine estimate pays for the
first. For the second, the chargeable part strictly shrinks a cut and
still covers the terminal's short test.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} [Fintype V] {slots : ℕ} {G : Board V slots} {area : Set ℕ}
  {live : V → Prop} {State : G.Pin → Type} [∀ i, Fintype (State i)] (law : Pins G.Pin State)

/-- Appendix A.4. A heavy key has a cut usable by the terminal-bit rule
once the two actual discard estimates are less than its family mass. -/
theorem heavy_cut_from_weights {start : V} {K short longer : ℕ} (inside : G.site start ∈ area)
    (shore : G.shore true start) (budget : short ≤ longer)
    (family : Finset (Finset V)) (pass old : Pins.Draw State → Finset V)
    (size : ∀ B ∈ family, B.card ≤ K) (cover : ∀ B ∈ family, G.covers area live longer start B)
    (possible : ∀ B ∈ family, ∃ x, passes pass B x) (opens : ∀ x, pass x ⊆ old x)
    (raw : ∀ x g, g ∈ pass x → law.succeeds (.inl g) (x (.inl g)) ∧
      law.succeeds (.inr (G.siteName g)) (x (.inr (G.siteName g))))
    (joint : ∀ B, B.card ≤ K → (∃ x, passes pass B x) → law.weight (cutPins G.siteName B) / 2 ≤ law.prob (passes pass B))
    (threshold : ℝ) (heavy : threshold ≤ ∑ B ∈ family, law.weight (cutPins G.siteName B))
    {ε U R : ℝ} (epsNonnegative : 0 ≤ ε) (small : U ≤ 1/4)
    (hExt : ∀ T : Finset G.Pin, T.Nonempty →
      (∑ B ∈ family.filter (fun B => T ⊂ cutPins G.siteName B), law.weight (cutPins G.siteName B)) ≤ ε * law.weight T)
    (mergedCover : ∀ g, G.site g ∈ area → law.prob (fun x => G.covers area live short g (old x)) ≤ U)
    (rare : ∑ B ∈ family.filter (G.eastHit area live start), law.weight (cutPins G.siteName B) ≤ R)
    (discardSmall : R + 16*((2:ℝ)^(2*K)-1)*ε*U < threshold) :
    ∃ D : G.Chosen area live short longer K start, D.keys ∈ family := by
  obtain ⟨x,hx⟩ := terminal_exists inside shore
  let weight := fun B => law.weight (cutPins G.siteName B)
  let straddles := G.eastHit area live start
  let assigned := G.chargeable area live short x
  let F := family.filter (fun B => ¬straddles B ∧ assigned B ≠ B)
  let E := fun draw => G.covers area live short x (old draw)
  have hsub (B : Finset V) : assigned B ⊆ B := Finset.filter_subset ..
  have proper (B : Finset V) (hB : B ∈ F) : assigned B ⊂ B :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub B,(Finset.mem_filter.mp hB).2.2⟩
  have hxCover : law.prob E ≤ U := mergedCover x (terminal_some.mp hx).2.1
  have force (B : Finset V) (hB : B ∈ F) (y : Pins.Draw State) (hy : passes pass (assigned B) y) : E y := by
    intro p hp
    obtain ⟨g,hg,hm⟩ := terminal_subcut_covers hx budget (cover B (Finset.mem_filter.mp hB).1)
      (Finset.mem_filter.mp hB).2.1 p hp
    exact ⟨g,hg,opens y (hy hm)⟩
  have conditional (B : Finset V) (hB : B ∈ F) : 1/2 ≤ law.given E (cutPins G.siteName (assigned B)) := by
    obtain ⟨y,hy⟩ := possible B (Finset.mem_filter.mp hB).1
    have count := (Finset.card_le_card (hsub B)).trans (size B (Finset.mem_filter.mp hB).1)
    exact given_cover law pass (joint _ count ⟨y,(hsub B).trans hy⟩) raw (force B hB)
  have inherited (T : Finset G.Pin) (hT : T.Nonempty) :
      (∑ B ∈ F.filter (fun B => T ⊂ cutPins G.siteName B), weight B) ≤ ε * law.weight T := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun B _ _ => (law.weight_positive _).le)) (hExt T hT)
    intro B hB
    obtain ⟨m,hT⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1,hT⟩
  have hmass := mass_of_proper_assignments law G.siteName F assigned epsNonnegative
    (fun B hB => size B (Finset.mem_filter.mp hB).1) proper inherited E (hxCover.trans small) conditional
  have hn : 0 ≤ 16 * ((2 : ℝ)^(2*K)-1) * ε :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))) epsNonnegative
  have Fmass : ∑ B ∈ F, weight B ≤ 16 * ((2:ℝ)^(2*K)-1)*ε*U :=
    hmass.trans (mul_le_mul_of_nonneg_left hxCover hn)
  have eq : family.filter (fun B => straddles B ∨ assigned B ≠ B) = family.filter straddles ∪ F := by
    ext B
    simp only [F,Finset.mem_filter,Finset.mem_union]
    tauto
  have dis : Disjoint (family.filter straddles) F := by
    apply Finset.disjoint_left.mpr
    intro B hb hf
    exact (Finset.mem_filter.mp hf).2.1 (Finset.mem_filter.mp hb).2
  have small' : ∑ B ∈ family.filter (fun B => straddles B ∨ assigned B ≠ B), weight B < threshold := by
    rw [eq, Finset.sum_union dis]
    exact (add_le_add rare Fmass).trans_lt discardSmall
  refine heavy_exists hx family weight threshold heavy ?_ size cover
  convert small' using 1
  apply Finset.sum_congr
  · ext B
    simp only [Finset.mem_filter,straddles,assigned]
  · intro B _
    rfl

end HirschJournal.Marking.Board
