import HirschJournal.GateFinal

/-!
# Appendix A.4–A.5. The final test covers the entire graph

When every vertex belongs to the last merger's interval, testing in that
interval and testing in the ambient board use the same paths and exits.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2 HirschJournal.GateParameters

variable {V : Type} {slots : ℕ} (G : Board V slots)

private theorem entire_test {area : Set ℕ} (whole : ∀ g : V, G.site g ∈ area)
    {d : Bool} {E : ℕ} {g : V} {path : List (Step V)} :
    G.DirectionalTest area d E g path ↔ G.DirectionalTest Set.univ d E g path := by
  have walk {A B : Set ℕ} (inside : ∀ g : V, G.site g ∈ B) {u v : V} {p : List (Step V)}
      (h : G.Walk A u p v) : G.Walk B u p v := by
    induction h with
    | stop u => exact .stop u
    | next _ move _ tail => exact .next (inside _) move tail
  have spine {A B : Set ℕ} (inside : ∀ g : V, G.site g ∈ B) {u v : V} {p : List (Step V)}
      (h : G.Spine A (!d) u p v) : G.Spine B (!d) u p v := by
    induction h with
    | stop u => exact .stop u
    | next _ dir move _ tail => exact .next (inside _) dir move tail
  have one {A B : Set ℕ} (allA : ∀ g : V, G.site g ∈ A) (allB : ∀ g : V, G.site g ∈ B)
      (test : G.DirectionalTest A d E g path) : G.DirectionalTest B d E g path := by
    obtain ⟨mid,last,pre,paid,eq,initial,tail,finish,cap⟩ := test
    have leaf : G.leaf last := by
      rcases finish with yes | no
      · exact yes.2
      · exact False.elim (no.1 (allA last))
    exact ⟨mid,last,pre,paid,eq,spine allB initial,walk allB tail,Or.inl ⟨allB last,leaf⟩,cap⟩
  exact ⟨one whole (fun _ => Set.mem_univ _),one (fun _ => Set.mem_univ _) whole⟩

/-- The compressed whole interval and the full board give exactly the
same surviving open keys at the final escape test. -/
theorem finalOpen_univ {area : Set ℕ} (whole : ∀ g : V, G.site g ∈ area)
    (live : V → Prop) (old : Finset V) (d : Bool) (E : ℕ) :
    G.finalOpen area live old d E = G.finalOpen Set.univ live old d E := by
  ext g
  have same : G.finalFailure area live old d E g ↔ G.finalFailure Set.univ live old d E g := by
    unfold finalFailure directionCover
    exact ⟨fun h p t => h p ((G.entire_test whole).mpr t),fun h p t => h p ((G.entire_test whole).mp t)⟩
  unfold finalOpen
  simp only [Finset.mem_filter,same]

/-- Appendix A.5 uses the final two-key bound with the actual whole-board
test, including the fresh isolated leaves of the completed graph. -/
theorem manuscript_two_keys_univ [Fintype V] (C B : ℕ) (large : 2 ≤ B) (Cpos : 0 < C)
    (scale : ∀ j < rounds C, (B:ℝ)⁻¹ * roundCoefficient C j ≤ 1/32)
    (bounded : ∀ g, G.layer g < 3*(width C B)^rounds C)
    (select : CutSelector V slots) (bits : Fin (rounds C) → Option V → Bool)
    {u west east : V} (mid : G.interior u)
    (left : G.basic u false = some west) (right : G.basic u true = some east) :
    let H := rounds C
    let hp : 0 < H := by unfold H rounds; positivity
    let last := H-1
    let old := G.manuscriptFrame C B large bounded select bits last (Nat.sub_lt hp (Nat.succ_pos _))
    let law := G.manuscriptRankLaw C B large H le_rfl
    (((q C B : ℕ):ℝ)⁻¹)^4 * target (C:=C) (B:ℝ)⁻¹ 0/4 ≤ law.prob
      (passes (fun x => G.finalOpen Set.univ old.live (old.opened x) old.direction (budget C last+3)) {west,east}) := by
  intro H hp last old law
  have whole (g : V) : G.site g ∈ Set.Ico 0 ((width C B)^H) := by
    refine ⟨Nat.zero_le _,?_⟩
    exact (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3)).mpr (by simpa [mul_comm] using bounded g)
  have h := G.manuscript_two_keys C B large Cpos scale bounded select bits mid left right
  change _ ≤ law.prob (passes
    (fun x => G.finalOpen (Set.Ico 0 ((width C B)^H)) old.live (old.opened x) old.direction (budget C last+3))
    {west,east}) at h
  simpa only [G.finalOpen_univ whole] using h

end HirschJournal.Marking.Board
