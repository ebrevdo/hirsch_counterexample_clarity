import HirschJournal.GateHistory

/-!
# Appendix A.2. Joint passage through the evaluator's actual screens

An event that all keys currently pass is exactly the current raw pins
and the list of all historical checks at their own cutoffs. This identifies
the concrete evaluated screens with the independent joint-passage bound.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} [Fintype V] {slots h : ℕ} (G : Board V slots)
  (grid : RankGrid h) {permit : ℝ} (permitPos : 0 < permit) (permitLe : permit ≤ 1)
  (cutPos : ∀ r ≤ h, 0 < grid.below r)
  {count : ℕ} (bound : ∀ g, G.layer g < 3*count)
  (a K : ℕ) (β : ℕ → ℕ) (α : ℕ → ℕ → ℝ) (t : ℕ → ℝ) (select : CutSelector V slots) (bits : Fin h → Option V → Bool)

theorem given_false (law : G.RankLaw (h:=h)) (S : Finset G.Pin) :
    law.given (fun _ => False) S = 0 := by
  have zero : law.prob (fun _ : G.RankDraw h => False) = 0 := by
    have eq : Pins.ind (fun _ : G.RankDraw h => False) = fun _ => 0 := by
      funext x
      exact ite_eq_right id
    rw [Pins.prob,eq,law.mean_const]
  have empty : (fun x => False ∧ law.present S x) = (fun _ => False) := by
    funext y
    exact false_and _
  rw [Pins.given,empty,zero,zero_div]

private theorem dummy_screen (law : G.RankLaw (h:=h)) (d : ℕ) (α : ℕ → ℝ) (non : ∀ j, 0 ≤ α j)
    (x : G.RankDraw h) : law.screen (fun _ => False) d α x := by
  refine ⟨id,fun S _ _ => ?_⟩
  rw [G.given_false]
  exact non _

private theorem in_permission {B : Finset V} {g : V} (mem : g ∈ B) :
    Sum.inr (G.siteName g) ∈ cutPins G.siteName B := by
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨g,mem,rfl⟩,rfl⟩)

/-- The currently screened set expressed in the original board's pins.
The current test block can be fixed independently of a key's earlier blocks. -/
def screenedFrame (r : ℕ) (ok : r < h) (area : Set ℕ) (x : G.RankDraw h) : Finset V :=
  let prev := G.evaluate grid permitPos permitLe cutPos bound a K β α t select bits (r-1) ((Nat.sub_le ..).trans_lt ok)
  (prev.opened x).filter fun g => (G.atCutoff grid permitPos permitLe cutPos r ok.le).screen
    (G.orientedBad bound prev area (β (r-1)+3) g) (2*K) (α r) x

/-- A jointly possible set of at most `K` keys pays at least half its pins
when it passes the earlier evaluated screens and one specified measurable
screen at the current cutoff. This also covers a dummy last screen. -/
theorem joint_after_screen (r : ℕ) (positive : 0 < r) (within : r ≤ h)
    (badNow : V → G.RankDraw h → Prop)
    (readsNow : ∀ g, ∃ E : G.Reveal r → Prop, ∀ x, badNow g x ↔ E (G.rankObservation r x))
    (mono : ∀ j ≤ r, Monotone (α j)) (pos : ∀ j ≤ r, ∀ k, 0 < α j k)
    (cube : ∀ j ≤ r, ∀ k < 2*K, α j k ≤ (α j (k+1))^3)
    (small : ∀ j ≤ r, α j (2*K) ≤ 1/2)
    (B : Finset V) (card : B.card ≤ K)
    (total : ∑ rg ∈ (Finset.univ : Finset (Fin (r+1))).product B,
      (1+4*((2:ℝ)^(2*K)-1)*(2:ℝ)^(2*K))*α rg.1.val (2*K) ≤ 1/2) :
    let law := G.atCutoff grid permitPos permitLe cutPos r within
    let old := G.evaluate grid permitPos permitLe cutPos bound a K β α t select bits (r-1)
      ((Nat.sub_lt positive (Nat.succ_pos _)).trans_le within)
    let want := fun x => (old.opened x).filter (fun g => law.screen (badNow g) (2*K) (α r) x)
    let bad (j : Fin (r+1)) (g : V) := if last : j.val = r then badNow g else
      G.historicalBad grid permitPos permitLe cutPos bound a K β α t select bits j.val
        ((lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) last).trans_le within) g
    ((∃ x, passes want B x) ∨
      ∀ j : Fin (r+1), ∀ g ∈ B, ∀ S ⊆ cutPins G.siteName B,
        (G.atCutoff grid permitPos permitLe cutPos j.val ((Nat.lt_succ_iff.mp j.isLt).trans within)).given
          (bad j g) S ≤ α j.val S.card) → law.weight (cutPins G.siteName B)/2 ≤ law.prob (passes want B) := by
  intro law old want bad good
  let i := r-1
  have next_eq : i+1 = r := Nat.sub_add_cancel positive
  have iok : i < h := (Nat.sub_lt positive (Nat.succ_pos _)).trans_le within
  let earlier (j : Fin (r+1)) : j.val ≤ r := Nat.lt_succ_iff.mp j.isLt
  let l (j : Fin (r+1)) := G.atCutoff grid permitPos permitLe cutPos j.val ((earlier j).trans within)
  have reads (j : Fin (r+1)) (g : V) : ∃ E : G.Reveal j.val → Prop,
      ∀ x, bad j g x ↔ E (G.rankObservation j.val x) := by
    by_cases last : j.val = r
    · have now := readsNow g
      unfold bad
      rw [dite_eq_left last,last]
      exact now
    · simpa only [bad,dite_eq_right last] using
        G.historical_observed grid permitPos permitLe cutPos bound a K β α t select bits j.val ((lt_of_le_of_ne (earlier j) last).trans_le within) g
  let obsBad := fun j g => (reads j g).choose
  have check (j : Fin (r+1)) (g : V) (x : G.RankDraw h) :
      grid.check (fun _ : G.Site => permit) (fun _ => permitPos) (fun _ => permitLe)
          (within.trans (Nat.le_succ _)) (cutPos r within) obsBad (fun j n => α j.val n) (2*K) j g x ↔
        (l j).screen (bad j g) (2*K) (α j.val) x := by
    unfold RankGrid.check
    have eq : (fun y => obsBad j g (fun k => RankGrid.observe j.val k (y k))) = bad j g := by
      funext y
      exact propext (((reads j g).choose_spec y).symm)
    rw [eq]
    rfl
  let pinEvent := grid.passesThrough (fun _ : G.Site => permit) (fun _ => permitPos) (fun _ => permitLe)
    (within.trans (Nat.le_succ _)) (cutPos r within) obsBad (fun j n => α j.val n) (2*K) G.siteName B
  have equivalent (x : G.RankDraw h) : passes want B x ↔ pinEvent x := by
    change passes want B x ↔ law.present (cutPins G.siteName B) x ∧ _
    constructor
    · intro hw
      have state (g : V) (hg : g ∈ B) := Finset.mem_filter.mp (hw hg)
      have history (g : V) (hg : g ∈ B) := (G.evaluate_open_history grid permitPos permitLe cutPos bound a K β α t select bits i iok g x).mp (state g hg).1
      refine ⟨passing_pins (fun y g hy => ?_) hw,fun j g hg => (check j g x).mpr ?_⟩
      · have held := (G.evaluate_open_history grid permitPos permitLe cutPos bound a K β α t select bits i iok g y).mp (Finset.mem_filter.mp hy).1
        have rank : r ≤ (y (.inl g) : Fin (h+1)).val := next_eq ▸ held.1.1
        exact ⟨rank,held.1.2⟩
      · by_cases last : j.val = r
        · have here : j = Fin.last r := Fin.ext last
          subst j
          have q := (state g hg).2
          rw [show bad (Fin.last r) g = badNow g from dite_eq_left rfl]
          exact q
        · have jle : j.val ≤ i := Nat.le_of_lt_succ ((lt_of_le_of_ne (earlier j) last).trans_eq next_eq.symm)
          by_cases zero : j.val = 0
          · have falseBad : bad j g = (fun _ => False) := by
              funext y
              simp only [bad,dite_eq_right last,historicalBad,zero,ite_true]
            rw [falseBad]
            exact G.dummy_screen (l j) (2*K) (α j.val) (fun k => (pos _ (earlier j) k).le) x
          · have hb : bad j g = G.historicalBad grid permitPos permitLe cutPos bound a K β α t select bits
                j.val ((lt_of_le_of_ne (earlier j) last).trans_le within) g := dite_eq_right last
            rw [hb]
            exact (history g hg).2 j.val jle (Nat.pos_of_ne_zero zero)
    · rintro ⟨raw,checkAll⟩ g hg
      have rank : r ≤ (x (.inl g) : Fin (h+1)).val := raw _ ((rankPin_mem _ _ _).mpr hg)
      have permit := raw _ (G.in_permission hg)
      refine Finset.mem_filter.mpr ⟨(G.evaluate_open_history grid permitPos permitLe cutPos bound a K β α t select bits i iok g x).mpr
        ⟨⟨next_eq.symm ▸ rank,permit⟩,fun j jle jpos => ?_⟩,?_⟩
      · let jj : Fin (r+1) := ⟨j,((jle.trans (Nat.sub_le ..))).trans_lt (Nat.lt_succ_self _)⟩
        have hist := (check jj g x).mp (checkAll jj g hg)
        have notLast : jj.val ≠ r := (jle.trans_lt (Nat.sub_lt positive (Nat.succ_pos _))).ne
        simpa only [bad,dite_eq_right notLast] using hist
      · have hist := (check (Fin.last r) g x).mp (checkAll (Fin.last r) g hg)
        rw [show bad (Fin.last r) g = badNow g from dite_eq_left rfl] at hist
        exact hist
  have cardPins := (cutPins_card G.siteName B).trans (Nat.mul_le_mul_left _ card)
  have out : law.weight (cutPins G.siteName B)/2 ≤ law.prob pinEvent := by
    rcases good with possible | compatible
    · exact grid.joint_passesThrough (fun _ : G.Site => permit) (fun _ => permitPos) (fun _ => permitLe)
        (within.trans (Nat.le_succ _)) (cutPos r within) obsBad (fun j n => α j.val n) (2*K) G.siteName B cardPins
        (fun j => mono _ (earlier j)) (fun j => pos _ (earlier j)) (fun j => cube _ (earlier j))
        (fun j => small _ (earlier j)) total (possible.imp fun x => (equivalent x).mp)
    · apply grid.joint_passesThrough_of_compatible (fun _ : G.Site => permit) (fun _ => permitPos) (fun _ => permitLe)
        (within.trans (Nat.le_succ _)) (cutPos r within) obsBad (fun j n => α j.val n) (2*K) G.siteName B cardPins
        (fun j => mono _ (earlier j)) (fun j => pos _ (earlier j)) (fun j => cube _ (earlier j))
        (fun j => small _ (earlier j)) total
      intro j g hg S sub
      change (l j).given (fun y => obsBad j g (fun k => RankGrid.observe j.val k (y k))) S ≤ _
      have event : (fun y => obsBad j g (fun k => RankGrid.observe j.val k (y k))) = bad j g := by
        funext y
        exact propext ((reads j g).choose_spec y).symm
      rw [event]
      exact compatible j g hg S sub
  have eq : passes want B = pinEvent := funext fun x => propext (equivalent x)
  rw [eq]
  exact out

/-- Appendix A.2. The actual screened set of any merger passes jointly
with probability at least half of the weight of its prescribed pins.
The numerical threshold hypotheses are uniform until that merger. -/
theorem actual_joint_passage (r : ℕ) (positive : 0 < r) (ok : r < h) (area : Set ℕ)
    (mono : ∀ j ≤ r, Monotone (α j)) (pos : ∀ j ≤ r, ∀ k, 0 < α j k)
    (cube : ∀ j ≤ r, ∀ k < 2*K, α j k ≤ (α j (k+1))^3)
    (small : ∀ j ≤ r, α j (2*K) ≤ 1/2)
    (B : Finset V) (card : B.card ≤ K)
    (total : ∑ rg ∈ (Finset.univ : Finset (Fin (r+1))).product B,
      (1+4*((2:ℝ)^(2*K)-1)*(2:ℝ)^(2*K))*α rg.1.val (2*K) ≤ 1/2)
    (possible : ∃ x, passes (G.screenedFrame grid permitPos permitLe cutPos bound a K β α t select bits r ok area) B x) :
    let law := G.atCutoff grid permitPos permitLe cutPos r ok.le
    law.weight (cutPins G.siteName B)/2 ≤ law.prob
      (passes (G.screenedFrame grid permitPos permitLe cutPos bound a K β α t select bits r ok area) B) := by
  let i := r-1
  have next_eq : i+1 = r := Nat.sub_add_cancel positive
  have iok : i < h := (Nat.sub_le ..).trans_lt ok
  let old := G.evaluate grid permitPos permitLe cutPos bound a K β α t select bits i iok
  let badNow := fun g => G.orientedBad bound old area (β i+3) g
  have readsNow (g : V) : ∃ E : G.Reveal r → Prop, ∀ x, badNow g x ↔ E (G.rankObservation r x) := by
    refine ⟨fun o => ∃ x, G.rankObservation r x = o ∧ badNow g x,fun x => ?_⟩
    constructor
    · exact fun hx => ⟨x,rfl,hx⟩
    · rintro ⟨y,hy,hby⟩
      have earlier : G.rankObservation (i+1) y = G.rankObservation (i+1) x := by
        rw [next_eq]
        exact hy
      have same := G.evaluate_observation grid permitPos permitLe cutPos bound a K β α t select bits i iok earlier
      exact (G.orientedBad_same bound same area (β i+3) g).mp hby
  exact G.joint_after_screen grid permitPos permitLe cutPos bound a K β α t select bits r positive ok.le badNow readsNow
    mono pos cube small B card total (Or.inl possible)

/-- Joint passage for the evaluated old open keys alone, at their current
raw cutoff. The instance is used before the final escape test. -/
theorem actual_open_joint_passage (r : ℕ) (positive : 0 < r) (within : r ≤ h)
    (mono : ∀ j ≤ r, Monotone (α j)) (pos : ∀ j ≤ r, ∀ k, 0 < α j k)
    (cube : ∀ j ≤ r, ∀ k < 2*K, α j k ≤ (α j (k+1))^3)
    (small : ∀ j ≤ r, α j (2*K) ≤ 1/2)
    (B : Finset V) (card : B.card ≤ K)
    (total : ∑ rg ∈ (Finset.univ : Finset (Fin (r+1))).product B,
      (1+4*((2:ℝ)^(2*K)-1)*(2:ℝ)^(2*K))*α rg.1.val (2*K) ≤ 1/2) :
    let law := G.atCutoff grid permitPos permitLe cutPos r within
    let old := G.evaluate grid permitPos permitLe cutPos bound a K β α t select bits (r-1)
      ((Nat.sub_lt positive (Nat.succ_pos _)).trans_le within)
    ((∃ x, passes old.opened B x) ∨
      ∀ j (hj : j < r), ∀ g ∈ B, ∀ S ⊆ cutPins G.siteName B,
        (G.atCutoff grid permitPos permitLe cutPos j (hj.le.trans within)).given
          (G.historicalBad grid permitPos permitLe cutPos bound a K β α t select bits j (hj.trans_le within) g) S ≤
          α j S.card) → law.weight (cutPins G.siteName B)/2 ≤ law.prob (passes old.opened B) := by
  intro law old available
  let badNow : V → G.RankDraw h → Prop := fun _ _ => False
  have readsNow (g : V) : ∃ E : G.Reveal r → Prop, ∀ x, badNow g x ↔ E (G.rankObservation r x) :=
    ⟨fun _ => False,fun _ => Iff.rfl⟩
  have eq (x : G.RankDraw h) : (old.opened x).filter (fun g => law.screen (badNow g) (2*K) (α r) x) = old.opened x :=
    Finset.filter_eq_self.mpr (fun _ _ => G.dummy_screen law (2*K) (α r) (fun k => (pos r le_rfl k).le) x)
  have e : (fun x => (old.opened x).filter (fun g => law.screen (badNow g) (2*K) (α r) x)) = old.opened := funext eq
  have h := G.joint_after_screen grid permitPos permitLe cutPos bound a K β α t select bits r positive within badNow readsNow
    mono pos cube small B card total
  dsimp only at h
  rw [show G.atCutoff grid permitPos permitLe cutPos r within = law from rfl] at h
  rw [e] at h
  apply h
  rcases available with possible | compatible
  · exact Or.inl possible
  · apply Or.inr
    intro j g hg S hs
    split
    · rw [G.given_false]
      exact (pos _ (Nat.lt_succ_iff.mp j.isLt) _).le
    · rename_i notLast
      exact compatible j.val (lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) notLast) g hg S hs

end HirschJournal.Marking.Board
