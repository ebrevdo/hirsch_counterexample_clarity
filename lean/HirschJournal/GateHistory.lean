import HirschJournal.GateLocality
import HirschJournal.ScreenHistory

/-!
# Appendix A.2. Historical screens of the concrete evaluator

Each open key has its current raw pins and has passed every earlier screen.
The screen for a merger in the opposite orientation is expressed on the
original sample by reflection of all its conditional pin events.
-/

noncomputable section
open Classical

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} [Fintype V] {slots h : ℕ} (G : Board V slots)

/-- Old coverage outside the key's own site in the current orientation. -/
def orientedBad {count : ℕ} (bound : ∀ g, G.layer g < 3*count) (old : GateFrame (h:=h) G)
    (area : Set ℕ) (b : ℕ) (g : V) (x : G.RankDraw h) : Prop :=
  if old.direction = false then blocked area old.live old.opened b g x else
    blocked (mirrorArea count area) old.live (old.opened ∘ (G.mirrorDraw bound).symm) b g (G.mirrorDraw bound x)

variable (grid : RankGrid h) {permit : ℝ} (permPos : 0 < permit) (permLe : permit ≤ 1)
  (cutPos : ∀ r ≤ h, 0 < grid.below r)

/-- One update adds one screen and then imposes the tighter rank cutoff. -/
theorem advance_open_pins {count : ℕ} (bound : ∀ g, G.layer g < 3*count)
    (r : ℕ) (next : r+1 ≤ h) (old : GateFrame (h:=h) G) (area : V → Set ℕ)
    (b K : ℕ) (α : ℕ → ℝ) (threshold : ℝ) (bits : Option V → Bool) (select : CutSelector V slots)
    (g : V) (x : G.RankDraw h) :
    g ∈ (G.advance bound
      (G.atCutoff grid permPos permLe cutPos r ((Nat.le_succ _).trans next))
      (G.atCutoff grid permPos permLe cutPos (r+1) next)
      ((G.reflect bound).atCutoff grid permPos permLe cutPos r ((Nat.le_succ _).trans next))
      ((G.reflect bound).atCutoff grid permPos permLe cutPos (r+1) next)
      old area b K α threshold bits select).opened x ↔
    g ∈ old.opened x ∧
      (G.atCutoff grid permPos permLe cutPos r ((Nat.le_succ _).trans next)).screen
        (G.orientedBad bound old (area g) b g) (2*K) α x ∧ r+1 ≤ (x (.inl g) : Fin (h+1)).val := by
  let order : r ≤ h := (Nat.le_succ _).trans next
  by_cases dir : old.direction = false
  · have eq : G.orientedBad bound old (area g) b g = blocked (area g) old.live old.opened b g := by
      funext y
      exact ite_eq_left dir
    simp only [advance,eq,ite_eq_left dir,westAdvance,Finset.mem_filter]
    rfl
  · have eq : G.orientedBad bound old (area g) b g = fun y =>
        blocked (mirrorArea count (area g)) old.live (old.opened ∘ (G.mirrorDraw bound).symm) b g (G.mirrorDraw bound y) := by
      funext y
      exact ite_eq_right dir
    simp only [advance,eq,ite_eq_right dir,westAdvance,Function.comp_apply,
      Equiv.symm_apply_apply,Finset.mem_filter]
    have reflect := G.mirrorLaw_screen bound grid permPos permLe (order.trans (Nat.le_succ _)) (cutPos r order)
      (blocked (mirrorArea count (area g)) old.live (old.opened ∘ (G.mirrorDraw bound).symm) b g)
      (2*K) α x
    constructor
    · rintro ⟨ho,hs,hr⟩
      exact ⟨ho,reflect.mpr hs,hr⟩
    · rintro ⟨ho,hs,hr⟩
      exact ⟨ho,reflect.mp hs,hr⟩

variable {count : ℕ} (bound : ∀ g, G.layer g < 3*count)
  (a K : ℕ) (β : ℕ → ℕ) (α : ℕ → ℕ → ℝ) (t : ℕ → ℝ)
  (select : CutSelector V slots) (bits : Fin h → Option V → Bool)

/-- The event tested at a historical screen uses the state before that
screen and the budget and block of that merger. -/
def historicalBad (r : ℕ) (hr : r < h) (g : V) (x : G.RankDraw h) : Prop :=
  if r = 0 then False else
    let old := G.evaluate grid permPos permLe cutPos bound a K β α t select bits (r-1) ((Nat.sub_le ..).trans_lt hr)
    G.orientedBad bound old (mergerArea a r (G.site g)) (β (r-1)+3) g x

/-- The old-open recursion is exactly the sequence of cumulative screens
and the current, finest raw cutoff. -/
theorem evaluate_open_history (i : ℕ) (ok : i < h) (g : V) (x : G.RankDraw h) :
    g ∈ (G.evaluate grid permPos permLe cutPos bound a K β α t select bits i ok).opened x ↔
    (i+1 ≤ (x (.inl g) : Fin (h+1)).val ∧ (x (.inr (G.siteName g)) : Bool) = true) ∧
      ∀ r (hi : r ≤ i), 0 < r →
        (G.atCutoff grid permPos permLe cutPos r (hi.trans ok.le)).screen
          (G.historicalBad grid permPos permLe cutPos bound a K β α t select bits r (hi.trans_lt ok) g) (2*K) (α r) x := by
  induction i with
  | zero =>
    change g ∈ initialOpen G (G.atCutoff grid permPos permLe cutPos 1 (Nat.succ_le_iff.mpr ok)) x ↔ _
    constructor
    · intro hg
      exact ⟨(Finset.mem_filter.mp hg).2,fun r hr pos => False.elim (Nat.not_lt_of_ge hr pos)⟩
    · intro all
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,all.1⟩
  | succ i ih =>
    let early := Nat.lt_of_succ_lt ok
    let old := G.evaluate grid permPos permLe cutPos bound a K β α t select bits i early
    have unfolded := G.advance_open_pins grid permPos permLe cutPos bound (i+1)
      (Nat.succ_le_iff.mpr ok) old (fun u => mergerArea a (i+1) (G.site u)) (β i+3) K (α (i+1))
      (t (i+1)/4) (bits ⟨i,early⟩) select g x
    have badEq : G.historicalBad grid permPos permLe cutPos bound a K β α t select bits (i+1) ok g =
        G.orientedBad bound old (mergerArea a (i+1) (G.site g)) (β i+3) g := by
      funext x
      simp only [historicalBad,ite_eq_right (Nat.succ_ne_zero i),Nat.add_sub_cancel,old]
    rw [← badEq] at unfolded
    simp only [evaluate]
    rw [unfolded]
    constructor
    · rintro ⟨prior,current,rank⟩
      have oldHistory := (ih early).mp prior
      refine ⟨⟨rank,oldHistory.1.2⟩,fun r hi hp => ?_⟩
      rcases Nat.lt_or_eq_of_le hi with strict | rfl
      · exact oldHistory.2 r (Nat.le_of_lt_succ strict) hp
      · exact current
    · rintro ⟨⟨rank,permission⟩,all⟩
      refine ⟨(ih early).mpr ⟨⟨(Nat.le_succ _).trans rank,permission⟩,fun r hr => all r (hr.trans (Nat.le_succ _))⟩,
        all _ le_rfl (Nat.succ_pos _),rank⟩

/-- The finite comparison record discards all finer ranks. -/
def rankObservation (r : ℕ) (x : G.RankDraw h) : G.Reveal r :=
  fun i => RankGrid.observe r i (x i)

private theorem forget_observations {r s : ℕ} (le : r ≤ s) {x y : G.RankDraw h}
    (eq : G.rankObservation s x = G.rankObservation s y) :
    G.rankObservation r x = G.rankObservation r y := by
  funext i j
  let j' : Fin (s+1) := ⟨j.val,j.isLt.trans_le (Nat.succ_le_succ le)⟩
  have hh := congrFun (congrFun eq i) j'
  cases i <;> exact hh

private theorem success_equiv {r : ℕ} (le : r ≤ h) {x y : G.RankDraw h} (eq : G.rankObservation r x = G.rankObservation r y)
    (i : G.Pin) : (G.atCutoff grid permPos permLe cutPos r le).succeeds i (x i) ↔
      (G.atCutoff grid permPos permLe cutPos r le).succeeds i (y i) := by
  have hh := congrFun (congrFun eq i) (Fin.last r)
  cases i with
  | inl g =>
    have one (x : G.RankDraw h) : (G.atCutoff grid permPos permLe cutPos r le).succeeds (.inl g) (x (.inl g)) ↔
        G.rankObservation r x (.inl g) (Fin.last r) = true := decide_eq_true_iff.symm
    rw [one x,one y,hh]
  | inr j =>
    change (x (.inr j) : Bool) = true ↔ (y (.inr j) : Bool) = true
    change (x (.inr j) : Bool) = (y (.inr j) : Bool) at hh
    rw [hh]

theorem orientedBad_same {old : GateFrame (h:=h) G} {x y : G.RankDraw h}
    (same : old.opened x = old.opened y) (area : Set ℕ) (b : ℕ) (g : V) :
    G.orientedBad bound old area b g x ↔ G.orientedBad bound old area b g y := by
  by_cases dir : old.direction = false
  · simp only [orientedBad,ite_eq_left dir,blocked,same]
  · simp only [orientedBad,ite_eq_right dir,blocked,Function.comp_apply,Equiv.symm_apply_apply,same]

/-- The actual opened set of every stage depends only on its own and
earlier cutoffs. -/
theorem evaluate_observation (i : ℕ) (ok : i < h) {x y : G.RankDraw h}
    (same : G.rankObservation (i+1) x = G.rankObservation (i+1) y) :
    (G.evaluate grid permPos permLe cutPos bound a K β α t select bits i ok).opened x =
      (G.evaluate grid permPos permLe cutPos bound a K β α t select bits i ok).opened y := by
  induction i with
  | zero =>
    have agree := G.success_equiv grid permPos permLe cutPos (Nat.succ_le_iff.mpr ok) same
    ext g
    change g ∈ initialOpen G _ x ↔ g ∈ initialOpen G _ y
    constructor
    · intro hx
      have old := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(agree _).mp old.1,(agree _).mp old.2⟩
    · intro hy
      have old := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(agree _).mpr old.1,(agree _).mpr old.2⟩
  | succ i ih =>
    let early := Nat.lt_of_succ_lt ok
    let old := G.evaluate grid permPos permLe cutPos bound a K β α t select bits i early
    let region := fun u => mergerArea a (i+1) (G.site u)
    let law := G.atCutoff grid permPos permLe cutPos (i+1) ok.le
    have coarse : G.rankObservation (i+1) x = G.rankObservation (i+1) y := G.forget_observations (Nat.le_succ _) same
    have previous : old.opened x = old.opened y := ih early coarse
    have raw := G.success_equiv grid permPos permLe cutPos ok.le coarse
    have late := G.success_equiv grid permPos permLe cutPos (Nat.succ_le_iff.mpr ok) same
    have inside (S : Finset G.Pin) : law.present S x ↔ law.present S y :=
      ⟨fun h j hj => (raw j).mp (h j hj),fun h j hj => (raw j).mpr (h j hj)⟩
    ext g
    let bad := G.orientedBad bound old (region g) (β i+3) g
    have e := G.orientedBad_same bound previous (region g) (β i+3) g
    have screen : law.screen bad (2*K) (α (i+1)) x ↔ law.screen bad (2*K) (α (i+1)) y := by
      constructor
      · rintro ⟨hx,checks⟩
        exact ⟨mt e.mpr hx,fun S hs hs' => checks S hs ((inside S).mpr hs')⟩
      · rintro ⟨hy,checks⟩
        exact ⟨mt e.mp hy,fun S hs hs' => checks S hs ((inside S).mp hs')⟩
    have unfoldX := G.advance_open_pins grid permPos permLe cutPos bound (i+1) (Nat.succ_le_iff.mpr ok)
      old region (β i+3) K (α (i+1)) (t (i+1)/4) (bits ⟨i,early⟩) select g x
    have unfoldY := G.advance_open_pins grid permPos permLe cutPos bound (i+1) (Nat.succ_le_iff.mpr ok)
      old region (β i+3) K (α (i+1)) (t (i+1)/4) (bits ⟨i,early⟩) select g y
    simp only [evaluate]
    rw [unfoldX,unfoldY]
    exact and_congr (by rw [previous]) (and_congr screen (late (.inl g)))

/-- The bad event used in each actual screen is measurable in that
screen's own comparison record. -/
theorem historical_observed (r : ℕ) (hr : r < h) (g : V) :
    ∃ E : G.Reveal r → Prop, ∀ x,
      G.historicalBad grid permPos permLe cutPos bound a K β α t select bits r hr g x ↔ E (G.rankObservation r x) := by
  let bad := G.historicalBad grid permPos permLe cutPos bound a K β α t select bits r hr g
  have dependence {x y : G.RankDraw h} (same : G.rankObservation r x = G.rankObservation r y) : bad x ↔ bad y := by
    by_cases hzero : r = 0
    · subst r
      simp only [bad,historicalBad,ite_true]
    · let i := r-1
      have h_i : i < h := (Nat.sub_le ..).trans_lt hr
      have eq : i+1 = r := Nat.sub_add_cancel (Nat.pos_of_ne_zero hzero)
      have obs : G.rankObservation (i+1) x = G.rankObservation (i+1) y := by rw [eq]; exact same
      have previous := G.evaluate_observation grid permPos permLe cutPos bound a K β α t select bits i h_i obs
      simpa only [bad,historicalBad,ite_eq_right hzero] using G.orientedBad_same bound previous
        (mergerArea a r (G.site g)) (β i+3) g
  refine ⟨fun obs => ∃ y, G.rankObservation r y = obs ∧ bad y,fun x => ?_⟩
  exact ⟨fun h => ⟨x,rfl,h⟩,fun ⟨y,eq,h⟩ => (dependence eq).mp h⟩

end HirschJournal.Marking.Board
