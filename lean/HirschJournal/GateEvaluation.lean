import HirschJournal.MergerRound
import HirschJournal.ThinnedSearch
import HirschJournal.ReflectionLaw
import HirschJournal.GateRankGrid

/-!
# Appendix A.1–A.4. The recursive gate evaluator

Stages are evaluated once, with a common geographical direction. At a
merger, the old flags determine the screens and the cut families. Those
families determine one structural plan per block. A round uses the plan
and the shared coin to change liveness, and independently tightens the
rank cutoff for its screened keys.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} [Fintype V] {slots h : ℕ} (G : Board V slots)

/-- At a fixed structural history, the fields for the rank experiment
are functions of its draw. The liveness predicate has no rank argument. -/
structure GateFrame where
  direction : Bool
  live : V → Prop
  opened : G.RankDraw h → Finset V

abbrev RankLaw := Pins G.Pin (RankGrid.Coordinate V G.Site h)

/-- Round zero starts with west tests and all interiors live. -/
def initialFrame (law : G.RankLaw (h:=h)) : GateFrame (h:=h) G where
  direction := false
  live := G.interior
  opened := initialOpen G law

/-- The open keys do not determine the rank-independent plan by their
realized draws. A plan uses the weight of the deterministic cut family. -/
def westPlan (early : G.RankLaw (h:=h)) (oldLive : V → Prop) (old : G.RankDraw h → Finset V)
    (area : Set ℕ) (b K : ℕ) (α : ℕ → ℝ) (threshold : ℝ)
    (select : CutSelector V slots := arbitraryCutSelector) :
    G.Plan area oldLive b (cutBudget b b K) K :=
  let pass := screened early area oldLive old b (2*K) α
  let longer := cutBudget b b K
  choosePlan early (fun u => G.cutFamily area oldLive pass longer b K u) threshold select

/-- Run one merger in coordinates where the preceding direction was west.
`area g` gives the current block containing `g`. -/
def westAdvance (early late : G.RankLaw (h:=h)) (oldLive : V → Prop) (old : G.RankDraw h → Finset V)
    (area : V → Set ℕ) (b K : ℕ) (α : ℕ → ℝ) (threshold : ℝ) (bits : Option V → Bool)
    (select : CutSelector V slots := arbitraryCutSelector) : GateFrame (h:=h) G where
  direction := bits none
  live u := after (G.westPlan early oldLive old (area u) b K α threshold select) bits u
  opened x := (old x).filter fun g =>
    early.screen (blocked (area g) oldLive old b g) (2*K) α x ∧
      late.succeeds (.inl g) (x (.inl g))

def reflectCoin (bits : Option V → Bool) : Option V → Bool
  | none => !(bits none)
  | some g => bits (some g)

private def reflectFair : (Option V → Bool) ≃ (Option V → Bool) where
  toFun := reflectCoin
  invFun := reflectCoin
  left_inv bits := by funext i; cases i <;> simp [reflectCoin]
  right_inv bits := by funext i; cases i <;> simp [reflectCoin]

private theorem reflectFair_prob (E : (Option V → Bool) → Prop) :
    (fairTable (fun _ : Option V => true)).prob (fun bits => E (reflectCoin bits)) =
      (fairTable (fun _ : Option V => true)).prob E := by
  let law := fairTable (fun _ : Option V => true)
  let e := reflectFair (V:=V)
  have he (bits : Option V → Bool) : law.mass bits = law.mass (e bits) := by
    unfold Pins.mass
    exact Finset.prod_congr rfl (fun _ _ => rfl)
  change law.prob (fun bits => E (e bits)) = law.prob E
  unfold Pins.prob Pins.mean
  apply Fintype.sum_equiv e
  intro bits
  rw [he]
  rfl

/-- Geographical reflection changes the bit at the common direction
coordinate. Every terminal bit is still the original key's bit. -/
def advance {count : ℕ} (bound : ∀ g, G.layer g < 3*count)
    (early late : G.RankLaw (h:=h)) (earlyMirror lateMirror : (G.reflect bound).RankLaw (h:=h))
    (prev : GateFrame (h:=h) G) (area : V → Set ℕ) (b K : ℕ) (α : ℕ → ℝ) (threshold : ℝ)
    (bits : Option V → Bool) (select : CutSelector V slots := arbitraryCutSelector) : GateFrame (h:=h) G :=
  if prev.direction = false then G.westAdvance early late prev.live prev.opened area b K α threshold bits select else
    let eq := G.mirrorDraw (h:=h) bound
    let next := (G.reflect bound).westAdvance earlyMirror lateMirror prev.live
      (prev.opened ∘ eq.symm) (fun u => mirrorArea count (area u)) b K α threshold (reflectCoin bits) select
    ⟨bits none,next.live,next.opened ∘ eq⟩

theorem advance_live_subset {count : ℕ} (bound : ∀ g, G.layer g < 3*count)
    (early late : G.RankLaw (h:=h)) (earlyMirror lateMirror : (G.reflect bound).RankLaw (h:=h))
    (prev : GateFrame (h:=h) G) (area : V → Set ℕ) (b K : ℕ) (α : ℕ → ℝ) (threshold : ℝ)
    (bits : Option V → Bool) (select : CutSelector V slots := arbitraryCutSelector) : ∀ u,
    (G.advance bound early late earlyMirror lateMirror prev area b K α threshold bits select).live u → prev.live u := by
  unfold advance
  split <;> exact fun u hv => hv.1

theorem advance_open_subset {count : ℕ} (bound : ∀ g, G.layer g < 3*count)
    (early late : G.RankLaw (h:=h)) (earlyMirror lateMirror : (G.reflect bound).RankLaw (h:=h))
    (prev : GateFrame (h:=h) G) (area : V → Set ℕ) (b K : ℕ) (α : ℕ → ℝ) (threshold : ℝ)
    (bits : Option V → Bool) (select : CutSelector V slots := arbitraryCutSelector) : ∀ x,
    (G.advance bound early late earlyMirror lateMirror prev area b K α threshold bits select).opened x ⊆ prev.opened x := by
  unfold advance
  split
  · exact fun _ => Finset.filter_subset ..
  · intro x g hg
    have prior : g ∈ prev.opened ((G.mirrorDraw bound).symm (G.mirrorDraw bound x)) := (Finset.mem_filter.mp hg).1
    rwa [Equiv.symm_apply_apply] at prior

/-- The actual chosen plan retains a live interior with the stated
one-round probability in either geographical orientation. -/
theorem advance_live_probability {count : ℕ} (bound : ∀ g, G.layer g < 3*count)
    (early late : G.RankLaw (h:=h)) (earlyMirror lateMirror : (G.reflect bound).RankLaw (h:=h))
    (prev : GateFrame (h:=h) G) (area : V → Set ℕ) (b K : ℕ) (α : ℕ → ℝ) (threshold : ℝ)
    {u east west : V} (alive : prev.live u) (eastKey : G.basic u true = some east)
    (westKey : G.basic u false = some west) (select : CutSelector V slots := arbitraryCutSelector) :
    (1/2 : ℝ)^(K+2) ≤ (fairTable (fun _ : Option V => true)).prob (fun bits =>
      (G.advance bound early late earlyMirror lateMirror prev area b K α threshold bits select).live u) := by
  by_cases dir : prev.direction = false
  · have eq : (fun bits => (G.advance bound early late earlyMirror lateMirror prev area b K α threshold bits select).live u) =
        fun bits => after (G.westPlan early prev.live prev.opened (area u) b K α threshold select) bits u := by
      funext bits
      rw [advance,ite_eq_left dir]
      rfl
    rw [eq]
    exact after_prob _ alive eastKey
  · let plan := (G.reflect bound).westPlan earlyMirror prev.live (prev.opened ∘ (G.mirrorDraw bound).symm)
      (mirrorArea count (area u)) b K α threshold select
    have eq : (fun bits => (G.advance bound early late earlyMirror lateMirror prev area b K α threshold bits select).live u) =
        fun bits => after plan (reflectCoin bits) u := by
      funext bits
      rw [advance,ite_eq_right dir]
      rfl
    rw [eq,reflectFair_prob (fun bits => after plan bits u)]
    exact after_prob _ alive westKey

/-- The deterministic block containing a given site at a merger. -/
def mergerArea (a stage site : ℕ) : Set ℕ :=
  let width := a^stage
  Set.Ico ((site/width)*width) ((site/width+1)*width)

variable (grid : RankGrid h) {permit : ℝ} (permPos : 0 < permit) (permLe : permit ≤ 1)
  (cutPos : ∀ r ≤ h, 0 < grid.below r)

def atCutoff (r : ℕ) (valid : r ≤ h) : G.RankLaw (h:=h) :=
  grid.law (fun _ => permit) (fun _ => permPos) (fun _ => permLe) r
    (valid.trans (Nat.le_succ _)) (cutPos r valid)

/-- Evaluate all rounds before the final escape, starting from round
zero. There is one table of independent key bits and one common coin at
each stage. The bound `i < h` leaves the last merger for the final test. -/
def evaluate {count : ℕ} (bound : ∀ u, G.layer u < 3*count)
    (a K : ℕ) (β : ℕ → ℕ) (α : ℕ → ℕ → ℝ) (t : ℕ → ℝ)
    (select : CutSelector V slots) (bits : Fin h → Option V → Bool) : (i : ℕ) → i < h → GateFrame (h:=h) G
  | 0, ok => G.initialFrame (G.atCutoff grid permPos permLe cutPos 1 (Nat.succ_le_iff.mpr ok))
  | i+1, ok =>
    let old := evaluate bound a K β α t select bits i (Nat.lt_of_succ_lt ok)
    let earlier : i+1 ≤ h := ok.le
    let later : i+2 ≤ h := Nat.succ_le_iff.mpr ok
    G.advance bound
      (G.atCutoff grid permPos permLe cutPos (i+1) earlier)
      (G.atCutoff grid permPos permLe cutPos (i+2) later)
      ((G.reflect bound).atCutoff grid permPos permLe cutPos (i+1) earlier)
      ((G.reflect bound).atCutoff grid permPos permLe cutPos (i+2) later)
      old (fun u => mergerArea a (i+1) (G.site u)) (β i+3) K (α (i+1)) (t (i+1)/4)
      (bits ⟨i, Nat.lt_of_succ_lt ok⟩) select

/-- Every key opened by the evaluator has its permission and the current
rank pin, irrespective of previous structural outcomes. -/
theorem evaluate_raw {count : ℕ} (bound : ∀ u, G.layer u < 3*count)
    (a K : ℕ) (β : ℕ → ℕ) (α : ℕ → ℕ → ℝ) (t : ℕ → ℝ)
    (select : CutSelector V slots) (bits : Fin h → Option V → Bool) (i : ℕ) (ok : i < h)
    (x : G.RankDraw h) (g : V) (openKey : g ∈ (G.evaluate grid permPos permLe cutPos bound a K β α t select bits i ok).opened x) :
    i+1 ≤ (x (.inl g) : Fin (h+1)).val ∧ (x (.inr (G.siteName g)) : Bool) = true := by
  induction i with
  | zero => exact (Finset.mem_filter.mp openKey).2
  | succ i ih =>
    have newer := openKey
    simp only [evaluate] at newer
    have older := G.advance_open_subset bound _ _ _ _ _ _ _ _ _ _ _ select x newer
    refine ⟨?_,(ih (Nat.lt_of_succ_lt ok) older).2⟩
    unfold advance at newer
    split at newer
    · exact (Finset.mem_filter.mp newer).2.2
    · exact (Finset.mem_filter.mp newer).2.2

end HirschJournal.Marking.Board
