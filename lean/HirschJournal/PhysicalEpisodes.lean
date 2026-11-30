import HirschJournal.PassageSelection
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Cast.Order

/-!
# One physical input for all probe overlaps (§§2, 3, 6)

Each rational probe contributes an early and a late episode strictly inside its
two overlaps. The disjoint probe bands make all these episodes disjoint. Ordering
their left endpoints yields the one list assigned to the next physical system.
-/

noncomputable section

namespace HirschJournal

/-- §2. Each prescribed episode has positive rational width and lies inside the slab. -/
structure Episode where
  left : ℚ
  right : ℚ
  positive : 0 < left
  width : left < right
  interior : right < 1

namespace Episode

/-- §2. Our episode lists are labeled and pairwise separated, so any enumeration
can be sorted by left endpoint without changing the physical times. -/
def Separated {I : Type*} (ep : I → Episode) : Prop := Pairwise fun i j =>
  (ep i).right < (ep j).left ∨ (ep j).right < (ep i).left

def passage (e : Episode) : Passage := ⟨e.left, e.right, by exact_mod_cast e.width⟩

/-- §§2, 3. "One system on the combined list" uses the same labeled episodes,
with their endpoints preserved. Only their order is chosen. -/
theorem ordered_list {I : Type*} [Fintype I] (episodes : I → Episode)
    (sep : ∀ i j, i ≠ j → (episodes i).right < (episodes j).left ∨
      (episodes j).right < (episodes i).left) :
    ∃ order : Fin (Fintype.card I) ≃ I, ∀ i j, i < j →
      (episodes (order i)).right < (episodes (order j)).left := by
  classical
  let start i := (episodes i).left
  have inj : Function.Injective start := by
    intro i j eq
    by_contra ne
    rcases sep i j ne with h | h
    · exact ((episodes i).width.trans h).ne eq
    · exact ((episodes j).width.trans h).ne eq.symm
  let starts := Finset.univ.image start
  have count : starts.card = Fintype.card I := Finset.card_image_of_injective _ inj
  let sorted := starts.orderIsoOfFin count
  let internal (i : I) : starts := ⟨start i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have onto : Function.Surjective internal := by
    intro x
    obtain ⟨i, _, eq⟩ := Finset.mem_image.mp x.property
    exact ⟨i,Subtype.ext eq⟩
  let name := Equiv.ofBijective internal ⟨fun _ _ eq => inj (congrArg Subtype.val eq),onto⟩
  let order := sorted.toEquiv.trans name.symm
  have value (i) : start (order i) = (sorted i).val := congrArg Subtype.val (name.apply_symm_apply _)
  refine ⟨order, fun i j lt => ?_⟩
  have earlier : start (order i) < start (order j) := by
    rw [value,value]; exact sorted.strictMono lt
  obtain right | left := sep (order i) (order j) (order.injective.ne lt.ne)
  · exact right
  · exact ((episodes (order j)).width.trans (left.trans earlier)).false.elim

end Episode

/-- §3. Rational probe bands lie strictly inside the slab and are pairwise disjoint.
An index may carry both the parent-episode label and its color. -/
structure ProbeBands (I : Type*) where
  center : I → ℚ
  width : ℚ
  positive : 0 < width
  leftInside : ∀ i, 0 < center i - 3*width
  rightInside : ∀ i, center i + 3*width < 1
  separated : ∀ i j, i ≠ j → center i + 3*width < center j - 3*width ∨
    center j + 3*width < center i - 3*width

namespace ProbeBands

variable {I : Type*} (bands : ProbeBands I)

/-- §3. Take the middle half of the overlap on each side of the probe. -/
def physical (i : I) (late : Bool) : Episode where
  left := if late then bands.center i + 3*bands.width/2 else bands.center i - 5*bands.width/2
  right := if late then bands.center i + 5*bands.width/2 else bands.center i - 3*bands.width/2
  positive := by cases late <;> dsimp <;> linarith [bands.leftInside i, bands.positive]
  width := by cases late <;> dsimp <;> linarith [bands.positive]
  interior := by cases late <;> dsimp <;> linarith [bands.rightInside i, bands.positive]

theorem within_band (i : I) (side : Bool) :
    bands.center i - 3*bands.width < (bands.physical i side).left ∧
      (bands.physical i side).right < bands.center i + 3*bands.width := by
  cases side <;> dsimp [physical] <;> constructor <;> linarith [bands.positive]

/-- §3. The episodes can be used in the early and late alternatives of the
passage selection theorem, respectively. -/
theorem in_overlaps (i : I) :
    (bands.physical i false).passage.interval ⊆
      Set.Icc ((bands.center i : ℝ) - 3*(bands.width:ℝ)) (bands.center i - bands.width) ∧
    (bands.physical i true).passage.interval ⊆
      Set.Icc ((bands.center i : ℝ) + bands.width) (bands.center i + 3*(bands.width:ℝ)) := by
  have hw : (0:ℝ) < bands.width := by exact_mod_cast bands.positive
  constructor <;> rintro t ⟨hl,hr⟩ <;>
    dsimp [Episode.passage, physical] at hl hr <;> push_cast at hl hr <;>
    constructor <;> linarith

theorem separated_physical (i j : I × Bool) (ne : i ≠ j) :
    (bands.physical i.1 i.2).right < (bands.physical j.1 j.2).left ∨
      (bands.physical j.1 j.2).right < (bands.physical i.1 i.2).left := by
  obtain ⟨i,side⟩ := i
  obtain ⟨j,other⟩ := j
  by_cases same : i = j
  · subst j
    cases side <;> cases other
    · exact (ne rfl).elim
    · left; dsimp [physical]; linarith [bands.positive]
    · right; dsimp [physical]; linarith [bands.positive]
    · exact (ne rfl).elim
  · obtain before | after := bands.separated i j same
    · exact Or.inl ((bands.within_band i side).2.trans (before.trans (bands.within_band j other).1))
    · exact Or.inr ((bands.within_band j other).2.trans (after.trans (bands.within_band i side).1))

/-- §§2, 3 and 6. All colors and parent episodes share one physical list,
containing exactly two episodes per probe. -/
theorem one_physical_list [Fintype I] :
    ∃ order : Fin (Fintype.card I * 2) ≃ (I × Bool), ∀ i j, i < j →
      (bands.physical (order i).1 (order i).2).right <
        (bands.physical (order j).1 (order j).2).left := by
  have size : Fintype.card (I × Bool) = Fintype.card I * 2 := by rw [Fintype.card_prod, Fintype.card_bool]
  rw [← size]
  exact Episode.ordered_list (fun p : I × Bool => bands.physical p.1 p.2)
    (bands.separated_physical)

end ProbeBands
end HirschJournal
