import HirschJournal.Stages
import HirschJournal.Normalize
import HirschJournal.UniformBudget

/-!
# The actual initial stage and its request invariant (§§2, 6)

For any list of prescribed episodes take the midpoint of each as a mark.
The three initial trees hence give a system of cost one with the claimed
number of rows. At every subsequent physical join the three required
coordinates are inherited from the physical input.
-/

noncomputable section

open Set

namespace HirschJournal.System

variable {Γ : Type} {h : ℕ}

/-- §2. The dimension test requires at least three coordinates in every viable set. -/
def Three (s : System Γ h) := ∀ (U : Set s.Coord) [Fintype U], Viable s.roots U → 3 ≤ Fintype.card U

theorem initial_three (Γ : Type) [Fintype Γ] (h : ℕ) (marks : Finset ℝ) :
    (initial Γ h marks).Three := by
  intro U finite viable
  change Set (Fin 3 × InitialFloor.Word Γ h) at U
  let _ : Fintype U := finite
  exact InitialFloor.three_retained viable

/-- §3. A viable set in a joined system contains the renamed viable physical
coordinates. Their cardinality gives the invariant for the next application. -/
theorem join_three (driver physical : System Γ h) (three : physical.Three) : (driver.join physical).Three := by
  classical
  intro U _ viable
  let e : physical.Coord → (driver.join physical).Coord := Sum.inr
  let V := e ⁻¹' U
  have served : Viable physical.roots V := by
    intro r h
    apply (Request.serves_rename e U r).mp
    exact viable _ (List.mem_append_right _ (List.mem_map_of_mem h))
  let push (v : V) : U := ⟨e v.val,v.property⟩
  have inj : Function.Injective push := fun _ _ eq =>
    Subtype.ext (Sum.inr_injective (congrArg Subtype.val eq))
  exact (three V served).trans (Fintype.card_le_of_injective push inj)

theorem normalized_three (s : System Γ h) (three : s.Three) : s.normalized.Three := three

/-- §2. No episode is missed when two labels happen to have the same midpoint. -/
def episodeMarks {n : ℕ} (ep : Fin n → Episode) : Finset ℝ :=
  Finset.univ.image (fun i => (((ep i).left : ℝ) + (ep i).right)/2)

theorem marks_inside {n : ℕ} (ep : Fin n → Episode) (i : Fin n) :
    ∃ m ∈ episodeMarks ep, (ep i).left < m ∧ m < (ep i).right := by
  refine ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i),?_⟩
  have width : ((ep i).left : ℝ) < (ep i).right := by exact_mod_cast (ep i).width
  constructor <;> linarith

/-- §6. The actual rows of stage zero are indexed by one word in one of three
trees, together with one affine arm or the horizontal base arm. -/
theorem initial_stage (Γ : Type) [Fintype Γ] (h : ℕ) {n : ℕ} (ep : Fin n → Episode) :
    ∃ s : System Γ h, s.Three ∧ s.Hard ep 1 ∧
      Fintype.card s.Row ≤ 3 * Fintype.card (InitialFloor.Word Γ h) * (n+1) := by
  classical
  let marks := episodeMarks ep
  have count : marks.card ≤ n := Finset.card_image_le.trans (by simp)
  refine ⟨initial Γ h marks,initial_three Γ h marks,initial_hard Γ h marks ep (marks_inside ep),?_⟩
  change Fintype.card ((Fin 3 × InitialFloor.Word Γ h) × Option (↑marks)) ≤ _
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_coe]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right count 1)

end HirschJournal.System
