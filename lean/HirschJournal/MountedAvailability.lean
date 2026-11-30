import HirschJournal.BuiltStage
import HirschJournal.LocalAuthoredAncestry

/-!
# Choosing actual module names and a represented client

Each viable restriction retains more coordinates than the transverse
allowance permits. It follows that the full input's
root list is nonempty, so the scheduler has a represented client
before its finite physical red lists are built.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

variable {allowance : ℕ}

open SupportCount

variable {Client L C A : Type} [DecidableEq L] [Fintype L] [Fintype A]

def ownerHeightOf (ms : List (ModulePlacement Client L C A)) (i : Client) : ℕ := by
  classical
  exact if chosen : ∃ m ∈ ms, m.1 = i then (Classical.choose chosen).2.height else 0

omit [DecidableEq L] [Fintype L] [Fintype A] in
theorem ownerHeightOf_eq (ms : List (ModulePlacement Client L C A)) (unique : (ms.map Prod.fst).Nodup)
    (m : ModulePlacement Client L C A) (hm : m ∈ ms) : ownerHeightOf ms m.1 = m.2.height := by
  classical
  have chosen : ∃ k ∈ ms, k.1 = m.1 := ⟨m,hm,rfl⟩
  unfold ownerHeightOf
  rw [dite_eq_left chosen]
  obtain ⟨here,same⟩ := Classical.choose_spec chosen
  exact congrArg (fun k => k.2.height) (List.inj_on_of_nodup_map unique here hm same)

variable {h H : ℕ}

theorem represented_nonempty_of_moreThan (resource : System (Letter L A) (h+2*H)) (first : L)
    (many : resource.MoreThan allowance) : Nonempty (RepresentedClient (Mounted (C := C) resource first)) := by
  classical
  have nonempty : resource.roots ≠ [] := by
    intro empty
    have viable : Viable resource.roots (∅ : Set resource.Coord) := by simp [Viable,empty]
    have zero : Fintype.card ↥(∅ : Set resource.Coord) = 0 := Fintype.card_of_isEmpty
    have impossible := many (∅ : Set resource.Coord) viable
    omega
  have someRoot : ∃ root, root ∈ resource.roots :=
    List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨node,hn⟩ := someRoot
  let ms := Mounted (C := C) resource first
  let m : ModulePlacement resource.Coord L C A := (clientOf (h+2*H) node, Placement.initial h H)
  have hm : m ∈ ms := mem_modules hn
  obtain ⟨j,hj⟩ := List.get_of_mem hm
  let cls : LocalClasses L ms[j].2.height :=
    if he : ms[j].2.height = 0 then cast (congrArg (LocalClasses L) he).symm ()
    else cast (congrArg (LocalClasses L) (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero he))) (false,first)
  let r : ProducedClass ms := ⟨j,cls⟩
  exact ⟨⟨(origin ms r).1,r,rfl⟩⟩

/-- §2 specializes the root-count argument to the two-direction allowance. -/
theorem represented_nonempty_of_three (resource : System (Letter L A) (h+2*H)) (first : L)
    (three : resource.Three) : Nonempty (RepresentedClient (Mounted (C := C) resource first)) :=
  represented_nonempty_of_moreThan (allowance := 2) resource first three

end HirschJournal.Scheduler.Layout
