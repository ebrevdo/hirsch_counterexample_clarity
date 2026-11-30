import HirschJournal.GeometryFromTower
import HirschJournal.OrderedRowCounts

/-!
# The manuscript's geometric theorem from its one-scale lemma

The complete numerical scheduler supplies all actual row charges.
The terminal step constructs the ordinary vertex-distance
counterexample from the independent finite one-scale law.
-/

noncomputable section

namespace HirschJournal.StageBudget

open NativeStates
open Scheduler.Layout
open _root_.HirschJournal.Scheduler.Layout.Panel

/-- The authored count for the actual numerical compiler, with each
resource coordinate charged at most once as a module. -/
theorem query_row_count {r h : ℕ} (numbers : AccuracyNumbers r) (hr : 2 ≤ r) :
    QueryRowCount (h := h) numbers hr := by
  classical
  intro A finiteA H resource decCoord decLabel first q
  dsimp only
  intro owner unique mPos
  let C := Fin (4*Fintype.card numbers.labels*Fintype.card resource.Coord+1)
  let : Nonempty C := ⟨⟨0,by omega⟩⟩
  let ms := Mounted (C := C) resource first
  have listed : (allClients (h+2*H) resource.roots).Nodup := by
    rw [← Request.allNames_eq_layout]
    exact unique
  have names : (ms.map Prod.fst).Nodup :=
    mounted_client_nodup first (h+2*H) resource.roots (Placement.initial h H) listed
  have size : ms.length ≤ Fintype.card resource.Coord := by
    simpa only [Fintype.card_fin] using mounted_module_count_by_coordinates (Color := C) first
      (h+2*H) resource.roots (Placement.initial h H) listed
  exact q.completed_row_bound (budget := numbers.T) (ms := ms) first (ownerHeightOf ms) owner
    (fun grid => numbers.states _ grid) hr names (reaches_root first h H resource.roots) mPos size

/-- With one uniform numerical scheduler at each accuracy, the finite
geometric induction gives the exact manuscript proposition. -/
theorem manuscript_theorem_of_numbers
    (available : ∀ r ≥ 2, Nonempty (AccuracyNumbers r)) : ManuscriptTheorem := by
  apply manuscript_theorem_of_geometry
  intro k _ r hr
  obtain ⟨numbers⟩ := available r hr
  exact exact_geometry_at_accuracy numbers hr (fun _ => query_row_count numbers hr)

end HirschJournal.StageBudget
