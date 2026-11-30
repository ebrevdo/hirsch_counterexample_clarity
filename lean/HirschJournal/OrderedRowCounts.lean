import HirschJournal.TowerRowCounts
import HirschJournal.OrderedNumericTower

/-!
# Author counts of the complete numerical scheduler (§6)

The actual padded signal index has exactly the published uniform
capacity. The dependent local classes count against the true
resource module occurrences. Each height contributes those rows once
per physical probe, with no duplication from its descendant charts.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout.Panel

open NativeStates Numerics

variable {sites h r b budget : ℕ} {C Index : Type}
variable [Fintype C] [Nonempty C] [Fintype Index]
variable {Client A : Type} [Fintype Client] [DecidableEq Client]
local notation "Label" => NativeStates.Label Index r (evaluationAlphabet r b)
local notation "Price" => Numerics.Test (Fin sites) Index r
variable [Nonempty (NativeStates.Label Index r (evaluationAlphabet r b))]
variable {ms : List (ModulePlacement Client (NativeStates.Label Index r (evaluationAlphabet r b)) C A)}
variable (q : QueryGeometry sites h C)
variable (fallback : NativeStates.Label Index r (evaluationAlphabet r b)) (ownerHeight : Client → ℕ)
variable (owner : ∀ m ∈ ms, ownerHeight m.1 = m.2.height)
variable {code : SiteCode (Fin sites) r (evaluationAlphabet r b)}
variable (supplies : ∀ {layers : ℕ} (grid : OrderedGrid sites layers),
  Nonempty (OrderedStates (n := layers) (T := budget) Index (grid.microSite q.base) code))

local notation "Author" => q.completed (budget := budget) fallback ownerHeight owner supplies

/-- The actual recursive compiler counts each authored probe-module
row, including every duplicate numerical signal label. -/
theorem QueryGeometry.completed_countsRows (hr : 2 ≤ r) :
    (Author hr).data.built.countsRows := by
  unfold QueryGeometry.completed
  apply compileScheduled_countsRows

/-- The ordinary part of the actual exact scheduler has the
polynomial cap passed to `invocation_of_compiled_scheduler`. -/
theorem QueryGeometry.completed_row_bound (hr : 2 ≤ r)
    (unique : (ms.map Prod.fst).Nodup)
    (attach : ∀ m ∈ ms, ∃ root ∈ ms, ∃ path, AttachmentChain ms m root path)
    {m : ℕ} (mpos : 1 ≤ m) (count : ms.length ≤ m) :
    Fintype.card (Author hr).data.built.stage.stage.installed.Row ≤ sites^h *
      (Fintype.card C * m * (signalCap budget (Fintype.card Label) +
        (13*Fintype.card Label+Fintype.card Price)*(Fintype.card C*m+2)^2)) := by
  let built := (Author hr).data.built
  let panel := (q.shape (ms := ms) (Index := Index) (r := r) (b := b) budget).withLoad built.load
  let bound := signalCap budget (Fintype.card Label) +
    (13*Fintype.card Label+Fintype.card Price)*(Fintype.card C*m+2)^2
  have localBound (level : ℕ) (p : ProbeIndex sites h C) (j : AtHeight (ms := ms) level) :
      Fintype.card (panel.LocalRow fallback level p j) ≤ bound := by
    apply panel.local_row_budget fallback unique attach mpos count ?_ le_rfl
    intro p
    change Fintype.card (Fin (signalCap budget (Fintype.card Label))) ≤ _
    rw [Fintype.card_fin]
  calc
    _ ≤ Fintype.card (ProbeIndex sites h C) * ms.length * bound :=
      built.rows_le_of_local (q.completed_countsRows fallback ownerHeight owner supplies hr) bound localBound
    _ ≤ Fintype.card (ProbeIndex sites h C) * m * bound :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ count)
    _ = sites^h * (Fintype.card C * m * bound) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      ac_rfl

end HirschJournal.Scheduler.Layout.Panel
