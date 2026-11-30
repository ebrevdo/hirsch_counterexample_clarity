import HirschJournal.NativeClassCount
import HirschJournal.HeightPanel
import HirschJournal.OrdinaryRowCounts
import HirschJournal.PositiveProbe

/-!
# Counting each authored scheduler row once (§6)

Child inequalities have already been authored at their own module.
Erasing that constructor from the current row index leaves exactly the
local row families counted in the manuscript table.
-/

noncomputable section

open scoped BigOperators

namespace HirschJournal.Scheduler

variable {L C K T S B : Type}

private def localRow (r : Row L C K T S B) (authored : ∀ b, r ≠ .child b) :
    Row L C K T S PEmpty :=
  match r with
  | .wFloor i => .wFloor i
  | .pFloor i => .pFloor i
  | .pLink i => .pLink i
  | .fLink i c => .fLink i c
  | .gLink i c => .gLink i c
  | .fFloor i c => .fFloor i c
  | .gFloor i c => .gFloor i c
  | .yFloor k c => .yFloor k c
  | .fPair i c => .fPair i c
  | .gPair i c => .gPair i c
  | .yPair k c => .yPair k c
  | .price t => .price t
  | .signal t => .signal t
  | .child b => False.elim (authored b rfl)

private def ofLocalRow : Row L C K T S PEmpty → Row L C K T S B
  | .wFloor i => .wFloor i
  | .pFloor i => .pFloor i
  | .pLink i => .pLink i
  | .fLink i c => .fLink i c
  | .gLink i c => .gLink i c
  | .fFloor i c => .fFloor i c
  | .gFloor i c => .gFloor i c
  | .yFloor k c => .yFloor k c
  | .fPair i c => .fPair i c
  | .gPair i c => .gPair i c
  | .yPair k c => .yPair k c
  | .price t => .price t
  | .signal t => .signal t
  | .child b => nomatch b

private theorem ext_localRow {r q : Row L C K T S B}
    (hr : ∀ b, r ≠ .child b) (hq : ∀ b, q ≠ .child b)
    (equal : localRow r hr = localRow q hq) : r = q := by
  have same : ofLocalRow (B := B) (localRow r hr) = ofLocalRow (B := B) (localRow q hq) :=
    congrArg (ofLocalRow (B := B)) equal
  have reduce (r : Row L C K T S B) (h : ∀ b, r ≠ .child b) : ofLocalRow (B := B) (localRow r h) = r := by
    cases r <;> first | rfl | exact False.elim (h _ rfl)
  rwa [reduce,reduce] at same

namespace Layout.Panel

variable {Client Alpha P : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Nonempty L] [Fintype C] [Fintype T] [Fintype P]
variable {ms : List (ModulePlacement Client L C Alpha)}
variable (panel : Panel (T := T) (P := P) ms) (fallback : L)
variable (unique : (ms.map Prod.fst).Nodup)
variable (attach : ∀ m ∈ ms, ∃ root ∈ ms, ∃ path, AttachmentChain ms m root path)

omit [Fintype Client] [Nonempty L] [Fintype P] in
private theorem leaf_row_count (p : P) (j : AtHeight (ms := ms) 0) :
    Fintype.card (panel.LocalRow fallback 0 p j) ≤ 3*Fintype.card C := by
  have bound : Fintype.card (panel.LocalRow fallback 0 p j) ≤ Fintype.card (C × Option Bool) :=
    Fintype.card_le_of_injective (fun r : panel.LocalRow fallback 0 p j => (r.val : C × Option Bool))
      Subtype.val_injective
  simpa [Fintype.card_prod, Fintype.card_option, Nat.mul_comm] using bound

omit [Fintype Client] [Fintype P] in
include unique attach in
set_option maxHeartbeats 300000 in
private theorem positive_row_count (p : P) (h : ℕ) (j : AtHeight (ms := ms) (h+1))
    (m : ℕ) (mpos : 1 ≤ m) (number : ms.length ≤ m) :
    Fintype.card (panel.LocalRow fallback (h+1) p j) ≤
      Fintype.card (panel.S p) + (13*Fintype.card L+Fintype.card T)*(Fintype.card C*m+2)^2 := by
  classical
  let node := ms[j.val]
  let child := childSlice fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) node h
  let K := ParentSlice.ChildClasses child
  let B := ParentSlice.ChildRows child
  let native := panel.nativeAt fallback (h+1) p j
  let : Fintype native.Class := native.classFinite
  let into (k : K) : native.Class := .inr k
  have injective : Function.Injective into := Sum.inr_injective
  let : Fintype K := Fintype.ofInjective into injective
  have chosenClassBound : Fintype.card K ≤ 2*Fintype.card L*m := calc
    _ ≤ Fintype.card native.Class := Fintype.card_le_of_injective into injective
    _ ≤ 2*Fintype.card L*ms.length := native_actual_class_count fallback ms (panel.time p) panel.slope
      (panel.probes p) (panel.load p) unique attach (h+1) node (List.get_mem ms j.val) j.property
    _ ≤ _ := Nat.mul_le_mul_left _ number
  let original (r : panel.LocalRow fallback (h+1) p j) : Row L C K T (panel.S p) B := r.val
  have keeps (r : panel.LocalRow fallback (h+1) p j) (b : B) : original r ≠ .child b := by
    intro e
    have prop := r.property
    let inherited : native.Row := by
      change Row L C K T (panel.S p) B
      exact .child b
    have eq : r.val = inherited := e
    rw [eq] at prop
    exact prop
  let rename (r : panel.LocalRow fallback (h+1) p j) := localRow (original r) (keeps r)
  have count := Fintype.card_le_of_injective rename (fun a b e =>
    Subtype.ext (ext_localRow (keeps a) (keeps b) e))
  rw [row_index_count] at count
  have pairs : Fintype.card (ColorPair C) ≤ (Fintype.card C)^2 := by
    simpa only [Fintype.card_prod,pow_two] using Fintype.card_subtype_le (fun p : C × C => p.1 ≠ p.2)
  apply count.trans
  have a := ordinary_rows_at_probe (B := Fintype.card C) (T := Fintype.card T) mpos chosenClassBound
  have b := Nat.mul_le_mul_left (2*Fintype.card L+Fintype.card K) pairs
  simp only [Fintype.card_pempty,add_zero]
  omega

variable {signal ordinary m : ℕ}

omit [Fintype Client] [Fintype P] in
include unique attach in
/-- At a probe, all authored rows of one module fit the signal budget
and the ordinary quadratic table entry, with the actual finite labels. -/
theorem local_row_budget (mpos : 1 ≤ m) (number : ms.length ≤ m)
    (signalBound : ∀ p, Fintype.card (panel.S p) ≤ signal)
    (ordinaryEnough : 13*Fintype.card L+Fintype.card T ≤ ordinary)
    (height : ℕ) (p : P) (j : AtHeight (ms := ms) height) :
    Fintype.card (panel.LocalRow fallback height p j) ≤
      signal+ordinary*(Fintype.card C*m+2)^2 := by
  cases height with
  | zero =>
    have labelPos : 1 ≤ Fintype.card L := Fintype.card_pos_iff.mpr inferInstance
    have ord : 3 ≤ ordinary := by omega
    apply (leaf_row_count panel fallback p j).trans
    have one : 1 ≤ Fintype.card C*m+2 := by omega
    have cBound : Fintype.card C ≤ (Fintype.card C*m+2)^2 :=
      ((Nat.le_mul_of_pos_right _ mpos).trans (Nat.le_add_right _ _)).trans
        (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ one)
    exact (Nat.mul_le_mul ord cBound).trans (Nat.le_add_left _ _)
  | succ h =>
    exact (positive_row_count panel fallback unique attach p h j m mpos number).trans
      (Nat.add_le_add (signalBound p) (Nat.mul_le_mul_right _ ordinaryEnough))

end Layout.Panel
end HirschJournal.Scheduler
