import HirschJournal.TipQueries
import HirschJournal.WitnessCompilation

/-!
# Structural survival on the physical terms (Appendix A.5)

The prediction for a micro node is the conjunction of the retention tests
at its successive directional keys. Each key can already be read when
the witness lists for the node itself are being compiled.
-/

noncomputable section
open Classical

namespace HirschJournal.NativeStates.TermLegs

open HirschJournal.Marking Board
open HirschJournal.AppendixA2

variable {n L slots cap h : ℕ} {w : Block n L} (B : Boundaries w) (S : GateSettings h)

/-- The depth and the structural bits jointly specify all survival decisions. -/
structure Structural (sites slots cap h : ℕ) where
  depth : Fin (4*cap)
  bits : Fin h → Option (Table sites slots cap) → Bool

instance structuralFintype (L slots cap h : ℕ) : Fintype (Structural L slots cap h) := by
  letI : DecidableEq (Option (Table L slots cap)) := Classical.typeDecidableEq _
  letI : Fintype (Option (Table L slots cap) → Bool) := inferInstance
  exact Fintype.ofEquiv (Fin (4*cap) × (Fin h → Option (Table L slots cap) → Bool))
    ⟨fun z => ⟨z.1,z.2⟩,fun x => (x.depth,x.bits),fun _ => rfl,fun _ => rfl⟩

variable (last : Fin h) (x : Structural L slots cap h)
  (a : Node n) (keep : Bool → Node n → Bool)

/-- The first `i` mergers, evaluated at the node's own directional keys. -/
def Boundaries.survivalThrough (i : ℕ) (hi : i<h) : Prop :=
  Boundaries.micro w a.layer ∧ ∀ k, (hk : k < i) →
    let d := !(GateSettings.direction x.bits k (by omega))
    let v := (straight (Boundaries.micro w) d a.term).key
    B.readTip keep x.depth (S.room (sites:=L) (k+1))
      (fun T u => S.keyQuery table_bound x.bits T k (by omega) u) v

def Boundaries.predict {Ω : Type} (structureOf : Ω → Structural L slots cap h)
    (v : Node n) (earlier : Bool → Node n → Bool) (o : Ω) : Prop :=
  B.survivalThrough S (structureOf o) v earlier last.val last.isLt

/-- The physical naming map recovers the site's actual layer. -/
theorem tag_layer {V : Type} [Fintype V] (G : Board V slots) (bounded : ∀ u, G.layer u < 3*L)
    (d : Fin (4*cap)) (u : V) : tableLayer (G.tag cap bounded d u) = G.layer u := by
  simp only [Board.tag,tableLayer,HirschJournal.FiniteNames.firstField_name,Board.boundedLabel]

theorem GateSettings_room_mono (a b : ℕ) (ab : a ≤ b) : S.room (sites:=L) a ≤ S.room (sites:=L) b := by
  induction ab with
  | refl => rfl
  | step prev ih => exact ih.trans (Nat.le_add_left _ _)

variable {ι : Type} [Fintype ι] {State : ι → Type} [∀ i, Fintype (State i)] (law : Pins ι State)
  (ε : ℝ) (structureOf : Pins.Draw State → Structural L slots cap h)

def Boundaries.witnessData := compileWitnesses (Boundaries.micro w) law ε (B.predict S last structureOf)

def Boundaries.fullKeep (d : Bool) (v : Node n) :=
  (B.witnessData S last law ε structureOf v).keep d

/-- A width-independent slot budget for the actual shared survival rule. -/
theorem Boundaries.fullBudget (positive : 0<ε) (room : 1 ≤ ε*(slots:ℝ)) :
    ListBudget (Boundaries.micro w) (B.fullKeep S last law ε structureOf) slots := by
  let ev := fun b => (B.witnessData S last law ε structureOf b).survives
  have eq : B.fullKeep S last law ε structureOf = retained (Boundaries.micro w) law ev ε := by
    funext dir b
    exact compiled_keep (Boundaries.micro w) law ε _ b dir
  rw [eq]
  exact retained_slots (Boundaries.micro w) law ev ε positive room

/-- Unfold only the first call of the descendant-first recursion. -/
theorem Boundaries.survives_eq (a : Node n) (o : Pins.Draw State) :
    (B.witnessData S last law ε structureOf a).survives o ↔
      B.predict S last structureOf a (fun dir b =>
        if mass b.term < mass a.term then B.fullKeep S last law ε structureOf dir b else false) o := by
  let earlier := fun b : Node n =>
    if mass b.term < mass a.term then B.witnessData S last law ε structureOf b
    else (⟨fun _ => False,fun _ => false⟩ : WitnessData (Pins.Draw State))
  have eq : (fun dir b => (earlier b).keep dir) =
      fun dir b => if mass b.term < mass a.term then B.fullKeep S last law ε structureOf dir b else false := by
    funext dir b
    by_cases small : mass b.term < mass a.term <;> simp [earlier,small,fullKeep]
  conv_lhs => unfold witnessData; rw [compileWitnesses]
  change B.predict S last structureOf a (fun dir b => (earlier b).keep dir) o ↔ _
  rw [eq]

end HirschJournal.NativeStates.TermLegs
