import HirschJournal.GuardRows

/-!
# Installing all three windows in every triple (§3)

The labels below are the rows put into one color of the driver. There is one
pair of clock windows and one resource window for each of the Q disjoint
triples. The index on each row retains its input row and precisely its active
representative choices for the later support and row estimates.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.FixedPolygon.ColorLists

variable {C I Y R S : Type} [Fintype C] [Fintype I] [Fintype Y] [Nonempty I]

def clockIndex {Q : ℕ} (triple : Fin Q) (late : Bool) := 3*triple.val + (if late then 2 else 1)
def resourceIndex {Q : ℕ} (triple : Fin Q) := 3*triple.val + 3

theorem clockIndex_bounds {Q : ℕ} (triple : Fin Q) (late : Bool) :
    0 < clockIndex triple late ∧ clockIndex triple late ≤ 3*Q := by
  have := triple.isLt
  cases late <;> simp only [clockIndex,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem resourceIndex_bounds {Q : ℕ} (triple : Fin Q) :
    0 < resourceIndex triple ∧ resourceIndex triple ≤ 3*Q := by
  have := triple.isLt
  dsimp [resourceIndex]
  omega

variable (lists : ColorLists C I Y) (clock : R → BlockingRow C) (resource : S → BlockingRow I)

/-- §3. At each clock window we include the input inequalities and its cap;
a resource window contains only the projected resource inequalities. -/
abbrev WindowLabel (Q : ℕ) :=
  Σ t : Fin Q,
    (Σ late : Bool,
       (Σ r : R, ExpansionRows.Choices ((clockTarget late).packetWeights Q (clockIndex t late) lists.ε (clock r))
          (lists.clockPacket late).Entry) ⊕ (Option C × (Σ i, lists.Class i))) ⊕
    (Σ s : S, ExpansionRows.Choices (Target.resource.packetWeights Q (resourceIndex t) lists.ε (resource s))
      lists.resourcePacket.Entry)

def polygonRow (Q : ℕ)
    (cSmall : ∀ r, |4*lists.ε*(clock r).bound.linear 1| ≤ 1/8)
    (rSmall : ∀ r, |4*lists.ε*(resource r).bound.linear 1| ≤ 1/8) :
    WindowLabel lists clock resource Q → BlockingRow Y
  | ⟨t,.inl ⟨late,.inl ⟨r,choice⟩⟩⟩ =>
    (lists.clockPacket late).row (clockTarget late) (clockIndex_bounds t late).1
      (clockIndex_bounds t late).2 lists.ε (clock r) (cSmall r) choice
  | ⟨t,.inl ⟨late,.inr cap⟩⟩ =>
    lists.installedCap late (clockIndex_bounds t late).1 (clockIndex_bounds t late).2 cap
  | ⟨t,.inr ⟨r,choice⟩⟩ =>
    lists.resourcePacket.row .resource (resourceIndex_bounds t).1 (resourceIndex_bounds t).2
      lists.ε (resource r) (rSmall r) choice

/-- §3. Any outer point satisfying the installed rows reads a feasible point
of the full clock in either clock window of each triple. -/
theorem clock_feasible {Q : ℕ} (cSmall rSmall) (norm : ∀ r, (clock r).totalWeight = 1)
    {p : Point Y} (feas : Feasible (lists.polygonRow clock resource Q cSmall rSmall) p)
    (t : Fin Q) (late : Bool) :
    Feasible clock ((clockTarget late).read Q (clockIndex t late) ((lists.clockPacket late).minima p)
      (fun i => (lists.clockPacket late).minimum (.inl i) p) lists.ε) := by
  intro r
  apply ((lists.clockPacket late).all_rows_iff (clockTarget late) (clockIndex_bounds t late).1
    (clockIndex_bounds t late).2 lists.positive (clock r) (norm r) (cSmall r) p).mp
  exact fun c => feas ⟨t,.inl ⟨late,.inl ⟨r,c⟩⟩⟩

/-- §3. The third window of each triple reads all the projected resource rows. -/
theorem resource_feasible {Q : ℕ} (cSmall rSmall) (norm : ∀ r, (resource r).totalWeight = 1)
    {p : Point Y} (feas : Feasible (lists.polygonRow clock resource Q cSmall rSmall) p)
    (t : Fin Q) :
    Feasible resource (Target.resource.read Q (resourceIndex t) (lists.resourcePacket.minima p)
      (fun i => lists.resourcePacket.minimum (.inl i) p) lists.ε) := by
  intro r
  apply (lists.resourcePacket.all_rows_iff .resource (resourceIndex_bounds t).1
    (resourceIndex_bounds t).2 lists.positive (resource r) (norm r) (rSmall r) p).mp
  exact fun c => feas ⟨t,.inr ⟨r,c⟩⟩

end HirschJournal.FixedPolygon.ColorLists
