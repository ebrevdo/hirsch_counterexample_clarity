import HirschJournal.SubtreeOutputs
import HirschJournal.RowOwnership

/-!
# Lower-height translations in the ordinary rows

When compiling a height, its descendants are already physical and the
owner's coordinates are still native. The added contribution to each Y
reading is exactly the affine offset already subtracted from its local
floor and pair bounds.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha T S : Type} [DecidableEq Client]
variable [Fintype L] [Fintype C] [Fintype T] [Fintype S]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C Alpha → LevelSlice L C T S)

local notation "Name" => coordinateNames fallback ms time slope probes load
local notation "Native" => nativeSlice fallback ms time slope probes load

/-- The shifts already performed before the next height is compiled. -/
def priorShift (shift : ℕ → ℝ) (height t : ℕ) : ℝ :=
  if t < height then shift t else 0

/-- A native subtree already below the compiled height sees the same
coordinate translations as it does in the physical whole system. -/
theorem prior_shift_agrees {height next : ℕ} (below : height < next)
    {m : ModulePlacement Client L C Alpha} (hm : m ∈ ms) (hh : m.2.height = height)
    (ownerHeight : Client → ℕ) (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (shift : ℕ → ℝ) :
    shiftVector ownerHeight (priorShift shift next) ∘ (Name) height m =
      shiftVector ownerHeight shift ∘ (Name) height m := by
  funext i
  obtain ⟨n,hn,hname,depth,hAncestor⟩ :=
    coordinate_names_owner fallback ms time slope probes load height m hm hh i
  have hDepth := hAncestor.height
  have hbefore : ownerHeight (((Name) height m i).1) < next := by
    rw [hname, owner n hn]
    omega
  generalize hcoord : (Name) height m i = coord at hbefore ⊢
  obtain ⟨client,slot⟩ := coord
  cases slot <;> simp [Function.comp_apply, hcoord, shiftVector, priorShift, hbefore]

/-- The physical contribution inherited from all completed heights to
one child reading. -/
theorem inherited_shift_value
    {height next : ℕ} (below : height < next)
    {m : ModulePlacement Client L C Alpha} (hm : m ∈ ms) (hh : m.2.height = height)
    (ε shift : ℕ → ℝ) (ownerHeight : Client → ℕ) (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (scale : ∀ n ∈ ms, 0 < n.2.height → (load n).data.ε = ε n.2.height)
    (childShift : ∀ n ∈ ms, 0 < n.2.height → (load n).data.childShift = shift (n.2.height - 1))
    (k : ((Native) height m).Class) (c : C) :
    ((Native) height m).output k c
      (shiftVector ownerHeight (priorShift shift next) ∘ (Name) height m) =
      shift height + ((Native) height m).offset k c := by
  rw [prior_shift_agrees fallback ms time slope probes load below hm hh ownerHeight owner shift]
  rw [native_output_normal fallback ms time slope probes load ε height m hm hh scale k c]
  rw [propagated_shift, direct_shift]
  exact native_output_offset fallback ms time slope probes load ε shift ownerHeight
    height m hm hh owner scale childShift k c

/-- The completed lower heights contribute the native affine offset
to a propagated parent output, and contribute zero to the parent's price. -/
theorem lower_translation_y
    (height : ℕ) {m : ModulePlacement Client L C Alpha} (hm : m ∈ ms) (hh : m.2.height = height+1)
    (ε shift : ℕ → ℝ) (ownerHeight : Client → ℕ) (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (scale : ∀ n ∈ ms, 0 < n.2.height → (load n).data.ε = ε n.2.height)
    (childShift : ∀ n ∈ ms, 0 < n.2.height → (load n).data.childShift = shift (n.2.height - 1))
    (j : Fin (children ms m.1 height).length)
    (k : ((Native) height ((children ms m.1 height).get j)).Class) (c : C) :
    ((Native) (height+1) m).output (.inr ⟨j,k⟩) c
      (shiftVector ownerHeight (priorShift shift (height+1)) ∘ (Name) (height+1) m) =
      ((Native) (height+1) m).offset (.inr ⟨j,k⟩) c := by
  let child := (children ms m.1 height).get j
  let label := (child.2.parent.map Prod.snd).getD fallback
  have hc := mem_children_iff.mp (List.get_mem (children ms m.1 height) j)
  have hh' : (load m).data.childShift = shift height := by
    have he := childShift m hm (by omega)
    rwa [hh, Nat.add_sub_cancel] at he
  change priceNormal m.1 label (shiftVector ownerHeight (priorShift shift (height+1))) +
      (load m).data.ε * ((Native) height child).output k c
        (shiftVector ownerHeight (priorShift shift (height+1)) ∘ (Name) height child) =
    (load m).data.ε * ((load m).data.childShift + ((Native) height child).offset k c)
  rw [price_shift, owner m hm, hh]
  simp only [priorShift, lt_irrefl, ite_false, zero_add]
  rw [inherited_shift_value fallback ms time slope probes load (Nat.lt_succ_self height)
    hc.1 hc.2.1 ε shift ownerHeight owner scale childShift, hh']

end HirschJournal.Scheduler.Layout
