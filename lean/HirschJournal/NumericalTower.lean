import HirschJournal.FrozenNumbers
import HirschJournal.PanelTower

/-!
# Bottom-up assembly preserves the numerical vertex proof

Once the local vertex hypotheses have been checked at their genuine
positive module height, future scalar choices leave those dependent
proofs valid. The finished tower carries a witness for every intended
probe, module and allowed array of raises at its own output floors.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout.Panel

variable {Client L C Alpha T P Site Bundle : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype P]
variable {ms : List (ModulePlacement Client L C Alpha)}
variable {shape : Panel (T := T) (P := P) ms} {fallback : L} {ownerHeight : Client → ℕ}

/-- The full local vertex data associated to the already installed
positive heights of an exact scheduler panel. -/
structure NumericalPrefix (Site Bundle : Type) (shape : Panel (T := T) (P := P) ms)
    (fallback : L) (ownerHeight : Client → ℕ) (depth : ℕ) where
  built : Prefix shape fallback ownerHeight depth
  numbers : ∀ p h m, m ∈ ms → m.2.height = h+1 → h+1 < depth → ∀ raises,
    Nonempty (PositiveParameters (Site := Site) (Bundle := Bundle)
      (nodeData fallback ms (shape.time p) shape.slope (shape.probes p) (built.load p) m h raises))

def LeafAuthor.startNumerical (leaf : LeafAuthor shape ownerHeight) :
    NumericalPrefix Site Bundle shape fallback ownerHeight 1 :=
  ⟨leaf.start,fun _ _ _ _ _ impossible => False.elim (by omega)⟩

variable {height : ℕ}
variable (old : NumericalPrefix Site Bundle shape fallback ownerHeight (height+1))

/-- Inputs for one positive height. The new data have already been
chosen using the frozen predecessor's actual shift. -/
structure NumericalAuthor where
  install : PositiveAuthor old.built
  numbers : ∀ p m, m ∈ ms → m.2.height = height+1 → ∀ raises,
    Nonempty (PositiveParameters (Site := Site) (Bundle := Bundle)
      (nodeData fallback ms (shape.time p) shape.slope (shape.probes p) (install.load p) m height raises))

variable {old}

/-- Install one height and carry forward its own newly proved numerical
data along with the equally valid hypotheses of the earlier levels. -/
def NumericalAuthor.next (step : NumericalAuthor old) :
    NumericalPrefix Site Bundle shape fallback ownerHeight (height+2) where
  built := step.install.next
  numbers := by
    intro p j m hm hh before
    by_cases h : j = height
    · subst j
      exact step.numbers p m hm hh
    · have lower : j+1 < height+1 := by omega
      have agree : ∀ n ∈ ms, n.2.height ≤ j+1 → old.built.load p n = step.install.load p n :=
        fun n hn hn' => step.install.agreed p n hn (hn'.trans_lt lower)
      exact (freeze_numbers (Site := Site) (Bundle := Bundle) fallback ms (shape.time p) shape.slope
        (shape.probes p) (old.built.load p) (step.install.load p) j m hm hh agree).mp
          (old.numbers p j m hm hh lower)

/-- The local numeric geometric proof is propagated alongside the actual
finite exact rows, with no later choice of load changing its meaning. -/
def compileNumericalTower (leaf : LeafAuthor shape ownerHeight) (top : ℕ)
    (make : ∀ height < top,
      (built : NumericalPrefix Site Bundle shape fallback ownerHeight (height+1)) → NumericalAuthor built) :
    ∀ h ≤ top, NumericalPrefix Site Bundle shape fallback ownerHeight (h+1)
  | 0, _ => leaf.startNumerical
  | h+1, ht => (make h (by omega) (compileNumericalTower leaf top make h (by omega))).next

end HirschJournal.Scheduler.Layout.Panel
