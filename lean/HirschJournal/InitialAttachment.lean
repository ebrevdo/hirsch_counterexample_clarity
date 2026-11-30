import HirschJournal.ChartCoverage
import HirschJournal.RootProduct
import HirschJournal.AttachmentInvariant
import HirschJournal.VertexTransport

/-!
# The initial live certificates from the whole probe slice

The root chart is the actual disjoint coordinate product. Its raised
vertex restricts to every root. The support and equality witnesses are
the actual root red representatives, retained by the same restriction.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha T S : Type} [DecidableEq Client]
variable [Fintype L] [Fintype C] [Fintype T] [Fintype S]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C Alpha → LevelSlice L C T S)

local notation "Native" => nativeSlice fallback ms time slope probes load
local notation "Names" => declaredNames fallback ms time slope probes load
local notation "Route" => classRoute fallback ms time slope probes load

def rootChild (a : Roots ms) : ChildSlice C := (Native) a.val.2.height a.val

instance : Fintype (Roots ms) := by
  classical
  unfold Roots
  let e : {m : ModulePlacement Client L C Alpha // m ∈ ms ∧ m.2.parent = none} ↪ ↑ms.toFinset :=
    ⟨fun x => ⟨x.val, List.mem_toFinset.mpr x.property.1⟩, fun x y he => by
      apply Subtype.ext
      exact congrArg (fun z : ↑ms.toFinset => z.val) he⟩
  exact Fintype.ofInjective _ e.injective

abbrev nativeProduct := rootProduct (rootChild fallback ms time slope probes load)

variable (U : Set (Declared (entries ms))) (point : Declared (entries ms) → ℝ)
variable (probe : C) (tight : Set Client)
variable (allowance : ModulePlacement Client L C Alpha → ℝ)

local notation "Product" => nativeProduct fallback ms time slope probes load

/-- This map is definitionally the root-chart equivalence's forward map. -/
def productNames (j : (Product).Coord) : Declared (entries ms) :=
  (Names) j.1.property.1 rfl j.2

/-- Extract the initial attachment condition from the actual disjoint
native root product with its raised floors. -/
theorem live_roots_of_product {height : ℕ}
    (raise : (Product).Class → C → ℝ)
    (ranges : ∀ (a : Roots ms) (k : (rootChild fallback ms time slope probes load a).Class) c,
      0 ≤ raise ⟨a,k⟩ c ∧ raise ⟨a,k⟩ c ≤ allowance a.val)
    (feasible : (Product).RaisedFeasible
      ((productNames fallback ms time slope probes load) ⁻¹' U)
      (point ∘ productNames fallback ms time slope probes load) raise)
    (vertex : (Product).RaisedNoMotion
      ((productNames fallback ms time slope probes load) ⁻¹' U)
      (point ∘ productNames fallback ms time slope probes load) raise)
    (exhibit : ∀ (a : Roots ms) (k : (rootChild fallback ms time slope probes load a).Class),
      Supported ((Names) a.property.1 rfl ⁻¹' U) (((Native) a.val.2.height a.val).output k probe) →
      ((Native) a.val.2.height a.val).output k probe (point ∘ (Names) a.property.1 rfl) +
        ((Native) a.val.2.height a.val).offset k probe = raise ⟨a,k⟩ probe →
        ((Route) a.val.2.height a.val k).client ∈ tight) :
    attachmentGood fallback ms time slope probes load U point probe tight allowance height none := by
  intro m hm hh hRoot
  subst height
  let a : Roots ms := ⟨m,hm,hRoot⟩
  have h := root_of_product (rootChild fallback ms time slope probes load)
    ((productNames fallback ms time slope probes load) ⁻¹' U)
    (point ∘ productNames fallback ms time slope probes load) raise feasible vertex a
  exact ⟨(fun k c => raise ⟨a,k⟩ c), ranges a, h.1, h.2, exhibit a⟩

end HirschJournal.Scheduler.Layout
