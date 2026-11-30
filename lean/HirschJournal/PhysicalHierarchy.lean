import HirschJournal.ModuleAssembly
import HirschJournal.ModuleHierarchy

/-!
# The concrete fixed-time hierarchy of native rows

The request layout determines the attachment forest. At each attachment,
the geometric construction uses the already built child blocks as the
children of the module. The construction works for any finite resource
request forest.
-/

noncomputable section

namespace HirschJournal.Scheduler

structure LevelSlice (L C T S : Type) where
  data : ParentSlice L C T S
  epsNonnegative : 0 ≤ data.ε
  priceNonnegative : ∀ t i, 0 ≤ data.testWeight t i
  signalNonnegative : ∀ t i, 0 ≤ data.signalWeight t i

/-- A fixed-time geometry tree. Each positive level reads its actual
children, indexed by their instances in the request layout. -/
inductive PhysicalTree (L C T S : Type) : ℕ → Type
  | leaf (time slope : ℝ) (probes : C → ℝ) : PhysicalTree L C T S 0
  | node {height : ℕ} (data : LevelSlice L C T S) (count : ℕ)
      (attached : Fin count → L) (child : Fin count → PhysicalTree L C T S height) :
      PhysicalTree L C T S (height + 1)

namespace PhysicalTree

variable {L C T S : Type} [Fintype L] [Fintype C] [Fintype T] [Fintype S]

/-- Build the actual descendant rows, with zero output floors. This is
the mathematical bottom-up recursion at a fixed probe. -/
def build : {height : ℕ} → PhysicalTree L C T S height → ChildSlice C
  | 0, .leaf time slope probes => leafSlice time slope probes (fun _ => 0) fun _ => le_rfl
  | _ + 1, .node data _ attached child =>
    data.data.toChildSlice (fun j => (child j).build) attached (fun _ _ => 0)
      (fun _ _ => le_rfl) data.epsNonnegative data.priceNonnegative data.signalNonnegative

end PhysicalTree

namespace Layout

variable {Client L C Alpha T S : Type} [DecidableEq Client]

/-- The actual children of a module at the specified height. The filter
consults the attachment produced by price descent, not the resource
request's immediate syntactic child relation. -/
def children (modules : List (ModulePlacement Client L C Alpha)) (client : Client)
    (height : ℕ) : List (ModulePlacement Client L C Alpha) :=
  modules.filter fun child =>
    child.2.height = height ∧ child.2.parent.map Prod.fst = some client

theorem mem_children_iff {modules : List (ModulePlacement Client L C Alpha)} {client : Client}
    {height : ℕ} {child : ModulePlacement Client L C Alpha} :
    child ∈ children modules client height ↔
      child ∈ modules ∧ child.2.height = height ∧
        ∃ label, child.2.parent = some (client, label) := by
  unfold children
  rw [List.mem_filter]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hm, hh, hp⟩
    cases he : child.2.parent with
    | none => simp [he] at hp
    | some a =>
      obtain ⟨i, label⟩ := a
      have h : i = client := by simpa [he] using hp
      subst i
      exact ⟨hm, hh, label, rfl⟩
  · rintro ⟨hm, hh, label, hp⟩
    exact ⟨hm, hh, by simp [hp]⟩

private def labelOfChild (default : L) (child : ModulePlacement Client L C Alpha) : L :=
  (child.2.parent.map Prod.snd).getD default

/-- Build the concrete fixed-time row tree for a placed client. The
scalar/test data may depend on the client and the probe, while the
child relation is determined solely by the resource request forest. -/
def toPhysicalTree (fallback : L) (modules : List (ModulePlacement Client L C Alpha))
    (time slope : ℝ) (probes : C → ℝ)
    (load : ModulePlacement Client L C Alpha → LevelSlice L C T S) :
    (height : ℕ) → ModulePlacement Client L C Alpha → PhysicalTree L C T S height
  | 0, _ => .leaf time slope probes
  | height + 1, origin =>
    let children := children modules origin.1 height
    .node (load origin) children.length
      (fun k => labelOfChild fallback (children.get k))
      (fun k => toPhysicalTree fallback modules time slope probes load height (children.get k))

end Layout

end HirschJournal.Scheduler
