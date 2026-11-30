import HirschJournal.OwnedRows
import HirschJournal.OrdinarySupports
import HirschJournal.LowerTranslations

/-!
# The actual finite authors of one installed scheduler height

Only the designated ordinary rows of the native modules enter this
panel. Each label records its probe and owning module occurrence.
The row normals and preservation of the older heights are determined
by the request layout and the native geometry.
-/

noncomputable section

open Set AffineMap
open scoped BigOperators

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha T P : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype P]

/-- Fixed-time data used at each probe. The signal row family may vary
from probe to probe, as in §4.2. -/
structure Panel (ms : List (ModulePlacement Client L C Alpha)) where
  S : P → Type
  [signals : ∀ p, Fintype (S p)]
  time : P → ℝ
  slope : ℝ
  probes : P → C → ℝ
  load : ∀ p, ModulePlacement Client L C Alpha → LevelSlice L C T (S p)

attribute [instance] Panel.signals

namespace Panel

variable {ms : List (ModulePlacement Client L C Alpha)} (panel : Panel (T := T) (P := P) ms)
variable (fallback : L)

abbrev PointCoord := Declared (entries ms)

abbrev AtHeight (height : ℕ) := {j : Fin ms.length // ms[j].2.height = height}

def nativeAt (height : ℕ) (p : P) (j : AtHeight (ms := ms) height) : ChildSlice C :=
  nativeSlice fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) height ms[j.val]

/-- One authored row at a probe and a module. No inherited rows are
authored a second time. -/
def LocalRow (height : ℕ) (p : P) (j : AtHeight (ms := ms) height) :=
  {r : (panel.nativeAt fallback height p j).Row //
    introduced fallback ms (panel.time p) panel.slope (panel.probes p) (panel.load p) height ms[j.val] r}

instance (height : ℕ) (p : P) (j : AtHeight (ms := ms) height) :
    Fintype (panel.LocalRow fallback height p j) := by
  letI : Fintype (panel.nativeAt fallback height p j).Row :=
    (panel.nativeAt fallback height p j).rowFinite
  let e : panel.LocalRow fallback height p j ↪ (panel.nativeAt fallback height p j).Row :=
    ⟨fun r => r.val, Subtype.val_injective⟩
  exact Fintype.ofInjective e e.injective

/-- The actual finite ordinary row labels at this height. -/
abbrev Authored (height : ℕ) :=
  Σ p : P, Σ j : AtHeight (ms := ms) height, panel.LocalRow fallback height p j

def normal (height : ℕ) (r : panel.Authored fallback height) :
    (PointCoord (ms := ms) → ℝ) →ₗ[ℝ] ℝ :=
  physicalNormal fallback ms (panel.time r.1) panel.slope (panel.probes r.1) (panel.load r.1)
    (List.get_mem ms r.2.1.val) r.2.1.property r.2.2.val

omit [Fintype Client] [Fintype P] in
theorem normal_nonnegative (height : ℕ) (r : panel.Authored fallback height)
    (v : PointCoord (ms := ms) → ℝ) (hv : 0 ≤ v) : 0 ≤ panel.normal fallback height r v :=
  (panel.nativeAt fallback height r.1 r.2.1).ordinaryPositive r.2.2.val _ (fun _ => hv _)

omit [Fintype Client] [Fintype P] in
theorem later_shift_zero (ownerHeight : Client → ℕ)
    (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    {height target : ℕ} (later : height < target) (r : panel.Authored fallback height) :
    panel.normal fallback height r (fun i => heightDirection ownerHeight target i.val) = 0 :=
  higher_shift_invisible fallback ms (panel.time r.1) panel.slope (panel.probes r.1) (panel.load r.1)
    ownerHeight owner (List.get_mem ms r.2.1.val) r.2.1.property later r.2.2.val

section Assemble

variable {time : P → ℝ} (previous : Localization.Installed (PointCoord (ms := ms)) P time)

open _root_.HirschJournal.Scheduler.Localization

/-- A recipe with actual owned row labels. The remaining inputs are the
explicit affine lower-support estimates of the scalar prescription. -/
def heightRows {blocksCount : ℕ} (blocks : Blocks blocksCount)
    (height : ℕ) (block : P → Fin blocksCount)
    (inBlock : ∀ p, panel.time p ∈ Icc (blocks.lower (block p)) (blocks.upper (block p)))
    (ownerHeight : Client → ℕ) (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (test : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.testWeight t i)
    (signal : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.signalWeight t i)
    (childUnchanged : ∀ r, evaluate (previous.rows r).coefficients
      (fun i => heightDirection ownerHeight height i.val) = 0)
    (support : panel.Authored fallback height → ℝ →ᵃ[ℝ] ℝ) :
    HeightRows blocks (PointCoord (ms := ms)) previous.Row (panel.Authored fallback height) P where
  time := panel.time
  block := block
  inBlock := inBlock
  authoredAt := Sigma.fst
  weights r := coefficient (panel.normal fallback height r)
  nonnegative r := coefficient_nonnegative _ (panel.normal_nonnegative fallback height r)
  used r := coefficient_used_of_pos _ (panel.normal_nonnegative fallback height r)
    (owned_gain fallback ms (panel.time r.1) panel.slope (panel.probes r.1) (panel.load r.1)
      ownerHeight owner (test r.1) (signal r.1) height (List.get_mem ms r.2.1.val)
      r.2.1.property r.2.2.val r.2.2.property)
  localSupport := support
  oldWeights r := (previous.rows r).coefficients
  oldNonnegative r := (previous.rows r).nonneg_coefficients
  oldUsed r := (previous.rows r).exists_pos_coefficient
  oldBound r := (previous.rows r).bound
  direction i := heightDirection ownerHeight height i.val
  gainPositive r := by
    rw [evaluate_coefficient]
    exact owned_gain fallback ms (panel.time r.1) panel.slope (panel.probes r.1) (panel.load r.1)
      ownerHeight owner (test r.1) (signal r.1) height (List.get_mem ms r.2.1.val)
      r.2.1.property r.2.2.val r.2.2.property
  oldGainZero := childUnchanged

end Assemble

open _root_.HirschJournal.Scheduler.Localization

/-- The ownership ledger for the rows already installed. It retains their
true normal and author height, so the next height need not postulate
that the previous rows are unchanged. -/
structure OwnedStage (height : ℕ) where
  installed : Installed (PointCoord (ms := ms)) P panel.time
  owner : ∀ r : installed.Row, ∃ t < height, ∃ source : panel.Authored fallback t,
    (installed.rows r).coefficients = coefficient (panel.normal fallback t source)
  present : ∀ t < height, ∀ source : panel.Authored fallback t,
    ∃ r : installed.Row,
      (installed.rows r).coefficients = coefficient (panel.normal fallback t source)

namespace OwnedStage

def empty : OwnedStage panel fallback 0 where
  installed := Installed.empty panel.time
  owner r := r.elim
  present _ ht := False.elim (Nat.not_lt_zero _ ht)

variable {panel fallback} {height : ℕ}
variable (prior : OwnedStage panel fallback height)

omit [Fintype P] in
theorem old_unchanged (ownerHeight : Client → ℕ)
    (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height) (r : prior.installed.Row) :
    evaluate (prior.installed.rows r).coefficients (fun i => heightDirection ownerHeight height i.val) = 0 := by
  obtain ⟨t, ht, source, he⟩ := prior.owner r
  rw [he, evaluate_coefficient]
  exact panel.later_shift_zero fallback ownerHeight owner ht source

end OwnedStage

/-- The recipe records also the single hinge multiplier chosen for this
complete set of newly authored rows. -/
def heightRecipe {height : ℕ} (prior : OwnedStage panel fallback height)
    {blocksCount : ℕ} (blocks : Blocks blocksCount)
    (block : P → Fin blocksCount)
    (inBlock : ∀ p, panel.time p ∈ Icc (blocks.lower (block p)) (blocks.upper (block p)))
    (ownerHeight : Client → ℕ) (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (test : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.testWeight t i)
    (signal : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.signalWeight t i)
    (support : panel.Authored fallback height → ℝ →ᵃ[ℝ] ℝ)
    (κ : ℝ) (κ_nonneg : 0 ≤ κ) (lower : panel.Authored fallback height → P → ℝ)
    (estimates :
      let data := panel.heightRows fallback prior.installed blocks height block inBlock ownerHeight owner test signal
        (prior.old_unchanged ownerHeight owner) support
      (∀ r p, block r.1 = block p → ∀ y, data.native p y →
        support r (panel.time p) ≤ evaluate (coefficient (panel.normal fallback height r)) y) ∧
      (∀ r p, block r.1 ≠ block p → ∀ y, data.native p y →
        lower r p ≤ evaluate (coefficient (panel.normal fallback height r)) y)) :
    prior.installed.Recipe := by
  let data := panel.heightRows fallback prior.installed blocks height block inBlock ownerHeight owner test signal
    (prior.old_unchanged ownerHeight owner) support
  exact {
    blocksCount := blocksCount
    blocks := blocks
    Row := panel.Authored fallback height
    data := data
    sameTime := rfl
    sameOld := fun _ => rfl
    κ := κ
    κ_nonneg := κ_nonneg
    lower := lower
    inside := estimates.1
    outside := estimates.2 }

/-- The actual successive install operation. Local support estimates
are provided for the affine arms, signal rows and shifted ordinary
rows; all coefficient and legacy-row obligations are discharged here. -/
def addHeight {height : ℕ} (prior : OwnedStage panel fallback height)
    {blocksCount : ℕ} (blocks : Blocks blocksCount)
    (block : P → Fin blocksCount)
    (inBlock : ∀ p, panel.time p ∈ Icc (blocks.lower (block p)) (blocks.upper (block p)))
    (ownerHeight : Client → ℕ) (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (test : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.testWeight t i)
    (signal : ∀ p n, n ∈ ms → ∀ t, 0 < ∑ i, (panel.load p n).data.signalWeight t i)
    (support : panel.Authored fallback height → ℝ →ᵃ[ℝ] ℝ)
    (κ : ℝ) (κ_nonneg : 0 ≤ κ) (lower : panel.Authored fallback height → P → ℝ)
    (estimates :
      let data := panel.heightRows fallback prior.installed blocks height block inBlock ownerHeight owner test signal
        (prior.old_unchanged ownerHeight owner) support
      (∀ r p, block r.1 = block p → ∀ y, data.native p y →
        support r (panel.time p) ≤ evaluate (coefficient (panel.normal fallback height r)) y) ∧
      (∀ r p, block r.1 ≠ block p → ∀ y, data.native p y →
        lower r p ≤ evaluate (coefficient (panel.normal fallback height r)) y)) :
    OwnedStage panel fallback (height + 1) := by
  let recipe := panel.heightRecipe fallback prior blocks block inBlock ownerHeight owner test signal support
    κ κ_nonneg lower estimates
  refine ⟨prior.installed.compile recipe, ?_, ?_⟩
  · rintro (r | r)
    · obtain ⟨t,ht,source,he⟩ := prior.owner r
      exact ⟨t, Nat.lt_succ_of_lt ht, source, he⟩
    · exact ⟨height, Nat.lt_succ_self _, r, rfl⟩
  · intro t ht source
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hbelow | rfl
    · obtain ⟨r, he⟩ := prior.present t hbelow source
      exact ⟨.inl r, he⟩
    · exact ⟨.inr source, rfl⟩

end Panel

end HirschJournal.Scheduler.Layout
