import HirschJournal.OrderedTower
import HirschJournal.ScheduledDriver
import HirschJournal.TowerAuthorFromNumerics

/-!
# Constructing the exact scheduler at every ordered marked query

The previous layer supplies the actual multiplier used to install
the child blocks. The numerical states, signal supports, price tests,
and ordinary scalar parameters are chosen using that physical shift.
The frozen rows carry forward unchanged to the complete driver.
-/

noncomputable section

open Set AffineMap

namespace HirschJournal.Scheduler.Layout.Panel

open NativeStates Numerics
open _root_.HirschJournal.Scheduler.Localization

variable {sites top r b budget : ℕ} {C Index : Type}
variable [Fintype C] [Nonempty C] [Fintype Index]

/-- The ordered probes carried through every height of the recursive
scheduler. -/
structure QueryGeometry (sites top : ℕ) (C : Type) where
  base : 0 < sites
  episode : Fin (sites^top) → Episode
  sorted : ∀ i j, i < j → (episode i).right < (episode j).left
  probe : ProbeIndex sites top C → ℚ
  distinct : Function.Injective probe
  inside : ∀ i c, (episode i).left < probe (i,c) ∧ probe (i,c) < (episode i).right
  slab : ∀ p, (probe p : ℝ) ∈ Icc (0 : ℝ) 1

variable (q : QueryGeometry sites top C)

local notation "Label" => NativeStates.Label Index r (evaluationAlphabet r b)
local notation "Price" => Numerics.Test (Fin sites) Index r
local notation "Probes" => ProbeIndex sites top C

/-- The scheduler probes can be chosen on any actual ordered list of
episodes in the slab. The colors are their original query labels. -/
def QueryGeometry.ofEpisodes (base : 0 < sites) (ep : Fin (sites^top) → Episode)
    (sorted : ∀ i j, i < j → (ep i).right < (ep j).left) : QueryGeometry sites top C := by
  have separated : Episode.Separated ep := by
    intro i j ne
    rcases lt_or_gt_of_ne ne with lr | rl
    · exact Or.inl (sorted _ _ lr)
    · exact Or.inr (sorted _ _ rl)
  let existsProbe := Episode.interior_probes (C := C) ep separated
  let p := Classical.choose existsProbe
  have hd := (Classical.choose_spec existsProbe).1
  have hi := (Classical.choose_spec existsProbe).2
  refine ⟨base,ep,sorted,p,hd,hi,?_⟩
  rintro ⟨i,c⟩
  constructor
  · exact_mod_cast ((ep i).positive.trans (hi i c).1).le
  · exact_mod_cast ((hi i c).2.trans (ep i).interior).le

omit [Nonempty C] in
/-- Pad and sort the actual parent episodes, retaining the exact
embedding of their original query locations. -/
theorem QueryGeometry.ofParents (base : 0 < sites) {n : ℕ} (parent : Fin n → Episode)
    (separated : Episode.Separated parent) (room : n ≤ sites^top) :
    ∃ q : QueryGeometry sites top C, ∃ embed : Fin n ↪ Fin (sites^top),
      ∀ i, q.episode (embed i) = parent i := by
  obtain ⟨ep,embed,sorted,agrees⟩ := Episode.pad_ordered parent separated room
  exact ⟨QueryGeometry.ofEpisodes base ep sorted,embed,agrees⟩

variable {Client A : Type} [Fintype Client] [DecidableEq Client]
variable {ms : List (ModulePlacement Client (NativeStates.Label Index r (evaluationAlphabet r b)) C A)}

omit [Fintype C] [Nonempty C] in
private theorem QueryGeometry.positions_injective (p : Probes) :
    Function.Injective (fun c => (q.probe (p.1,c) : ℝ)) :=
  fun _ _ eq => (Prod.mk.inj (q.distinct (Rat.cast_injective eq))).2

def QueryGeometry.slope : ℝ :=
  Classical.choose (exists_uniform_leaf_slope _ q.positions_injective)

omit [Nonempty C] in
theorem QueryGeometry.slope_pos : 0 < q.slope :=
  (Classical.choose_spec (exists_uniform_leaf_slope _ q.positions_injective)).1

omit [Nonempty C] in
theorem QueryGeometry.slope_separates (p : Probes) (c d : C) (different : c ≠ d) :
    3 < q.slope * |(q.probe (p.1,c) : ℝ) - (q.probe (p.1,d) : ℝ)| :=
  (Classical.choose_spec (exists_uniform_leaf_slope _ q.positions_injective)).2 p c d different

/-- The genuine finite capacity declared for every positive-height
author. Its elements are padded copies of the actual signal tests. -/
def QueryGeometry.shape (budget : ℕ) : Panel (T := Price) (P := Probes) ms :=
  leafSeed (signalCap budget (Fintype.card Label)) (fun p => q.probe p)
    (fun p c => q.probe (p.1,c)) Prod.snd q.slope

def QueryGeometry.partition (t : ℕ) : TimePartition (fun p : Probes => (q.probe p : ℝ)) :=
  actualPartitions q.base q.episode q.sorted q.inside t

variable (fallback : NativeStates.Label Index r (evaluationAlphabet r b)) (ownerHeight : Client → ℕ)
variable (owner : ∀ m ∈ ms, ownerHeight m.1 = m.2.height)

local notation "Shape" => q.shape (ms := ms) (Index := Index) (r := r) (b := b) budget
local notation "Scheduled" => ScheduledPrefix (Fin sites) (Fin sites × Index) Shape fallback ownerHeight
  q.partition Prod.snd top

def QueryGeometry.leaf [Nonempty Label] : LeafAuthor Shape ownerHeight :=
  LeafAuthor.fromSeed _ (fun p => q.probe p) (fun p c => q.probe (p.1,c)) Prod.snd q.slope ownerHeight owner
    (canonicalPartition q.base q.episode q.sorted q.inside 0 (Nat.zero_le top))
    (leaf_probes_agree q.base q.episode q.sorted q.inside) top

variable {code : SiteCode (Fin sites) r (evaluationAlphabet r b)}
variable (supplies : ∀ {layers : ℕ} (grid : OrderedGrid sites layers),
  Nonempty (OrderedStates (n := layers) (T := budget) Index (grid.microSite q.base) code))

set_option maxHeartbeats 550000 in
/-- Build the next actual positive height from the checked uniform
state supplier and the installed predecessor. -/
def QueryGeometry.assembleHeight (hr : 2 ≤ r) {height : ℕ} (before : height < top)
    (old : Scheduled height) : ScheduledAuthor old := by
  classical
  let crit : height+1 ≤ top := by omega
  let part := canonicalPartition q.base q.episode q.sorted q.inside (height+1) crit
  let block := part.block
  let site (a : Fin part.count) (p : BlockProbe block a) := episodeSite q.base height p.val.1
  have samples (a : Fin part.count) := probe_time_sites q.base q.episode q.sorted crit q.inside a
  let actual := old.data.built.last
  have samePrior : actual.partition = canonicalPartition q.base q.episode q.sorted q.inside height (by omega) :=
    old.partition.trans (actual_partition_at q.base q.episode q.sorted q.inside (by omega))
  let continuationAt (a : Fin part.count) (s : Fin sites) : ℝ →ᵃ[ℝ] ℝ :=
    actual.M • continuation actual.blocks.knots
      (actual.blocks.lower (precedingSite q.base q.episode q.sorted q.inside crit actual.partition samePrior a s))
  have κ_eq : actual.κ = old.data.built.eta height /128 := by
    simpa only [ite_eq_right before.ne] using old.curvature
  have previous : old.data.built.trans height =
      shift actual.blocks.knots actual.M (old.data.built.eta height/128) := by
    have h := old.data.built.last_eq
    change old.data.built.trans (height+1-1) = shift actual.blocks.knots actual.M actual.κ at h
    rwa [Nat.add_sub_cancel, κ_eq] at h
  have timeDistinct : Function.Injective (fun p : Probes => (q.probe p : ℝ)) :=
    fun _ _ e => q.distinct (Rat.cast_injective e)
  let standard := exists_baseline (fun p : Probes => (q.probe p : ℝ)) timeDistinct q.slab
  let g₀ := Classical.choose standard
  let κ := Classical.choose (Classical.choose_spec standard)
  have baselinePos := (Classical.choose_spec (Classical.choose_spec standard)).2.1
  have baselineGap := (Classical.choose_spec (Classical.choose_spec standard)).2.2
  let sExists := exists_height_signals block q.probe code site
    (fun a => (samples a).1) (fun a => (samples a).2) q.distinct
    (fun p => g₀-κ*(q.probe p : ℝ)^2)
    (fun p => (baselinePos p).le) supplies
  let signals := Classical.choose sExists
  have siteEq := (Classical.choose_spec sExists).1
  have sigBase := (Classical.choose_spec sExists).2
  have hShift (p : Probes) :=
    shift_on_own_block actual.blocks (actual.block p) (actual.inBlock p) actual.M_pos.le actual.κ_nonneg
  have physicalTime (p : Probes) : (Shape).time p = (q.probe p : ℝ) := rfl
  have childMatches (p : Probes) : shift actual.blocks.knots actual.M (old.data.built.eta height/128) (q.probe p) =
      continuationAt (block p) (signals.site (block p) ⟨p,rfl⟩) (q.probe p) +
        (old.data.built.eta height/128)*(q.probe p : ℝ)^2 := by
    have selected : precedingSite q.base q.episode q.sorted q.inside crit actual.partition samePrior
        (block p) (signals.site (block p) ⟨p,rfl⟩) = actual.block p := by
      rw [siteEq]
      exact precedingSite_at q.base q.episode q.sorted q.inside crit actual.partition samePrior p
    unfold continuationAt
    rw [selected]
    change _ = actual.M * continuation actual.blocks.knots (actual.blocks.lower (actual.block p)) (q.probe p) + _
    simpa only [κ_eq, physicalTime] using (hShift p).1
  have nonnegativeShift (p : Probes) :
      0 ≤ shift actual.blocks.knots actual.M (old.data.built.eta height/128) (q.probe p) := by
    have hn := (hShift p).2
    rw [← (hShift p).1] at hn
    simpa only [κ_eq, physicalTime] using hn
  let numbers := Classical.choice (choose_height_numbers signals hr (fun p => p.2) (old.data.built.eta_pos height)
    actual.blocks.knots actual.M continuationAt q.distinct q.slab baselinePos baselineGap
    (fun p => congrFun sigBase p) childMatches nonnegativeShift)
  let isRoot := decide (height+1 = top)
  let index (p : Probes) : (Shape).S p ≃ Fin (signalCap budget (Fintype.card Label)) := Equiv.refl _
  let numeric := numericalAuthor signals old.data numbers index (fun _ => rfl) previous owner
    part.blocks part.inBlock actual.M_pos.le old.data.built.pricePositive old.data.built.signalPositive isRoot
  refine ⟨numeric, ?_, ?_, ?_⟩
  · exact (actual_partition_at q.base q.episode q.sorted q.inside crit).symm
  · simpa [numeric, isRoot] using
      numericalAuthor_curvature signals old.data numbers index physicalTime previous owner part.blocks part.inBlock
        actual.M_pos.le old.data.built.pricePositive old.data.built.signalPositive isRoot
  · intro p m _ atHeight
    exact numericalAuthor_color signals old.data numbers index physicalTime previous owner part.blocks part.inBlock
      actual.M_pos.le old.data.built.pricePositive old.data.built.signalPositive isRoot p m atHeight

/-- The prescribed ordered episode probes produce a complete exact
scheduler panel. Every positive-height scalar and signal author is
chosen using its actual installed predecessors. -/
def QueryGeometry.completed [Nonempty Label] (hr : 2 ≤ r) :
    Scheduled top :=
  compileScheduled (q.leaf (budget := budget) ownerHeight owner)
    (actual_partition_at q.base q.episode q.sorted q.inside (Nat.zero_le top)).symm rfl
    (fun _ _ _ _ => rfl)
    (fun j hj prior =>
      q.assembleHeight (budget := budget) fallback ownerHeight owner supplies hr (height := j) hj prior) top le_rfl

end HirschJournal.Scheduler.Layout.Panel
