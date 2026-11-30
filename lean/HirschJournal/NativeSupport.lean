module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith

/-!
# Output classes and charged supports (§6)

A representative is propagated by price edges. Common-list and color-list
advances contribute request ancestors. Different representatives may reuse a
resource ancestor, so the charge is taken over the union of their lineages.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace HirschJournal.SupportCount

abbrev Form (Coord : Type) := (Coord → ℝ) →ₗ[ℝ] ℝ

abbrev projection {Coord : Type} (c : Coord) : Form Coord := LinearMap.proj c

section Coefficients

variable {Coord : Type} [Fintype Coord] [DecidableEq Coord]

def support (form : Form Coord) : Finset Coord := by
  classical
  exact Finset.univ.filter fun x => form (Pi.single x 1) ≠ 0

theorem mem_support {form : Form Coord} {x : Coord} : x ∈ support form ↔ form (Pi.single x 1) ≠ 0 := by
  classical
  simp [support]

theorem support_proj (coord : Coord) : support (LinearMap.proj coord : Form Coord) = {coord} := by
  ext x
  simp only [mem_support, LinearMap.proj_apply, Finset.mem_singleton]
  by_cases he : x = coord
  · subst x; simp
  · simp [he]

theorem support_add (left right : Form Coord) : support (left + right) ⊆ support left ∪ support right := by
  intro x hx
  by_contra! hn
  rcases Finset.notMem_union.mp hn with ⟨hl, hr⟩
  rw [mem_support, not_not] at hl hr
  exact (mem_support.mp hx) (by simp [hl, hr])

theorem support_smul (q : ℝ) (form : Form Coord) : support (q • form) ⊆ support form := by
  intro x hx
  by_contra! hn
  rw [mem_support, not_not] at hn
  exact (mem_support.mp hx) (by simp [hn])

theorem support_sum {Node : Type} (nodes : Finset Node) (forms : Node → Form Coord) :
    support (∑ node ∈ nodes, forms node) ⊆ nodes.biUnion (fun node => support (forms node)) := by
  classical
  intro x hx
  by_contra! hn
  apply mem_support.mp hx
  rw [LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro node hnode
  by_contra! hne
  exact hn (Finset.mem_biUnion.mpr ⟨node, hnode, mem_support.mpr hne⟩)

end Coefficients

/-- A class is formed at a leaf, or it is an `F` or `G` class at one label of
a positive-height module. The colored coordinate is attached to the class. -/
inductive OutputOrigin (Coord Color : Type) where
  | leaf (entry : Color → Coord)
  | f (width : Coord) (entry : Color → Coord)
  | g (width price : Coord) (entry : Color → Coord)

namespace OutputOrigin

variable {Coord Color : Type} [DecidableEq Coord]

def form (origin : OutputOrigin Coord Color) (color : Color) : Form Coord :=
  match origin with
  | .leaf entry => projection (entry color)
  | .f width entry => projection width + projection (entry color)
  | .g width priceCoordinate entry => (1/2 : ℝ) • (projection width + projection priceCoordinate) + projection (entry color)

def charge (origin : OutputOrigin Coord Color) (color : Color) : Finset Coord :=
  match origin with
  | .leaf entry => {entry color}
  | .f width entry => {width, entry color}
  | .g width priceCoordinate entry => {width, priceCoordinate, entry color}

theorem charge_card (origin : OutputOrigin Coord Color) (color : Color) : (origin.charge color).card ≤ 3 := by
  cases origin with
  | leaf entry => simp [charge]
  | f width entry => exact (Finset.card_insert_le _ _).trans (by simp)
  | g width priceCoordinate entry => exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))

theorem pair_charge_card (origin : OutputOrigin Coord Color) (c d : Color) :
    (origin.charge c ∪ origin.charge d).card ≤ 4 := by
  cases origin with
  | leaf entry =>
    have hsub : ({entry c} ∪ {entry d} : Finset Coord) ⊆ [entry c, entry d].toFinset := by simp
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))
  | f width entry =>
    have hsub : ({width, entry c} ∪ {width, entry d} : Finset Coord) ⊆ [width, entry c, entry d].toFinset := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false] at hx ⊢
      tauto
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))
  | g width priceCoordinate entry =>
    have hsub : ({width, priceCoordinate, entry c} ∪ {width, priceCoordinate, entry d} : Finset Coord) ⊆
        [width, priceCoordinate, entry c, entry d].toFinset := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false] at hx ⊢
      tauto
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))

variable [Fintype Coord]

theorem support_subset_charge (origin : OutputOrigin Coord Color) (color : Color) :
    support (origin.form color) ⊆ origin.charge color := by
  cases origin with
  | leaf => exact (support_proj _).subset
  | f width entry =>
    refine (support_add _ _).trans ?_
    rw [support_proj, support_proj]
    simp [charge]
  | g width priceCoordinate entry =>
    refine (support_add _ _).trans ?_
    refine (Finset.union_subset_union ((support_smul _ _).trans (support_add _ _)) (fun _ hx => hx)).trans ?_
    rw [support_proj, support_proj, support_proj]
    simp [charge, Finset.insert_union]

end OutputOrigin

/-- A parent edge either propagates a price or advances a request list. -/
inductive Advance (Coord Color : Type) where
  | idle
  | price (width price : Coord) (scale : ℝ)
  | common (entry : Coord)
  | color (entry : Color → Coord)

namespace Advance

variable {Coord Color : Type} [DecidableEq Coord]

def charge (advance : Advance Coord Color) (color : Color) : Finset Coord :=
  match advance with
  | .idle => ∅
  | .price width priceCoordinate _ => {width, priceCoordinate}
  | .common entry => {entry}
  | .color entry => {entry color}

def propagate (advance : Advance Coord Color) (form : Form Coord) : Form Coord :=
  match advance with
  | .price width priceCoordinate scale => (projection width + projection priceCoordinate) + scale • form
  | _ => form

theorem charge_card (advance : Advance Coord Color) (color : Color) : (advance.charge color).card ≤ 2 := by
  cases advance
  · simp [charge]
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp [charge]
  · simp [charge]

theorem pair_charge_card (advance : Advance Coord Color) (c d : Color) :
    (advance.charge c ∪ advance.charge d).card ≤ 2 := by
  cases advance with
  | idle => simp [charge]
  | price width priceCoordinate scale =>
    simpa only [charge, Finset.union_self] using charge_card (Advance.price width priceCoordinate scale) c
  | common => simp [charge]
  | color entry =>
    simp only [charge, Finset.union_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp)

variable [Fintype Coord]

theorem support_propagate (advance : Advance Coord Color) (form : Form Coord) (color : Color) :
    support (advance.propagate form) ⊆ advance.charge color ∪ support form := by
  cases advance with
  | idle => simp [propagate, charge]
  | common => simp [propagate, charge]
  | color => simp [propagate, charge]
  | price width priceCoordinate scale =>
    refine (support_add _ _).trans (Finset.union_subset_union ?_ (support_smul _ _))
    refine (support_add _ _).trans ?_
    rw [support_proj, support_proj]
    simp [charge]

end Advance

/-- A request has at most one parent. The rank decreases along the parent path. -/
structure RequestForest (Node : Type) where
  parent : Node → Option Node
  rank : Node → ℕ
  drops : ∀ {child next}, parent child = some next → rank next < rank child

namespace RequestForest

variable {Node : Type} (forest : RequestForest Node)

def lineage (node : Node) : List Node :=
  match _h : forest.parent node with
  | none => [node]
  | some parent => node :: lineage parent
termination_by forest.rank node
decreasing_by exact forest.drops _h

theorem lineage_length_le_rank (node : Node) : (forest.lineage node).length ≤ forest.rank node + 1 := by
  induction node using (measure forest.rank).wf.induction with
  | h node ih =>
    rw [lineage]
    split
    · simp
    · rename_i parent he
      have h := forest.drops he
      have hh := ih parent h
      simp only [List.length_cons]
      omega

variable [DecidableEq Node]

def closure (nodes : Finset Node) : Finset Node := nodes.biUnion fun node => (forest.lineage node).toFinset

omit [DecidableEq Node] in
theorem head_mem_lineage (node : Node) : node ∈ forest.lineage node := by
  rw [lineage]
  split <;> simp

theorem subset_closure (nodes : Finset Node) : nodes ⊆ forest.closure nodes := by
  intro node hnode
  exact Finset.mem_biUnion.mpr ⟨node, hnode, List.mem_toFinset.mpr (forest.head_mem_lineage node)⟩

end RequestForest

section SupportPropagation

variable {Node Coord Color : Type} [DecidableEq Node] [Fintype Coord] [DecidableEq Coord]

/-- Propagate a colored form up the resource lineage, adding each parent price
with the scale used in the scheduler. Common and color advances add no form. -/
def propagate (moves : Node → Advance Coord Color) (route : List Node) (form : Form Coord) : Form Coord :=
  route.foldl (fun out step => (moves step).propagate out) form

def routeCharge (moves : Node → Advance Coord Color) (route : List Node) (color : Color) : Finset Coord :=
  route.toFinset.biUnion fun node => (moves node).charge color

theorem support_propagate (moves : Node → Advance Coord Color) (route : List Node)
    (form : Form Coord) (color : Color) :
    support (propagate moves route form) ⊆ routeCharge moves route color ∪ support form := by
  induction route generalizing form with
  | nil => simp [propagate, routeCharge]
  | cons step route ih =>
    have h := ih ((moves step).propagate form)
    change support (propagate moves route ((moves step).propagate form)) ⊆ _
    refine h.trans ((Finset.union_subset_union (fun _ hx => hx) ((moves step).support_propagate form color)).trans ?_)
    intro c hc
    simp only [Finset.mem_union] at hc ⊢
    rcases hc with h | (h | h)
    · obtain ⟨node, hn, hh⟩ := Finset.mem_biUnion.mp h
      exact Or.inl (Finset.mem_biUnion.mpr ⟨node, List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hn)), hh⟩)
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨step, List.mem_toFinset.mpr (by simp), h⟩)
    · exact Or.inr h

/-- A resource target row combines one representative of a fixed color for
each resource client used by that row. -/
def resourceExpansion (forest : RequestForest Node) (moves : Node → Advance Coord Color)
    (row : Finset Node) (weights : Node → ℝ) (origin : Node → OutputOrigin Coord Color)
    (color : Color) : Form Coord :=
  ∑ v ∈ row, weights v • propagate moves (forest.lineage v) ((origin v).form color)

/-- Charge the union of resource ancestors once. Each ancestor edge costs at
most two coordinates, and each originating representative costs at most three. -/
theorem resource_ancestry_bound (forest : RequestForest Node) (moves : Node → Advance Coord Color)
    (row : Finset Node) (weights : Node → ℝ) (origin : Node → OutputOrigin Coord Color)
    (color : Color) :
    ∃ footprint : Finset Coord,
      support (resourceExpansion forest moves row weights origin color) ⊆ footprint ∧
      (∀ v ∈ forest.closure row, (moves v).charge color ⊆ footprint) ∧
      (∀ v ∈ row, (origin v).charge color ⊆ footprint) ∧
      footprint.card ≤ 5 * (forest.closure row).card := by
  let edges := (forest.closure row).biUnion (fun v => (moves v).charge color)
  let bases := row.biUnion (fun v => (origin v).charge color)
  have he (v) (hv : v ∈ forest.closure row) : (moves v).charge color ⊆ edges :=
    fun x hx => Finset.mem_biUnion.mpr ⟨v, hv, hx⟩
  have ho (v) (hv : v ∈ row) : (origin v).charge color ⊆ bases :=
    fun x hx => Finset.mem_biUnion.mpr ⟨v, hv, hx⟩
  refine ⟨edges ∪ bases, ?_, fun v hv => (he v hv).trans Finset.subset_union_left,
    fun v hv => (ho v hv).trans Finset.subset_union_right, ?_⟩
  · apply (support_sum row _).trans
    intro x hx
    obtain ⟨v, hv, hf⟩ := Finset.mem_biUnion.mp hx
    have hbase := support_smul (weights v) _ hf
    have hx' := support_propagate moves (forest.lineage v) ((origin v).form color) color hbase
    rcases Finset.mem_union.mp hx' with hmove | horigin
    · obtain ⟨step, hstep, hmem⟩ := Finset.mem_biUnion.mp hmove
      exact Finset.mem_union_left _ (he step (Finset.mem_biUnion.mpr ⟨v, hv, hstep⟩) hmem)
    · exact Finset.mem_union_right _ (ho v hv ((origin v).support_subset_charge color horigin))
  · have hedges : edges.card ≤ 2 * (forest.closure row).card := by
      apply Finset.card_biUnion_le.trans
      calc
        _ ≤ ∑ _ ∈ forest.closure row, 2 := Finset.sum_le_sum fun v _ => (moves v).charge_card color
        _ = _ := by simp [Nat.mul_comm]
    have hbases : bases.card ≤ 3 * row.card := by
      apply Finset.card_biUnion_le.trans
      calc
        _ ≤ ∑ _ ∈ row, 3 := Finset.sum_le_sum fun v _ => (origin v).charge_card color
        _ = _ := by simp [Nat.mul_comm]
    have hsubset := Finset.card_le_card (forest.subset_closure row)
    exact (Finset.card_union_le _ _).trans (by omega)

/-- Two outputs of one class share its origin and its propagation route. Each
edge is charged only once for the two colors. -/
theorem paired_output_ancestry (moves : Node → Advance Coord Color) (route : List Node)
    (origin : OutputOrigin Coord Color) (c d : Color) :
    ∃ footprint : Finset Coord,
      support (propagate moves route (origin.form c) + propagate moves route (origin.form d)) ⊆ footprint ∧
      footprint.card ≤ 2 * route.length + 4 := by
  let edges := route.toFinset.biUnion fun v => (moves v).charge c ∪ (moves v).charge d
  let base := origin.charge c ∪ origin.charge d
  have hc : routeCharge moves route c ⊆ edges := by
    intro x hx
    obtain ⟨v, hv, hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_union_left _ hx⟩
  have hd : routeCharge moves route d ⊆ edges := by
    intro x hx
    obtain ⟨v, hv, hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_union_right _ hx⟩
  have hpc : support (propagate moves route (origin.form c)) ⊆ edges ∪ base :=
    (support_propagate moves route _ c).trans
      (Finset.union_subset_union hc ((origin.support_subset_charge c).trans Finset.subset_union_left))
  have hpd : support (propagate moves route (origin.form d)) ⊆ edges ∪ base :=
    (support_propagate moves route _ d).trans
      (Finset.union_subset_union hd ((origin.support_subset_charge d).trans Finset.subset_union_right))
  refine ⟨edges ∪ base, (support_add _ _).trans (Finset.union_subset hpc hpd), ?_⟩
  have hedges : edges.card ≤ 2 * route.length := calc
    _ ≤ ∑ v ∈ route.toFinset, ((moves v).charge c ∪ (moves v).charge d).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ route.toFinset, 2 := Finset.sum_le_sum fun v _ => (moves v).pair_charge_card c d
    _ = 2 * route.toFinset.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (List.toFinset_card_le _)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hedges (origin.pair_charge_card c d))

/-- An idle clock entry is charged together with its ancestor path. -/
def idleCharge (clock : RequestForest Node) (coordinate : Node → Coord) (entry : Node) : Finset Coord :=
  (clock.lineage entry).toFinset.image coordinate

omit [Fintype Coord] in
theorem idle_charge_count (clock : RequestForest Node) (coordinate : Node → Coord) (entry : Node)
    {H : ℕ} (hH : clock.rank entry ≤ H) : (idleCharge clock coordinate entry).card ≤ H + 1 :=
  Finset.card_image_le.trans ((List.toFinset_card_le _).trans
    ((clock.lineage_length_le_rank entry).trans (Nat.add_le_add_right hH 1)))

theorem idle_support_charged (clock : RequestForest Node) (coordinate : Node → Coord) (entry : Node) :
    support (projection (coordinate entry)) ⊆ idleCharge clock coordinate entry := by
  rw [support_proj]
  exact Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr
    ⟨entry, List.mem_toFinset.mpr (clock.head_mem_lineage entry), rfl⟩)

/-- The two idle entries of a resource target add at most `2(H+1)` to the
shared resource footprint. -/
theorem add_two_idle_charges (clock : RequestForest Node) (coordinate : Node → Coord)
    (a b : Node) {H s : ℕ} (ha : clock.rank a ≤ H) (hb : clock.rank b ≤ H)
    (row : Form Coord) (q z : ℝ) (footprint : Finset Coord)
    (hrow : support row ⊆ footprint) (hsize : footprint.card ≤ 5 * s) :
    ∃ enlarged : Finset Coord,
      support (row + q • projection (coordinate a) + z • projection (coordinate b)) ⊆ enlarged ∧
      enlarged.card ≤ 5 * s + 2 * (H + 1) := by
  refine ⟨footprint ∪ idleCharge clock coordinate a ∪ idleCharge clock coordinate b, ?_, ?_⟩
  · apply (support_add _ _).trans
    apply Finset.union_subset_union
    · exact (support_add _ _).trans (Finset.union_subset_union hrow
        ((support_smul _ _).trans (idle_support_charged clock coordinate a)))
    · exact (support_smul _ _).trans (idle_support_charged clock coordinate b)
  · have ha' := idle_charge_count clock coordinate a ha
    have hb' := idle_charge_count clock coordinate b hb
    have h := Finset.card_union_le footprint (idleCharge clock coordinate a)
    exact (Finset.card_union_le _ _).trans (by omega)

end SupportPropagation

/-- Each module originates one class at height zero and two classes per
label at positive height. Propagation does not change this class label. -/
def LocalClasses (Label : Type) (height : ℕ) : Type := if height = 0 then Unit else Bool × Label

instance (Label : Type) [Fintype Label] (height : ℕ) : Fintype (LocalClasses Label height) := by
  unfold LocalClasses
  split <;> infer_instance

theorem local_class_count (Label : Type) [Fintype Label] [Nonempty Label] (height : ℕ) :
    Fintype.card (LocalClasses Label height) ≤ 2 * Fintype.card Label := by
  unfold LocalClasses
  split
  · simp only [Fintype.card_unit]
    have : 0 < Fintype.card Label := Fintype.card_pos
    omega
  · simp

abbrev Classes {Module : Type} (Label : Type) (height : Module → ℕ) := (module : Module) × LocalClasses Label (height module)

/-- Across `m` modules there are at most `2 V m` distinct originating classes. -/
theorem total_class_count {Module Label : Type} [Fintype Module] [Fintype Label] [Nonempty Label]
    (height : Module → ℕ) : Fintype.card (Classes Label height) ≤ 2 * Fintype.card Label * Fintype.card Module := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Module, 2 * Fintype.card Label := Finset.sum_le_sum fun module _ => local_class_count Label (height module)
    _ = _ := by simp [Nat.mul_comm]

/-- A class carries one output of each color. -/
theorem output_count {Module Label Color : Type} [Fintype Module] [Fintype Label] [Nonempty Label] [Fintype Color]
    (height : Module → ℕ) : Fintype.card (Classes Label height × Color) ≤
      2 * Fintype.card Label * Fintype.card Module * Fintype.card Color := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul_right _ (total_class_count height)

abbrev DistinctColors (Color : Type) := {p : Color × Color // p.1 ≠ p.2}

instance (Color : Type) [Fintype Color] : Fintype (DistinctColors Color) := Fintype.ofFinite _

/-- A pair row uses two distinct colors of a single class. Using ordered
color pairs for indexing gives an upper bound even without quotienting by
swapping the two colors. -/
theorem pair_row_count {Module Label Color : Type} [Fintype Module] [Fintype Label] [Nonempty Label] [Fintype Color]
    (height : Module → ℕ) :
    Fintype.card (Classes Label height × DistinctColors Color) ≤
      2 * Fintype.card Label * Fintype.card Module * (Fintype.card Color) ^ 2 := by
  classical
  rw [Fintype.card_prod]
  apply Nat.mul_le_mul (total_class_count height)
  calc
    _ ≤ Fintype.card (Color × Color) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = _ := by simp [pow_two]

end HirschJournal.SupportCount
