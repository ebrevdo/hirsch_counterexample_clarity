module

public import HirschJournal.NativeMultiscale

/-!
# Ordered sites and blocks on the layer grid (§5.1)

The cut at the beginning of each site determines all the enclosing block
boundaries. The two ends of each site are its blank layers.
-/

@[expose] public section
noncomputable section
open Classical

namespace HirschJournal.NativeStates

/-- A partition of the layers `0,...,n` into `L` successive sites, each with
at least one layer between its two blank ends. -/
structure OrderedGrid (L n : ℕ) where
  boundary : ℕ → ℕ
  first : boundary 0 = 0
  last : boundary L = n + 1
  widths : ∀ i < L, boundary i + 3 ≤ boundary (i + 1)

namespace OrderedGrid

variable {L n : ℕ} (grid : OrderedGrid L n)

theorem boundary_le {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) : grid.boundary a ≤ grid.boundary b := by
  induction b with
  | zero => have he : a = 0 := by omega
            exact he ▸ le_rfl
  | succ b ih =>
    by_cases he : a = b + 1
    · rw [he]
    · exact (ih (by omega) (by omega)).trans ((by omega : grid.boundary b ≤ grid.boundary b + 3).trans
        (grid.widths b (by omega)))

theorem boundary_lt {a b : ℕ} (hab : a < b) (hb : b ≤ L) : grid.boundary a < grid.boundary b := by
  exact ((by omega : grid.boundary a < grid.boundary a + 3).trans_le (grid.widths a (by omega))).trans_le
    (grid.boundary_le (by omega : a + 1 ≤ b) hb)

theorem layer_has_owner {j : ℕ} (hj : j ≤ n) : ∃ s : Fin L,
    grid.boundary s.val ≤ j ∧ j < grid.boundary (s.val + 1) := by
  have existsCut : ∃ c, j < grid.boundary c := ⟨L, by rw [grid.last]; omega⟩
  let c := Nat.find existsCut
  have hc : j < grid.boundary c := Nat.find_spec existsCut
  have hcle : c ≤ L := Nat.find_min' existsCut (by rw [grid.last]; omega)
  have hpos : 0 < c := by
    by_contra! hz
    have he : c = 0 := by omega
    rw [he, grid.first] at hc
    omega
  let s : Fin L := ⟨c - 1, by omega⟩
  refine ⟨s, le_of_not_gt (Nat.find_min existsCut (by omega : c - 1 < c)), ?_⟩
  change j < grid.boundary (c - 1 + 1)
  rwa [show c - 1 + 1 = c by omega]

/-- The unique fine site containing a layer in the grid. -/
def owner (hL : 0 < L) (j : ℕ) : Fin L :=
  if hj : j ≤ n then (grid.layer_has_owner hj).choose else ⟨0, hL⟩

theorem owner_bounds (hL : 0 < L) {j : ℕ} (hj : j ≤ n) :
    grid.boundary (grid.owner hL j).val ≤ j ∧ j < grid.boundary ((grid.owner hL j).val + 1) := by
  rw [owner, dite_eq_left hj]
  exact (grid.layer_has_owner hj).choose_spec

theorem owner_band (hL : 0 < L) {j a b : ℕ} (hj : j ≤ n) (hab : a ≤ b) (hb : b ≤ L) :
    (grid.boundary a ≤ j ∧ j < grid.boundary b) ↔ a ≤ (grid.owner hL j).val ∧ (grid.owner hL j).val < b := by
  let s := grid.owner hL j
  have hs := grid.owner_bounds hL hj
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra! he
      have hle := grid.boundary_le (show s.val + 1 ≤ a by omega) (hab.trans hb)
      exact (not_lt_of_ge (hle.trans h.1)) hs.2
    · by_contra! he
      exact ((grid.boundary_le he s.isLt.le).trans hs.1).not_gt h.2
  · intro h
    exact ⟨(grid.boundary_le h.1 s.isLt.le).trans hs.1,
      hs.2.trans_le (grid.boundary_le (by omega) hb)⟩

/-- Only layers strictly between the two ends of a fine site are micro. -/
def microSite (hL : 0 < L) (j : ℕ) : Option (Fin L) :=
  if j ≤ n ∧ grid.boundary (grid.owner hL j).val < j ∧
      j + 1 < grid.boundary ((grid.owner hL j).val + 1) then
    some (grid.owner hL j)
  else none

theorem microSite_owner (hL : 0 < L) {j : ℕ} {s : Fin L} (he : grid.microSite hL j = some s) :
    j ≤ n ∧ grid.owner hL j = s := by
  unfold microSite at he
  split at he
  next h => exact ⟨h.1, Option.some.inj he⟩
  next _ => cases he

end OrderedGrid

private theorem quotient_eq_iff {k w id : ℕ} (hw : 0 < w) :
    k / w = id ↔ id * w ≤ k ∧ k < (id + 1) * w := by
  constructor
  · intro he
    refine ⟨(Nat.le_div_iff_mul_le hw).mp (ge_of_eq he), (Nat.div_lt_iff_lt_mul hw).mp ?_⟩
    omega
  · intro h
    have hlo := (Nat.le_div_iff_mul_le hw).mpr h.1
    have hhi := (Nat.div_lt_iff_lt_mul hw).mpr h.2
    omega

section Grouping

variable {children depth n : ℕ} (hc : 0 < children) (grid : OrderedGrid (children ^ depth) n)

include hc in
private theorem full_group_fits (a : Fin depth) (s : Fin (children ^ depth)) :
    (s.val / children ^ (a.val + 1) + 1) * children ^ (a.val + 1) ≤ children ^ depth := by
  let len := children ^ (a.val + 1)
  have hlen : 0 < len := pow_pos hc _
  have hd : children ^ depth = children ^ (depth - (a.val + 1)) * len := by
    dsimp [len]
    rw [← pow_add]
    congr 1
    omega
  have hlt : s.val < children ^ (depth - (a.val + 1)) * len := by rw [← hd]; exact s.isLt
  have ht := (Nat.div_lt_iff_lt_mul hlen).mpr hlt
  calc
    (s.val / len + 1) * len ≤ children ^ (depth - (a.val + 1)) * len := Nat.mul_le_mul_right len (by omega)
    _ = children ^ depth := hd.symm

def blockAddress {depth : ℕ} (a : Fin depth) (s : Fin (children ^ depth)) : Fin children :=
  ⟨(s.val / children ^ a.val) % children, Nat.mod_lt _ hc⟩

def numberedBlock (a : Fin depth) (id : ℕ) : Block n children := by
  let len := children ^ (a.val + 1)
  let sub := children ^ a.val
  by_cases hfit : (id + 1) * len ≤ children ^ depth
  · have hlen : 0 < len := pow_pos hc _
    have hinterval : id * len < (id + 1) * len := Nat.mul_lt_mul_of_pos_right (by omega) hlen
    let lo := grid.boundary (id * len)
    let hi := grid.boundary ((id + 1) * len) - 1
    have hordered : lo ≤ hi := by dsimp [lo,hi]; have := grid.boundary_lt hinterval hfit; omega
    have hbounded : hi ≤ n := by
      have hb := grid.boundary_le hfit le_rfl
      rw [grid.last] at hb
      dsimp [hi]
      omega
    let own := grid.owner (pow_pos hc depth)
    exact ⟨lo, hi, hordered, hbounded, fun j => blockAddress hc a (own j), fun j =>
      let start := (own j).val / sub
      j = grid.boundary (start * sub) ∨ j = grid.boundary ((start + 1) * sub) - 1⟩
  · exact ⟨0, n, by omega, le_rfl, fun _ => ⟨0, hc⟩, fun _ => False⟩

private theorem numberedBlock_fields (a : Fin depth) (id : ℕ)
    (hfit : (id + 1) * children ^ (a.val + 1) ≤ children ^ depth) :
    let w := numberedBlock hc grid a id
    w.lower = grid.boundary (id * children ^ (a.val + 1)) ∧
    w.upper = grid.boundary ((id + 1) * children ^ (a.val + 1)) - 1 ∧
    (∀ j, w.child j = blockAddress hc a (grid.owner (pow_pos hc depth) j)) ∧
    (∀ j, w.blank j ↔ (j = grid.boundary (((grid.owner (pow_pos hc depth) j).val / children ^ a.val) * children ^ a.val) ∨
      j = grid.boundary ((((grid.owner (pow_pos hc depth) j).val / children ^ a.val) + 1) * children ^ a.val) - 1)) := by
  simp [numberedBlock, hfit]

private theorem group_contains_iff (a : Fin depth) (s : Fin (children ^ depth)) {j : ℕ} :
    let id := s.val / children ^ (a.val + 1)
    (numberedBlock hc grid a id).contains j ↔ j ≤ n ∧
      (grid.owner (pow_pos hc depth) j).val / children ^ (a.val + 1) = id := by
  dsimp only
  let len := children ^ (a.val + 1)
  let id := s.val / len
  change (numberedBlock hc grid a id).contains j ↔ j ≤ n ∧ (grid.owner (pow_pos hc depth) j).val / len = id
  have hlen : 0 < len := pow_pos hc _
  have hfit := full_group_fits hc a s
  have hfields := numberedBlock_fields hc grid a id hfit
  have hindices : id * len < (id + 1) * len := Nat.mul_lt_mul_of_pos_right (by omega) hlen
  have hbound : 0 < grid.boundary ((id + 1) * len) := (Nat.zero_le _).trans_lt (grid.boundary_lt hindices hfit)
  constructor
  · intro hj
    have hjn := hj.2.trans (numberedBlock hc grid a id).bounded
    have hspan : grid.boundary (id * len) ≤ j ∧ j < grid.boundary ((id + 1) * len) := by
      rw [Block.contains, hfields.1, hfields.2.1] at hj
      change grid.boundary (id * len) ≤ j ∧ j ≤ grid.boundary ((id + 1) * len) - 1 at hj
      exact ⟨hj.1, by omega⟩
    have he := (grid.owner_band (pow_pos hc depth) hjn hindices.le hfit).mp hspan
    exact ⟨hjn, (quotient_eq_iff hlen).mpr he⟩
  · rintro ⟨hjn, hown⟩
    have he := (quotient_eq_iff hlen).mp hown
    have hspan := (grid.owner_band (pow_pos hc depth) hjn hindices.le hfit).mpr he
    rw [Block.contains, hfields.1, hfields.2.1]
    change grid.boundary (id * len) ≤ j ∧ j ≤ grid.boundary ((id + 1) * len) - 1
    exact ⟨hspan.1, by omega⟩

private theorem fine_endpoint_owner (s : Fin (children ^ depth)) {j : ℕ}
    (hj : j = grid.boundary s.val ∨ j = grid.boundary (s.val + 1) - 1) :
    j ≤ n ∧ grid.owner (pow_pos hc depth) j = s := by
  have hspan : grid.boundary s.val ≤ j ∧ j < grid.boundary (s.val + 1) := by
    have hgap := grid.widths s.val s.isLt
    rcases hj with rfl | rfl <;> omega
  have hjn : j ≤ n := by
    have h := grid.boundary_le (show s.val + 1 ≤ _ by omega) le_rfl
    rw [grid.last] at h
    omega
  have h := (grid.owner_band (pow_pos hc depth) hjn (Nat.le_succ _) s.isLt).mp hspan
  exact ⟨hjn, Fin.ext (by omega)⟩

/-- Group `children` successive blocks at each scale. The first and last
layers of the smaller block are the blank child layers at the next scale. -/
def OrderedGrid.hierarchy : BlockGrid n (children ^ depth) children depth where
  site := grid.microSite (pow_pos hc depth)
  firstLayer s := grid.boundary s.val
  lastLayer s := grid.boundary (s.val + 1) - 1
  fineContains := by
    intro j s hs
    obtain ⟨hjn, hown⟩ := grid.microSite_owner _ hs
    have h := grid.owner_bounds (pow_pos hc depth) hjn
    rw [hown] at h
    exact ⟨h.1, by omega⟩
  fineOwner := by
    intro j s t hlo hhi hsite
    obtain ⟨hjn, hown⟩ := grid.microSite_owner _ hsite
    have hh := (grid.owner_band (pow_pos hc depth) hjn (show s.val ≤ s.val + 1 by omega) s.isLt).mp
      ⟨hlo, by have := grid.widths s.val s.isLt; omega⟩
    rw [hown] at hh
    exact Fin.ext (by omega)
  blockId a s := s.val / children ^ (a.val + 1)
  block := numberedBlock hc grid
  address := blockAddress hc
  sameBlock := by
    intro a s t j hj ht
    obtain ⟨_, hown⟩ := grid.microSite_owner _ ht
    have he := ((group_contains_iff hc grid a s).mp hj).2
    rwa [hown] at he
  childOfMicro := by
    intro a s t j _ ht
    obtain ⟨_, hown⟩ := grid.microSite_owner _ ht
    have hfields := numberedBlock_fields hc grid a _ (full_group_fits hc a s)
    rw [hfields.2.2.1, hown]
  firstEntry := by
    intro a s j ha hj
    obtain ⟨hjn, hown⟩ := fine_endpoint_owner hc grid s hj
    have hfields := numberedBlock_fields hc grid a _ (full_group_fits hc a s)
    refine ⟨(group_contains_iff hc grid a s).mpr ⟨hjn, by rw [hown]⟩, ?_, ?_⟩
    · rw [hfields.2.2.2, hown, ha, pow_zero, Nat.div_one, Nat.mul_one, Nat.mul_one]
      exact hj
    · rw [hfields.2.2.1, hown]
  nextEntry := by
    intro a b s j hab hj
    let len := children ^ (a.val + 1)
    let id := s.val / len
    let id' := s.val / children ^ (b.val + 1)
    have hfields := numberedBlock_fields hc grid a id (full_group_fits hc a s)
    have hfields' := numberedBlock_fields hc grid b id' (full_group_fits hc b s)
    change j = (numberedBlock hc grid a id).lower ∨ j = (numberedBlock hc grid a id).upper at hj
    have hwithin : (numberedBlock hc grid a id).contains j := by
      rcases hj with rfl | rfl
      · exact ⟨le_rfl, (numberedBlock hc grid a id).ordered⟩
      · exact ⟨(numberedBlock hc grid a id).ordered, le_rfl⟩
    obtain ⟨hjn, howner⟩ := (group_contains_iff hc grid a s).mp hwithin
    have hp : children ^ (b.val + 1) = len * children := by simp only [pow_succ, ← hab, len]
    have hown' : (grid.owner (pow_pos hc depth) j).val / children ^ (b.val + 1) = id' := by
      dsimp [id']
      rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, howner]
    refine ⟨(group_contains_iff hc grid b s).mpr ⟨hjn, hown'⟩, ?_, ?_⟩
    · rw [hfields'.2.2.2, ← hab, howner]
      rw [hfields.1, hfields.2.1] at hj
      exact hj
    · rw [hfields'.2.2.1]
      apply Fin.ext
      change ((grid.owner (pow_pos hc depth) j).val / children ^ b.val) % children =
        (s.val / children ^ b.val) % children
      rw [← hab, howner]
  outermost := by
    intro a s ha
    have hfields := numberedBlock_fields hc grid a _ (full_group_fits hc a s)
    change (numberedBlock hc grid a _).lower = 0 ∧ (numberedBlock hc grid a _).upper = n
    rw [hfields.1, hfields.2.1, ha, Nat.div_eq_of_lt s.isLt, zero_mul, zero_add, one_mul, grid.first, grid.last]
    simp

end Grouping

/-- The endpoints of the fine site stay on or inside the endpoints of every
coarser child containing it. A fine micro layer is therefore never blank in
any of those children. -/
theorem OrderedGrid.hierarchy_micro {children depth n : ℕ} (hc : 0 < children)
    (grid : OrderedGrid (children ^ depth) n) (a : Fin depth) {j : ℕ} {s : Fin (children ^ depth)}
    (hs : (grid.hierarchy hc).site j = some s) :
    ((grid.hierarchy hc).window a s).contains j ∧ ¬ ((grid.hierarchy hc).window a s).blank j := by
  classical
  have hL := pow_pos hc depth
  obtain ⟨hjn, hown⟩ := grid.microSite_owner hL hs
  have hstrict : grid.boundary s.val < j ∧ j + 1 < grid.boundary (s.val + 1) := by
    change grid.microSite hL j = some s at hs
    unfold OrderedGrid.microSite at hs
    split at hs
    next h => simpa only [hown] using h.2
    next _ => cases hs
  have hcont := (group_contains_iff hc grid a s).mpr ⟨hjn, by rw [hown]⟩
  have hfields := numberedBlock_fields hc grid a _ (full_group_fits hc a s)
  have hspan := (quotient_eq_iff (pow_pos hc a.val)).mp (rfl : s.val / children ^ a.val = _)
  have hupper : (s.val / children ^ a.val + 1) * children ^ a.val ≤ children ^ depth := by
    let len := children ^ a.val
    have hlen : 0 < len := pow_pos hc _
    have hpow : children ^ (depth - a.val) * len = children ^ depth := by
      rw [show len = children ^ a.val from rfl, ← pow_add, Nat.sub_add_cancel a.isLt.le]
    have hdiv : s.val / len < children ^ (depth - a.val) := by
      apply (Nat.div_lt_iff_lt_mul hlen).mpr
      rw [hpow]
      exact s.isLt
    exact (Nat.mul_le_mul_right len (Nat.succ_le_iff.mpr hdiv)).trans_eq hpow
  refine ⟨hcont, ?_⟩
  change ¬ (numberedBlock hc grid a (s.val / children ^ (a.val + 1))).blank j
  rw [hfields.2.2.2, hown]
  rintro (h | h)
  · have hle := grid.boundary_le hspan.1 s.isLt.le
    rw [← h] at hle
    exact hstrict.1.not_ge hle
  · have hle := grid.boundary_le (Nat.succ_le_iff.mpr hspan.2) hupper
    change grid.boundary (s.val + 1) ≤ _ at hle
    omega

/-- A one-scale marking for an individual block, expressed on the original
layer coordinates. The same finite law is available for every block. -/
structure WindowMarking {n children : ℕ} (window : Block n children) {Ω : Type} [Fintype Ω]
    (law : FiniteLaw Ω) (p : ℝ) (M : ℕ) where
  mark : Ω → (j : ℕ) → Term n j → Prop
  dense : ∀ {j} (node : Term n j), window.contains j → ¬ window.blank j →
    p ≤ law.mass (Finset.univ.filter fun w => mark w j (node.cut window.lower window.upper))
  escape : ∀ (w : Ω) {j} (node : Term n j), window.contains j → window.blank j →
    ∃ bad : Option (Fin children), bad ≠ some (window.child j) ∧
      ∃ dirs, turns dirs ≤ M ∧ Path (fun i subterm =>
        mark w i subterm → bad = some (window.child i)) (node.cut window.lower window.upper) dirs

/-- Apply one-scale marking independently in every block of the standard
ordered hierarchy and gather the results over the common outcome space. -/
def OrderedGrid.assemble_marking {n children depth : ℕ} (hc : 0 < children)
    (grid : OrderedGrid (children ^ depth) n) {Ω : Type} [Fintype Ω] (law : FiniteLaw Ω) (p : ℝ) (M : ℕ)
    (markBlock : ∀ a : Fin depth, ∀ id, WindowMarking ((grid.hierarchy hc).block a id) law p M) :
    (grid.hierarchy hc).Marking law p M where
  marks a id := (markBlock a id).mark
  dense := by
    intro a s j node _ hs
    have h := grid.hierarchy_micro hc a hs
    exact (markBlock a ((grid.hierarchy hc).blockId a s)).dense node h.1 h.2
  escape := by
    intro a id w j node
    dsimp only
    intro inside blank
    exact (markBlock a id).escape w node inside blank

/-- The complete multiscale index step for an ordered layer partition. -/
theorem OrderedGrid.avoiding_indices {n children depth bits q M : ℕ} {Ω : Type} [Fintype Ω]
    (hc : 0 < children) (grid : OrderedGrid (children ^ depth) n) (law : FiniteLaw Ω)
    (hq : 2 ≤ q) (hdepth : 0 < depth) (hlarge : Fintype.card Ω ≤ depth)
    (fits : children ≤ 2 ^ bits) (hbits : 0 < bits)
    (markBlock : ∀ a : Fin depth, ∀ id, WindowMarking ((grid.hierarchy hc).block a id) law ((q : ℝ)⁻¹ ^ 5) M) :
    ∃ emit : (j : ℕ) → Term n j → Option (EmittedIndex q depth bits),
      AvoidingIndices (grid.microSite (pow_pos hc depth)) emit (depth * (M + 1)) :=
  avoiding_indices_of_marking law hq hdepth hlarge fits hbits (grid.hierarchy hc)
    (grid.assemble_marking hc law _ M markBlock)

end HirschJournal.NativeStates
