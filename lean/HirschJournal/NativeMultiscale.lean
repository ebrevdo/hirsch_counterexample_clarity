module

public import HirschJournal.NativeStates
public import HirschJournal.NativeTupleSampling
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Avoiding an emitted index at successive scales (§5.1)

Paths in a block cut lift to prefixes in the full term. This keeps the actual
subterm at a new boundary leaf available for the next scale.
-/

@[expose] public section
noncomputable section
open Set Filter Classical
open scoped BigOperators

namespace HirschJournal.NativeStates

/-- A path that may end at an internal subterm. -/
inductive Prefix {n : ℕ} (valid : (j : ℕ) → Term n j → Prop) :
    {i j : ℕ} → Term n i → List Direction → Term n j → Prop where
  | stop {j : ℕ} {root : Term n j} (ok : valid j root) : Prefix valid root [] root
  | west {i j : ℕ} {inside : i + 2 ≤ n} {left : Term n i} {right : Term n (i + 2)}
      {tail : List Direction} {last : Term n j}
      (ok : valid (i + 1) (.fork inside left right)) (rest : Prefix valid left tail last) :
      Prefix valid (.fork inside left right) (false :: tail) last
  | east {i j : ℕ} {inside : i + 2 ≤ n} {left : Term n i} {right : Term n (i + 2)}
      {tail : List Direction} {last : Term n j}
      (ok : valid (i + 1) (.fork inside left right)) (rest : Prefix valid right tail last) :
      Prefix valid (.fork inside left right) (true :: tail) last

namespace Prefix

variable {n i j : ℕ} {root : Term n i} {last : Term n j} {word : List Direction}
  {valid other : (j : ℕ) → Term n j → Prop}

theorem root_valid (front : Prefix valid root word last) : valid i root := by cases front <;> assumption

theorem end_valid (front : Prefix valid root word last) : valid j last := by induction front <;> assumption

theorem weaken (front : Prefix valid root word last) (imp : ∀ k (u : Term n k), valid k u → other k u) :
    Prefix other root word last := by
  induction front with
  | stop ok => exact .stop (imp _ _ ok)
  | west ok _ ih => exact .west (imp _ _ ok) ih
  | east ok _ ih => exact .east (imp _ _ ok) ih

theorem join {k : ℕ} {finish : Term n k} {suffix : List Direction}
    (first : Prefix valid root word last) (rest : Prefix valid last suffix finish) :
    Prefix valid root (word ++ suffix) finish := by
  induction first with
  | stop _ => exact rest
  | west ok _ ih => exact .west ok (ih rest)
  | east ok _ ih => exact .east ok (ih rest)

theorem finish_path {suffix : List Direction} (front : Prefix valid root word last)
    (rest : Path valid last suffix) : Path valid root (word ++ suffix) := by
  induction front with
  | stop _ => exact rest
  | west ok _ ih => exact .west ok (ih rest)
  | east ok _ ih => exact .east ok (ih rest)

end Prefix

/-- Crop the descendants at the two outside layers of a block. Leaves retain
their original layer, which allows a lifted path to continue in a larger block. -/
def Term.cut (lower upper : ℕ) {n j : ℕ} (root : Term n j) : Term n j :=
  match root with
  | .leaf j => .leaf j
  | @Term.fork _ j inside left right =>
    if lower < j + 1 ∧ j + 1 < upper then
      .fork inside (left.cut lower upper) (right.cut lower upper)
    else .leaf (j + 1)

/-- A path to a leaf in the cut tree is a prefix in the original term. If
its endpoint is an artificial leaf of the cut, that endpoint is on the boundary. -/
theorem lift_cut_path {n j lower upper : ℕ} {valid : (i : ℕ) → Term n i → Prop}
    (root : Term n j) (hlo : lower ≤ j) (hhi : j ≤ upper) {word : List Direction}
    (path : Path valid (root.cut lower upper) word) :
    ∃ k, ∃ last : Term n k,
      Prefix (fun i node => lower ≤ i ∧ i ≤ upper ∧ valid i (node.cut lower upper)) root word last ∧
      (last = .leaf k ∨ k = lower ∨ k = upper) := by
  induction root generalizing word with
  | leaf j =>
    change Path valid (.leaf j) word at path
    cases path with
    | leaf _ ok => exact ⟨_, _, .stop ⟨hlo, hhi, ok⟩, Or.inl rfl⟩
  | @fork j inside left right ihleft ihright =>
    by_cases hmid : lower < j + 1 ∧ j + 1 < upper
    · have hroot := path.root_valid
      simp only [Term.cut, ite_eq_left hmid] at path
      cases path with
      | west _ tail =>
        obtain ⟨k, last, hp, hterminal⟩ := ihleft (by omega) (by omega) tail
        exact ⟨k, last, .west ⟨hlo, hhi, hroot⟩ hp, hterminal⟩
      | east _ tail =>
        obtain ⟨k, last, hp, hterminal⟩ := ihright (by omega) (by omega) tail
        exact ⟨k, last, .east ⟨hlo, hhi, hroot⟩ hp, hterminal⟩
    · have hroot := path.root_valid
      simp only [Term.cut, ite_eq_right hmid] at path
      cases path with
      | leaf _ _ =>
        exact ⟨_, _, .stop ⟨hlo, hhi, hroot⟩, Or.inr (by omega)⟩

/-- Follow either fixed direction in a finite term until a leaf. -/
theorem exists_straight_path {n j : ℕ} (root : Term n j) (d : Direction) :
    ∃ len, Path (fun _ _ => True) root (List.replicate len d) := by
  induction root with
  | leaf j => exact ⟨0, .leaf j trivial⟩
  | fork inside left right ihleft ihright =>
    cases d
    · obtain ⟨len, h⟩ := ihleft
      exact ⟨len + 1, .west trivial h⟩
    · obtain ⟨len, h⟩ := ihright
      exact ⟨len + 1, .east trivial h⟩

private theorem switch_le_one (a b : Direction) : switch a b ≤ 1 := by cases a <;> cases b <;> decide

private theorem runs_append_le (a b : List Direction) : runs (a ++ b) ≤ runs a + runs b := by
  induction a with
  | nil => simp [runs]
  | cons d tail ih =>
    cases tail with
    | nil =>
      cases b with
      | nil => simp [runs]
      | cons e more =>
        simp only [List.cons_append, List.nil_append, runs]
        exact Nat.add_le_add_right (switch_le_one _ _) _
    | cons e more =>
      change switch d e + runs ((e :: more) ++ b) ≤ (switch d e + runs (e :: more)) + runs b
      exact (Nat.add_le_add_left ih _).trans_eq (Nat.add_assoc ..).symm

/-- Concatenating escapes introduces at most one turn at the join. -/
theorem turns_append_le (a b : List Direction) : turns (a ++ b) ≤ turns a + turns b + 1 := by
  have h := runs_append_le a b
  unfold turns
  omega

theorem straight_turns_zero (d : Direction) (len : ℕ) : turns (List.replicate len d) = 0 := by
  have hr : runs (List.replicate len d) ≤ 1 := by
    induction len with
    | zero => simp [runs]
    | succ len ih =>
      cases len with
      | zero => rfl
      | succ len =>
        change switch d d + runs (List.replicate (len + 1) d) ≤ 1
        cases d <;> simpa only [switch, zero_add] using ih
  unfold turns
  omega

/-- A block is a closed layer interval, partitioned into numbered children. -/
structure Block (n children : ℕ) where
  lower : ℕ
  upper : ℕ
  ordered : lower ≤ upper
  bounded : upper ≤ n
  child : ℕ → Fin children
  blank : ℕ → Prop

def Block.contains {n children : ℕ} (block : Block n children) (layer : ℕ) : Prop :=
  block.lower ≤ layer ∧ layer ≤ block.upper

/-- The layer bookkeeping for nested blocks. The entry conditions express
that the outer layers of a child are blank in its parent. -/
structure BlockGrid (n sites children depth : ℕ) where
  site : ℕ → Option (Fin sites)
  firstLayer : Fin sites → ℕ
  lastLayer : Fin sites → ℕ
  fineContains : ∀ {j s}, site j = some s → firstLayer s ≤ j ∧ j ≤ lastLayer s
  fineOwner : ∀ {j s t}, firstLayer s ≤ j → j ≤ lastLayer s → site j = some t → t = s
  blockId : Fin depth → Fin sites → ℕ
  block : Fin depth → ℕ → Block n children
  address : Fin depth → Fin sites → Fin children
  sameBlock : ∀ {a s t j}, (block a (blockId a s)).contains j → site j = some t →
    blockId a t = blockId a s
  childOfMicro : ∀ {a s t j}, (block a (blockId a s)).contains j → site j = some t →
    (block a (blockId a s)).child j = address a t
  firstEntry : ∀ (a : Fin depth) s j, a.val = 0 → (j = firstLayer s ∨ j = lastLayer s) →
    let window := block a (blockId a s)
    window.contains j ∧ window.blank j ∧ window.child j = address a s
  nextEntry : ∀ (a b : Fin depth) s j, a.val + 1 = b.val →
    (j = (block a (blockId a s)).lower ∨ j = (block a (blockId a s)).upper) →
    let window := block b (blockId b s)
    window.contains j ∧ window.blank j ∧ window.child j = address b s
  outermost : ∀ (a : Fin depth) s, a.val + 1 = depth →
    (block a (blockId a s)).lower = 0 ∧ (block a (blockId a s)).upper = n

namespace BlockGrid

variable {n sites children depth : ℕ} (grid : BlockGrid n sites children depth)

abbrev window (a : Fin depth) (s : Fin sites) : Block n children := grid.block a (grid.blockId a s)

/-- The one-scale lemma as applied to cropped terms in a numbered block.
The bad child is absent if the escape meets no marked subterm. -/
structure Marking {Ω : Type} [Fintype Ω] (law : FiniteLaw Ω) (p : ℝ) (M : ℕ) where
  marks : (a : Fin depth) → ℕ → Ω → (j : ℕ) → Term n j → Prop
  dense : ∀ (a : Fin depth) {s j} (node : Term n j), j ≤ n → grid.site j = some s →
    p ≤ law.mass (Finset.univ.filter fun w => marks a (grid.blockId a s) w j
      (node.cut (grid.window a s).lower (grid.window a s).upper))
  escape : ∀ (a : Fin depth) (blockId : ℕ) (w : Ω) {j} (node : Term n j),
    let window := grid.block a blockId
    window.contains j → window.blank j →
    ∃ bad : Option (Fin children), bad ≠ some (window.child j) ∧
      ∃ dirs, turns dirs ≤ M ∧ Path (fun i subterm =>
        marks a blockId w i subterm → bad = some (window.child i))
        (node.cut window.lower window.upper) dirs

variable {Ω : Type} [Fintype Ω] {law : FiniteLaw Ω} {p : ℝ} {M : ℕ}

def Marking.atMicro (marking : grid.Marking law p M) (a : Fin depth) (w : Ω)
    (s : Fin sites) (j : ℕ) (node : Term n j) : Prop :=
  marking.marks a (grid.blockId a s) w j (node.cut (grid.window a s).lower (grid.window a s).upper)

theorem Marking.same_on_window (marking : grid.Marking law p M) {a : Fin depth} {s t : Fin sites}
    {w : Ω} {j : ℕ} {node : Term n j} (inside : (grid.window a s).contains j) (hs : grid.site j = some t) :
    marking.atMicro grid a w s j node ↔ marking.atMicro grid a w t j node := by
  unfold Marking.atMicro window
  rw [grid.sameBlock inside hs]

end BlockGrid

/-- A child number is recorded in binary using a fixed number of positions. -/
def addressBit {children bits : ℕ} (fits : children ≤ 2 ^ bits) (child : Fin children)
    (place : Fin bits) : Fin 2 := siteDigits fits child place

theorem different_address_bit {children bits : ℕ} (fits : children ≤ 2 ^ bits) {c d : Fin children}
    (hne : c ≠ d) : ∃ place : Fin bits, addressBit fits c place ≠ addressBit fits d place := by
  by_contra! h
  exact hne ((siteDigits fits).injective (funext h))

private theorem leaf_at_outermost {n j : ℕ} (node : Term n j) (h : j = 0 ∨ j = n) : node = .leaf j := by
  cases node with
  | leaf _ => rfl
  | fork inside _ _ => omega

section EscapeAssembly

variable {n sites children depth bits : ℕ} (grid : BlockGrid n sites children depth)
  {Ω : Type} [Fintype Ω] {law : FiniteLaw Ω} {p : ℝ} {M : ℕ} (marking : grid.Marking law p M)

/-- If a visited micro term belongs to another site, some component fails to
mark it or some recorded bit disagrees. -/
def SafeFrom (fits : children ≤ 2 ^ bits) (tuple : Fin depth → Ω) (rootSite : Fin sites)
    (firstScale : ℕ) (places : Fin depth → Fin bits) (j : ℕ) (node : Term n j) : Prop :=
  ∀ t, grid.site j = some t → t ≠ rootSite → ∃ a : Fin depth, firstScale ≤ a.val ∧
    (¬ marking.atMicro grid a (tuple a) t j node ∨
      addressBit fits (grid.address a t) (places a) ≠ addressBit fits (grid.address a rootSite) (places a))

/-- Starting from a blank layer of a child, repeatedly lift the escape in its
cropped block, continuing in the next enclosing block at any artificial leaf. -/
theorem escape_from_scale (fits : children ≤ 2 ^ bits) (hbits : 0 < bits)
    (tuple : Fin depth → Ω) (s : Fin sites) (a : Fin depth)
    {j : ℕ} (node : Term n j) (inside : (grid.window a s).contains j)
    (blank : (grid.window a s).blank j) (address : (grid.window a s).child j = grid.address a s) :
    ∃ places : Fin depth → Fin bits, ∃ word,
      turns word + 1 ≤ (depth - a.val) * (M + 1) ∧
      Path (SafeFrom grid marking fits tuple s a.val places) node word := by
  classical
  generalize hdist : depth - a.val = distance
  induction distance using Nat.strong_induction_on generalizing a j with
  | h distance ih =>
    obtain ⟨bad, hbad, dirs, hturns, hcutPath⟩ := marking.escape a (grid.blockId a s) (tuple a) node inside blank
    obtain ⟨k, last, front, hterminal⟩ := lift_cut_path node inside.1 inside.2 hcutPath
    have hchoose : ∃ place : Fin bits, ∀ c : Fin children, bad = some c →
        addressBit fits c place ≠ addressBit fits (grid.address a s) place := by
      cases bad with
      | none => exact ⟨⟨0, hbits⟩, fun _ h => by cases h⟩
      | some c =>
        have hne : c ≠ grid.address a s := fun h => hbad (congrArg some (h.trans address.symm))
        obtain ⟨place, hplace⟩ := different_address_bit fits hne
        refine ⟨place, fun c' he => ?_⟩
        have h := Option.some.inj he
        simpa only [← h] using hplace
    obtain ⟨place, hplace⟩ := hchoose
    have localSafe (places : Fin depth → Fin bits) (heq : places a = place) :
        Prefix (SafeFrom grid marking fits tuple s a.val places) node dirs last := by
      apply front.weaken
      intro l subterm hfront t hsite _
      refine ⟨a, le_rfl, ?_⟩
      by_cases hm : marking.atMicro grid a (tuple a) t l subterm
      · have hm' := (marking.same_on_window grid ⟨hfront.1, hfront.2.1⟩ hsite).mpr hm
        have hchild := hfront.2.2 hm'
        rw [grid.childOfMicro ⟨hfront.1, hfront.2.1⟩ hsite] at hchild
        exact Or.inr (heq.symm ▸ hplace _ hchild)
      · exact Or.inl hm
    have hfinish (hleaf : last = .leaf k) : ∃ places : Fin depth → Fin bits, ∃ word,
        turns word + 1 ≤ distance * (M + 1) ∧
        Path (SafeFrom grid marking fits tuple s a.val places) node word := by
      let places : Fin depth → Fin bits := fun _ => place
      let lifted := localSafe places rfl
      have hf : Path (SafeFrom grid marking fits tuple s a.val places) last [] := by
        subst last
        exact .leaf k lifted.end_valid
      refine ⟨places, dirs, ?_, by simpa using lifted.finish_path hf⟩
      exact (Nat.add_le_add_right hturns 1).trans (Nat.le_mul_of_pos_left _ (by omega))
    rcases hterminal with hleaf | hboundary
    · exact hfinish hleaf
    by_cases hnext : a.val + 1 < depth
    · let next : Fin depth := ⟨a.val + 1, hnext⟩
      have hentry := grid.nextEntry a next s k rfl hboundary
      have hshort : depth - next.val < distance := by dsimp [next]; omega
      obtain ⟨laterPlaces, laterWord, ht, later⟩ := ih (depth - next.val) hshort next last
        hentry.1 hentry.2.1 hentry.2.2 rfl
      let places := Function.update laterPlaces a place
      have hlo : places a = place := by simp [places]
      have tail : Path (SafeFrom grid marking fits tuple s a.val places) last laterWord := by
        apply later.weaken
        intro l subterm hh t hsite hne
        obtain ⟨b, hb, hbs⟩ := hh t hsite hne
        have hba : b ≠ a := fun he => by simp [he, next] at hb
        have hsame : places b = laterPlaces b := Function.update_of_ne hba _ _
        exact ⟨b, by dsimp [next] at hb; omega, by simpa only [hsame] using hbs⟩
      refine ⟨places, dirs ++ laterWord, ?_, (localSafe places hlo).finish_path tail⟩
      have hbudget : distance = (depth - next.val) + 1 := by dsimp [next]; omega
      have hjoin := turns_append_le dirs laterWord
      rw [hbudget, Nat.add_mul, one_mul]
      omega
    · have he := grid.outermost a s (by omega)
      have houter : k = 0 ∨ k = n := hboundary.imp (fun h => h.trans he.1) (fun h => h.trans he.2)
      exact hfinish (leaf_at_outermost last houter)

/-- From a micro root, the initial part of the path is straight and remains
in its fine site. Subsequent escape joins are charged one turn each. -/
theorem micro_escape (fits : children ≤ 2 ^ bits) (hbits : 0 < bits) (hdepth : 0 < depth)
    (tuple : Fin depth → Ω) {j : ℕ} {s : Fin sites} (node : Term n j) (hsite : grid.site j = some s) :
    ∃ places : Fin depth → Fin bits, ∃ word, turns word ≤ depth * (M + 1) ∧
      Path (SafeFrom grid marking fits tuple s 0 places) node word := by
  obtain ⟨len, hs⟩ := exists_straight_path (node.cut (grid.firstLayer s) (grid.lastLayer s)) false
  have hinside := grid.fineContains hsite
  obtain ⟨k, last, front, hterminal⟩ := lift_cut_path node hinside.1 hinside.2 hs
  have hstraight := straight_turns_zero false len
  have transport (places : Fin depth → Fin bits) :
      Prefix (SafeFrom grid marking fits tuple s 0 places) node (List.replicate len false) last := by
    apply front.weaken
    intro l subterm hmem t hsite' hne
    exact (hne (grid.fineOwner hmem.1 hmem.2.1 hsite')).elim
  rcases hterminal with hleaf | hboundary
  · let places : Fin depth → Fin bits := fun _ => ⟨0, hbits⟩
    have hp := transport places
    have hlast : Path (SafeFrom grid marking fits tuple s 0 places) last [] := by
      subst last
      exact .leaf k hp.end_valid
    refine ⟨places, _, ?_, by simpa using hp.finish_path hlast⟩
    omega
  · let first : Fin depth := ⟨0, hdepth⟩
    have he := grid.firstEntry first s k rfl hboundary
    obtain ⟨places, laterWord, hturns, hlater⟩ := escape_from_scale grid marking fits hbits tuple s first last he.1 he.2.1 he.2.2
    refine ⟨places, _, ?_, (transport places).finish_path hlater⟩
    have hjoin := turns_append_le (List.replicate len false) laterWord
    change turns laterWord + 1 ≤ (depth - 0) * (M + 1) at hturns
    rw [Nat.sub_zero] at hturns
    omega

end EscapeAssembly

/-- The common tuple number and one recorded position and bit at each scale. -/
abbrev EmittedIndex (q depth bits : ℕ) := Fin (q ^ (7 * depth)) × (Fin depth → Fin bits × Fin 2)

theorem emitted_index_count {q depth bits : ℕ} (hbits : 2 * bits ≤ q) :
    Fintype.card (EmittedIndex q depth bits) ≤ q ^ (8 * depth) := by
  calc
    Fintype.card (EmittedIndex q depth bits) = q ^ (7 * depth) * (2 * bits) ^ depth := by
      simp [EmittedIndex, Nat.mul_comm bits 2]
    _ ≤ q ^ (7 * depth) * q ^ depth := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbits depth)
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- The one-scale marking applied in the blocks of a hierarchy yields
avoiding indices with the manuscript's turn budget. -/
theorem avoiding_indices_of_marking {n sites children depth bits q M : ℕ} {Ω : Type} [Fintype Ω]
    (law : FiniteLaw Ω) (hq : 2 ≤ q) (hdepth : 0 < depth) (hlarge : Fintype.card Ω ≤ depth)
    (fits : children ≤ 2 ^ bits) (hbits : 0 < bits) (grid : BlockGrid n sites children depth)
    (marking : grid.Marking law ((q : ℝ)⁻¹ ^ 5) M) :
    ∃ emit : (j : ℕ) → Term n j → Option (EmittedIndex q depth bits),
      AvoidingIndices grid.site emit (depth * (M + 1)) := by
  classical
  obtain ⟨samples, hsamples⟩ := manuscript_hitting_list law hq hdepth hlarge
  have chooseData (j : ℕ) (node : Term n j) (hj : j ≤ n) (s : Fin sites) (hs : grid.site j = some s) :
      ∃ tuple : Fin (q ^ (7 * depth)), ∃ places : Fin depth → Fin bits, ∃ word,
        (∀ a, marking.atMicro grid a (samples tuple a) s j node) ∧
        turns word ≤ depth * (M + 1) ∧
        Path (SafeFrom grid marking fits (samples tuple) s 0 places) node word := by
    let box : Fin depth → Finset Ω := fun a => Finset.univ.filter fun x => marking.atMicro grid a x s j node
    have hdense (a : Fin depth) : (q : ℝ)⁻¹ ^ 5 ≤ law.mass (box a) := marking.dense a node hj hs
    obtain ⟨tuple, htuple⟩ := hsamples box hdense
    have hall (a : Fin depth) : marking.atMicro grid a (samples tuple a) s j node :=
      (Finset.mem_filter.mp (htuple a)).2
    obtain ⟨places, word, ht, hp⟩ := micro_escape grid marking fits hbits hdepth (samples tuple) node hs
    exact ⟨tuple, places, word, hall, ht, hp⟩
  choose tuple places word marksAll budget visits using chooseData
  let selected (j : ℕ) (node : Term n j) (hj : j ≤ n) (s : Fin sites) (hs : grid.site j = some s) :
      EmittedIndex q depth bits :=
    (tuple j node hj s hs, fun a => (places j node hj s hs a, addressBit fits (grid.address a s) (places j node hj s hs a)))
  let emit (j : ℕ) (node : Term n j) : Option (EmittedIndex q depth bits) :=
    if good : j ≤ n ∧ ∃ s, grid.site j = some s then
      some (selected j node good.1 good.2.choose good.2.choose_spec)
    else none
  have hemit (j : ℕ) (node : Term n j) (hj : j ≤ n) (s : Fin sites) (hs : grid.site j = some s) :
      emit j node = some (selected j node hj s hs) := by
    have hg : j ≤ n ∧ ∃ t, grid.site j = some t := ⟨hj, s, hs⟩
    have hsame (t : Fin sites) (ht : grid.site j = some t) : selected j node hg.1 t ht = selected j node hj s hs := by
      have he : t = s := Option.some.inj (ht.symm.trans hs)
      subst t
      rfl
    simp only [emit, dite_eq_left hg]
    exact congrArg some (hsame _ _)
  refine ⟨emit, ⟨?_⟩⟩
  intro j s node hj hs
  refine ⟨selected j node hj s hs, word j node hj s hs, hemit j node hj s hs, budget j node hj s hs, ?_⟩
  apply (visits j node hj s hs).weaken
  intro k subterm hsafe he
  have hk : k ≤ n := by
    by_contra hnot
    simp [emit, hnot] at he
  cases hsite : grid.site k with
  | none =>
    have hbad : ¬(k ≤ n ∧ ∃ t, grid.site k = some t) := by
      rintro ⟨_, t, hh⟩
      simp [hsite] at hh
    simp [emit, hbad] at he
  | some t =>
    rw [hemit k subterm hk t hsite] at he
    have hindices := Option.some.inj he
    have htup : tuple k subterm hk t hsite = tuple j node hj s hs := congrArg Prod.fst hindices
    by_contra! hne
    have hdifferent : t ≠ s := fun h => hne (congrArg some h)
    obtain ⟨a, _, hbad⟩ := hsafe t hsite hdifferent
    rcases hbad with hbad | hbad
    · apply hbad
      rw [← htup]
      exact marksAll k subterm hk t hsite a
    · have hpair := congrFun (congrArg Prod.snd hindices) a
      have hplace : places k subterm hk t hsite a = places j node hj s hs a := congrArg Prod.fst hpair
      have hbit := congrArg Prod.snd hpair
      change addressBit fits (grid.address a t) (places k subterm hk t hsite a) =
        addressBit fits (grid.address a s) (places j node hj s hs a) at hbit
      exact hbad (hplace ▸ hbit)

/-- For `L = (q^C)^depth` the number of possible emitted indices obeys the
real-power bound used for the label alphabet. -/
theorem emitted_index_count_real {q depth bits C : ℕ} (hq : 0 < q) (hC : 0 < C)
    (hbits : 2 * bits ≤ q) :
    (Fintype.card (EmittedIndex q depth bits) : ℝ) ≤
      (((q ^ C) ^ depth : ℕ) : ℝ) ^ (8 / (C : ℝ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  calc
    _ ≤ ((q ^ (8 * depth) : ℕ) : ℝ) := by exact_mod_cast emitted_index_count (depth := depth) hbits
    _ = (q : ℝ) ^ ((8 * depth : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
    _ = ((q : ℝ) ^ ((C * depth : ℕ) : ℝ)) ^ (8 / (C : ℝ)) := by
      rw [← Real.rpow_mul hq'.le]
      congr 1
      push_cast
      field_simp
    _ = _ := by simp only [Real.rpow_natCast, Nat.cast_pow, pow_mul]

end HirschJournal.NativeStates
