import HirschJournal.RequestLayout
import HirschJournal.ModuleRows

/-!
# The installed representative hierarchy

Price routing is the only operation that changes a module's attachment;
each such edge drops its height by one. The output class originates at
its client and its normal then propagates along the attachment chain.
Common and color advances do not change this chain.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Scheduler.Layout

variable {Client Label Color Alpha : Type}

namespace Placement

theorem route_parent [DecidableEq Label] {first : Label}
    {p next : Placement Client Label Color Alpha} {client : Client}
    {letter : Letter Label Alpha} (h : p.route first client letter = some next) :
    (next.height = p.height ∧ next.parent = p.parent) ∨
      ∃ i, next.height + 1 = p.height ∧ next.parent = some (client, i) := by
  cases letter with
  | price i =>
    by_cases hh : 0 < p.height
    · simp [route, hh] at h
      subst next
      refine Or.inr ⟨i, ?_, rfl⟩
      simp [down]
      omega
    · simp [route, hh] at h
  | common i part a =>
    by_cases hh : 0 < p.height ∧ 0 < p.commonDepth
    · simp [route, hh] at h
      subst next
      exact Or.inl ⟨rfl, rfl⟩
    · simp [route, hh] at h
  | color i part a =>
    by_cases hh : 0 < p.colorDepth ∧ (0 < p.height ∨ i = first ∧ part = false)
    · simp [route, hh] at h
      subst next
      exact Or.inl ⟨rfl, rfl⟩
    · simp [route, hh] at h

end Placement

variable [DecidableEq Label] [Fintype Label] [Fintype Alpha]

/-- Every installed module either has the attachment of the call, or
its price parent is another installed module of height exactly one larger. -/
theorem modules_attach {first : Label} :
    ∀ depth roots (p : Placement Client Label Color Alpha) m,
      m ∈ modules first depth roots p →
      m.2.height ≤ p.height ∧
        ((m.2.height = p.height ∧ m.2.parent = p.parent) ∨
         ∃ pm ∈ modules first depth roots p, ∃ i,
           m.2.height + 1 = pm.2.height ∧ m.2.parent = some (pm.1, i)) := by
  intro depth
  induction depth with
  | zero =>
    intro roots p m hm
    obtain ⟨node, _, rfl⟩ := List.mem_map.mp hm
    exact ⟨le_rfl, Or.inl ⟨rfl, rfl⟩⟩
  | succ depth ih =>
    intro roots p m hm
    obtain ⟨node, hnode, hlist⟩ := List.mem_flatMap.mp hm
    rcases List.mem_cons.mp hlist with rfl | hchildren
    · exact ⟨le_rfl, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hchildren
    cases he : p.route first node.1 a with
    | none => simp [he] at ha
    | some next =>
      rw [he] at ha
      obtain ⟨hle, hattach⟩ := ih (node.2 a) next m ha
      have hroute := Placement.route_parent he
      have hnext : next.height ≤ p.height := by
        rcases hroute with h | ⟨i, h, _⟩
        · exact h.1.le
        · omega
      refine ⟨hle.trans hnext, ?_⟩
      rcases hattach with ⟨hh, hp⟩ | ⟨pm, hpm, i, hh, hp⟩
      · rcases hroute with ⟨h₁, h₂⟩ | ⟨i, h₁, h₂⟩
        · exact Or.inl ⟨hh.trans h₁, hp.trans h₂⟩
        · exact Or.inr ⟨(node.1, p), mem_modules hnode, i, by change m.2.height + 1 = p.height; omega, hp.trans h₂⟩
      · exact Or.inr ⟨pm, modules_child_subset hnode he _ hpm, i, hh, hp⟩

/-- The chain is ordered from the origin's first price parent outward.
Each step records the parent and the price label through which it propagates. -/
inductive AttachmentChain (global : List (ModulePlacement Client Label Color Alpha)) :
    ModulePlacement Client Label Color Alpha →
    ModulePlacement Client Label Color Alpha → List (Client × Label × ℕ) → Prop
  | root {m} (atRoot : m.2.parent = none) : AttachmentChain global m m []
  | step {m parent root path i}
      (parentMember : parent ∈ global)
      (attached : m.2.parent = some (parent.1, i))
      (stepHeight : m.2.height + 1 = parent.2.height)
      (tail : AttachmentChain global parent root path) :
      AttachmentChain global m root ((parent.1, i, parent.2.height) :: path)

omit [DecidableEq Label] [Fintype Label] [Fintype Alpha] in
theorem AttachmentChain.ends_at_root
    {global : List (ModulePlacement Client Label Color Alpha)}
    {m root : ModulePlacement Client Label Color Alpha} {path : List (Client × Label × ℕ)}
    (h : AttachmentChain global m root path) : root.2.parent = none := by
  induction h <;> assumption

/-- Every class produced by a read client has an attachment chain ending
at a root. The remaining distance in height is a terminating measure. -/
theorem reaches_root (first : Label) (h H : ℕ)
    (roots : List (ResourceRequest Client Label Alpha (h + 2 * H))) :
    let global := modules (Color := Color) first (h + 2 * H) roots (Placement.initial h H)
    ∀ m ∈ global, ∃ root ∈ global, ∃ path, AttachmentChain global m root path := by
  let global := modules (Color := Color) first (h + 2 * H) roots (Placement.initial h H)
  change ∀ m ∈ global, ∃ root ∈ global, ∃ path, AttachmentChain global m root path
  suffices claim : ∀ distance m, h - m.2.height = distance → m ∈ global →
      ∃ root ∈ global, ∃ path, AttachmentChain global m root path by
    exact fun m hm => claim _ m rfl hm
  intro distance
  induction distance using Nat.strong_induction_on with
  | h distance ih =>
    intro m hd hm
    have ht := modules_attach (h + 2 * H) roots (Placement.initial h H) m hm
    by_cases hr : m.2.parent = none
    · exact ⟨m, hm, [], .root hr⟩
    rcases ht.2 with ⟨_, he⟩ | ⟨pm, hpm, i, hheight, hparent⟩
    · exact False.elim (hr he)
    have hpmHeight := (modules_attach (h + 2 * H) roots (Placement.initial h H) pm hpm).1
    change pm.2.height ≤ h at hpmHeight
    have hdist : h - pm.2.height < distance := by omega
    obtain ⟨root, hroot, path, hchain⟩ := ih _ hdist pm rfl hpm
    exact ⟨root, hroot, (pm.1, i, pm.2.height) :: path, .step hpm hparent hheight hchain⟩

omit [DecidableEq Label] [Fintype Label] [Fintype Alpha] in
/-- A client with a unique module occurrence has one root for all its
classes and colors. -/
theorem AttachmentChain.unique
    {global : List (ModulePlacement Client Label Color Alpha)}
    (uniqueClient : ∀ m ∈ global, ∀ n ∈ global, m.1 = n.1 → m = n)
    {m left right : ModulePlacement Client Label Color Alpha}
    {leftPath rightPath : List (Client × Label × ℕ)}
    (hl : AttachmentChain global m left leftPath)
    (hr : AttachmentChain global m right rightPath) :
    left = right ∧ leftPath = rightPath := by
  induction hl generalizing right rightPath with
  | root atRoot =>
    cases hr with
    | root => exact ⟨rfl, rfl⟩
    | step _ attached _ _ => simp [atRoot] at attached
  | @step m parent left leftPath i hparent hat hheight htail ih =>
    cases hr with
    | root hroot => simp [hroot] at hat
    | step hother hat' hheight' htail' =>
      have he := Option.some.inj (hat.symm.trans hat')
      obtain ⟨hc, hj⟩ := Prod.mk.inj he
      have hp := uniqueClient _ hparent _ hother hc
      cases hp
      cases hj
      obtain ⟨he, hp⟩ := ih htail'
      exact ⟨he, by rw [hp]⟩

/-- Direct classes are the single leaf output and the F/G classes at
each positive-height label. The class does not include the color. -/
inductive DirectClass (Label : Type)
  | leaf
  | f (i : Label)
  | g (i : Label)

def DirectClass.valid (c : DirectClass Label) (height : ℕ) : Prop :=
  match c with
  | .leaf => height = 0
  | .f _ | .g _ => 0 < height

abbrev PhysicalSpace (Client Label Color : Type) := Coordinate Client Label Color → ℝ

def priceNormal (client : Client) (i : Label) : PhysicalSpace Client Label Color →ₗ[ℝ] ℝ :=
  LinearMap.proj (client, .common i false) + LinearMap.proj (client, .common i true)

def directNormal (client : Client) (color : Color) :
    DirectClass Label → PhysicalSpace Client Label Color →ₗ[ℝ] ℝ
  | .leaf => LinearMap.proj (client, .leaf color)
  | .f i => LinearMap.proj (client, .common i false) + LinearMap.proj (client, .color i false color)
  | .g i => (1/2 : ℝ) • priceNormal client i + LinearMap.proj (client, .color i true color)

/-- Propagate the output one price attachment at a time. In global
installed coordinates the representative is linear. Translation to
local coordinates introduces precisely the affine offsets of ModuleRows. -/
def propagatedNormal (ε : ℕ → ℝ) :
    List (Client × Label × ℕ) → (PhysicalSpace Client Label Color →ₗ[ℝ] ℝ) →
      PhysicalSpace Client Label Color →ₗ[ℝ] ℝ
  | [], output => output
  | (parent, i, height) :: path, output =>
    propagatedNormal ε path (priceNormal parent i + ε height • output)

omit [DecidableEq Label] [Fintype Label] [Fintype Alpha] in
theorem propagated_normal_nonnegative (ε : ℕ → ℝ) (hε : ∀ height, 0 ≤ ε height)
    (path : List (Client × Label × ℕ)) (client : Client) (color : Color)
    (origin : DirectClass Label) (v : PhysicalSpace Client Label Color) (hv : 0 ≤ v) :
    0 ≤ propagatedNormal ε path (directNormal client color origin) v := by
  have inductive_step : ∀ path (out : PhysicalSpace Client Label Color →ₗ[ℝ] ℝ),
      0 ≤ out v → 0 ≤ propagatedNormal ε path out v := by
    intro path
    induction path with
    | nil => exact fun out ho => ho
    | cons head tail ih =>
      obtain ⟨parent, i, height⟩ := head
      intro out ho
      exact ih _ (add_nonneg (add_nonneg (hv _) (hv _)) (mul_nonneg (hε height) ho))
  apply inductive_step
  cases origin with
  | leaf => exact hv _
  | f i => exact add_nonneg (hv _) (hv _)
  | g i => exact add_nonneg (mul_nonneg (by norm_num) (add_nonneg (hv _) (hv _))) (hv _)

/-- Read an output floor back through its price attachments. The rightmost
attachment is handled first, exactly as raised floors descend from a root. -/
def inheritedTarget (ε : ℕ → ℝ) (point : PhysicalSpace Client Label Color) :
    List (Client × Label × ℕ) → ℝ → ℝ
  | [], rootRaise => rootRaise
  | (parent, i, height) :: path, rootRaise =>
    (inheritedTarget ε point path rootRaise - priceNormal parent i point) / ε height

omit [DecidableEq Label] [Fintype Label] [Fintype Alpha] in
/-- The product of the positive height scales converts the local output
slack into the physical red slack. This also verifies equality transfer
through the whole attachment chain. -/
theorem propagated_slack (ε : ℕ → ℝ) (hε : ∀ height, 0 < ε height)
    (point : PhysicalSpace Client Label Color) (path : List (Client × Label × ℕ))
    (output : PhysicalSpace Client Label Color →ₗ[ℝ] ℝ) (rootRaise : ℝ) :
    propagatedNormal ε path output point - rootRaise =
      (path.map fun a => ε a.2.2).prod * (output point - inheritedTarget ε point path rootRaise) := by
  induction path generalizing output with
  | nil => simp [propagatedNormal, inheritedTarget]
  | cons head path ih =>
    obtain ⟨parent, i, height⟩ := head
    rw [propagatedNormal, ih]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      inheritedTarget, List.map_cons, List.prod_cons]
    field_simp [(hε height).ne']
    ring

omit [DecidableEq Label] [Fintype Label] [Fintype Alpha] in
theorem propagated_tight_iff (ε : ℕ → ℝ) (hε : ∀ height, 0 < ε height)
    (point : PhysicalSpace Client Label Color) (path : List (Client × Label × ℕ))
    (output : PhysicalSpace Client Label Color →ₗ[ℝ] ℝ) (rootRaise : ℝ) :
    propagatedNormal ε path output point = rootRaise ↔
      output point = inheritedTarget ε point path rootRaise := by
  have hprod : 0 < (path.map fun a => ε a.2.2).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact hε _
  rw [← sub_eq_zero, propagated_slack ε hε, mul_eq_zero,
    or_iff_right hprod.ne', sub_eq_zero]

end HirschJournal.Scheduler.Layout
