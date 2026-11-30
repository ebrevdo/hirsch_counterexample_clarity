import HirschJournal.NumericalTowerDriver

/-!
# The finite tower with its actual time arrangement

The recursive constructor records the exact partition used by the
previous height, so its sites can be used to compute the affine child
continuations at the next height. Marked query colors are preserved
and the chosen small quadratics give the recorded allowance.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout.Panel

open _root_.HirschJournal.Scheduler.Localization

variable {P : Type}

structure TimePartition (time : P → ℝ) where
  count : ℕ
  blocks : Blocks count
  block : P → Fin count
  inBlock : ∀ p, time p ∈ Icc (blocks.lower (block p)) (blocks.upper (block p))

def TranslationPlan.partition {time : P → ℝ} (d : TranslationPlan time) : TimePartition time :=
  ⟨d.count,d.blocks,d.block,d.inBlock⟩

variable {Client L C Alpha T Site Bundle : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype P]
variable {ms : List (ModulePlacement Client L C Alpha)}
variable {shape : Panel (T := T) (P := P) ms} {fallback : L} {ownerHeight : Client → ℕ}

def LeafAuthor.partition (leaf : LeafAuthor shape ownerHeight) : TimePartition shape.time :=
  ⟨leaf.count,leaf.blocks,leaf.block,leaf.inBlock⟩

def PositiveAuthor.partition {height : ℕ} {built : Prefix shape fallback ownerHeight (height+1)}
    (step : PositiveAuthor built) : TimePartition shape.time :=
  ⟨step.count,step.blocks,step.block,step.inBlock⟩

variable (plan : ℕ → TimePartition shape.time) (color : P → C) (top : ℕ)

/-- Besides the exact rows and local numeric certifiers, keep the
specified preceding partition and the curvature used there. -/
structure ScheduledPrefix (Site Bundle : Type) (shape : Panel (T := T) (P := P) ms)
    (fallback : L) (ownerHeight : Client → ℕ) (plan : ℕ → TimePartition shape.time)
    (color : P → C) (top height : ℕ) where
  data : NumericalPrefix Site Bundle shape fallback ownerHeight (height+1)
  partition : data.built.last.partition = plan height
  curvature : data.built.last.κ = if height = top then 0 else data.built.eta height / 128
  colors : ∀ p m, m ∈ ms → m.2.height ≤ height → (data.built.load p m).data.color = color p

variable {plan color top}

/-- The necessary typed inputs supplied by the one-level numerical
choice, which is free to look at the actual prior installed shift. -/
structure ScheduledAuthor {height : ℕ}
    (old : ScheduledPrefix Site Bundle shape fallback ownerHeight plan color top height) where
  numeric : NumericalAuthor old.data
  partition : numeric.install.partition = plan (height+1)
  curvature : numeric.install.κ = if height+1 = top then 0 else numeric.install.eta / 128
  colors : ∀ p m, m ∈ ms → m.2.height = height+1 → (numeric.install.load p m).data.color = color p

variable {height : ℕ}
variable {old : ScheduledPrefix Site Bundle shape fallback ownerHeight plan color top height}

def ScheduledAuthor.next (step : ScheduledAuthor old) :
    ScheduledPrefix Site Bundle shape fallback ownerHeight plan color top (height+1) where
  data := step.numeric.next
  partition := step.partition
  curvature := by
    have e : step.numeric.next.built.eta (height + 1) = step.numeric.install.eta := by
      change Function.update old.data.built.eta (height+1) step.numeric.install.eta (height+1) = _
      rw [Function.update_self]
    change step.numeric.install.κ = if height+1 = top then 0 else step.numeric.next.built.eta (height+1) / 128
    rw [e]
    exact step.curvature
  colors := by
    intro p m hm below
    by_cases h : m.2.height = height+1
    · exact step.colors p m hm h
    · have hb : m.2.height ≤ height := by omega
      change (step.numeric.install.load p m).data.color = color p
      rw [← step.numeric.install.agreed p m hm (by omega)]
      exact old.colors p m hm hb

/-- Build every height using the prescribed successive episode blocks.
The factory receives the prior partition equality and its true
hinge/quadratic translation rather than a preselected upper load. -/
def compileScheduled (leaf : LeafAuthor shape ownerHeight)
    (leafPartition : leaf.partition = plan 0)
    (leafCurvature : leaf.κ = if 0 = top then 0 else (1/2 : ℝ) / 128)
    (leafColors : ∀ p m, m ∈ ms → m.2.height = 0 → (leaf.load p m).data.color = color p)
    (make : ∀ j < top,
      (built : ScheduledPrefix Site Bundle shape fallback ownerHeight plan color top j) → ScheduledAuthor built) :
    ∀ j ≤ top, ScheduledPrefix Site Bundle shape fallback ownerHeight plan color top j
  | 0, _ => ⟨leaf.startNumerical,leafPartition,leafCurvature,
      fun p m hm height => leafColors p m hm (by omega)⟩
  | j+1, hj => (make j (by omega) (compileScheduled leaf leafPartition leafCurvature leafColors make j (by omega))).next

end HirschJournal.Scheduler.Layout.Panel
