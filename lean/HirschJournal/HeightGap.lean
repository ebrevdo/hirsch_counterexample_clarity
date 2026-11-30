import HirschJournal.CompleteProbeService

/-!
# Color gaps at every height of the §4 scheduler

The same two affine arms that install leaf floors give the leaf gap.
The direct and propagated pair rows give the higher gaps. A uniform
margin at every height gives both the required child pair gaps and a
cap on the raises passed down to the child.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha T S : Type} [DecidableEq Client]
variable [Fintype L] [Fintype C] [Fintype T] [Fintype S]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C Alpha → LevelSlice L C T S)

structure UniformGaps where
  eta : ℕ → ℝ
  positive : ∀ t, 0 < eta t
  leaf : eta 0 ≤ 1
  slopeNonneg : 0 ≤ slope
  separated : ∀ c d, c ≠ d → 3 < slope * |probes c - probes d|
  localEta : ∀ m ∈ ms, 0 < m.2.height →
    eta m.2.height = (load m).data.ε * (load m).data.lambda / 4
  δ : ∀ m ∈ ms, 0 < m.2.height → 16 * (load m).data.δ = eta (m.2.height-1)

variable {fallback ms time slope probes load}
variable (g : UniformGaps ms slope probes load)

theorem UniformGaps.native_pair (fallback : L) (time : ℝ) (height : ℕ)
    (m : ModulePlacement Client L C Alpha) (hm : m ∈ ms) (hHeight : m.2.height = height) :
    (nativeSlice fallback ms time slope probes load height m).PairGap (g.eta height) := by
  cases height with
  | zero =>
    have h := leafSlice_pair_gap (time := time) probes (fun _ => 0)
      (fun _ => le_rfl) g.slopeNonneg g.separated
    intro U p feasible k pair left right
    exact g.leaf.trans (h U p feasible k pair left right)
  | succ height =>
    have h := ParentSlice.assembled_pair_gap (load m).data
      (childSlice fallback ms time slope probes load m height) (childLabel fallback ms m height)
      (fun _ _ => 0) (fun _ _ => le_rfl) (load m).epsNonnegative
      (load m).priceNonnegative (load m).signalNonnegative
    rw [← g.localEta m hm (by omega), hHeight] at h
    exact h

include g in
theorem UniformGaps.child_pair (fallback : L) (time : ℝ) (height : ℕ)
    (m : ModulePlacement Client L C Alpha) (hm : m ∈ ms) (hHeight : m.2.height = height+1)
    (j : kids ms m height) :
    (childSlice fallback ms time slope probes load m height j).PairGap (16 * (load m).data.δ) := by
  have hδ := g.δ m hm (by omega)
  rw [hHeight, Nat.add_sub_cancel] at hδ
  rw [hδ]
  exact g.native_pair fallback time height (childAt ms m height j)
    (child_at_mem ms m height j) (child_at_height ms m height j)

omit [Fintype L] [Fintype C] [Fintype T] [Fintype S] in
theorem UniformGaps.child_cap (height : ℕ)
    (m : ModulePlacement Client L C Alpha) (hm : m ∈ ms) (hHeight : m.2.height = height+1)
    (j : kids ms m height) :
    2 * (load m).data.δ ≤ g.eta (childAt ms m height j).2.height := by
  rw [child_at_height]
  have hδ := g.δ m hm (by omega)
  rw [hHeight, Nat.add_sub_cancel] at hδ
  linarith [g.positive height]

variable [DecidableEq L] [Fintype Alpha]

theorem UniformGaps.root_pair (fallback : L) (time : ℝ) (h H : ℕ)
    (roots : List (ResourceRequest Client L Alpha (h+2*H)))
    (g : UniformGaps (placed (C := C) fallback roots) slope probes load)
    (a : Roots (placed (C := C) fallback roots)) :
    (rootChild fallback (placed fallback roots) time slope probes load a).PairGap (g.eta h) := by
  have hHeight := roots_have_initial_height fallback h H roots a
  have hh := congrArg g.eta hHeight
  rw [← hh]
  exact g.native_pair fallback time a.val.2.height a.val a.property.1 rfl

end HirschJournal.Scheduler.Layout
