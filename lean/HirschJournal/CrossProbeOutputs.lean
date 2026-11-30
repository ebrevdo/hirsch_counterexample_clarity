import HirschJournal.SubtreeOutputs
import HirschJournal.PositiveProbe

/-!
# The same physical output classes at all probes

Each occurrence of a local output class is indexed by the same request
path at another probe, even though the sets of signal rows differ. A
common scale at every height then gives equal physical linear forms.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha T S₁ S₂ : Type} [DecidableEq Client]
variable [Fintype L] [Fintype C] [Fintype T] [Fintype S₁] [Fintype S₂]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time₁ time₂ slope : ℝ) (probe₁ probe₂ : C → ℝ)
variable (load₁ : ModulePlacement Client L C Alpha → LevelSlice L C T S₁)
variable (load₂ : ModulePlacement Client L C Alpha → LevelSlice L C T S₂)

local notation "N₁" => nativeSlice fallback ms time₁ slope probe₁ load₁
local notation "N₂" => nativeSlice fallback ms time₂ slope probe₂ load₂
local notation "R₁" => classRoute fallback ms time₁ slope probe₁ load₁
local notation "R₂" => classRoute fallback ms time₂ slope probe₂ load₂

theorem class_at_other_probe :
    ∀ (height : ℕ) (m : ModulePlacement Client L C Alpha) (k : ((N₁) height m).Class),
      ∃ j : ((N₂) height m).Class, (R₁) height m k = (R₂) height m j := by
  intro height
  induction height with
  | zero => exact fun _ _ => ⟨(),rfl⟩
  | succ h ih =>
    intro m k
    rcases k with ⟨i,b⟩ | ⟨j,k⟩
    · cases b
      · exact ⟨.inl (i,false),rfl⟩
      · exact ⟨.inl (i,true),rfl⟩
    · let child := (children ms m.1 h).get j
      let label := (child.2.parent.map Prod.snd).getD fallback
      obtain ⟨k',hk⟩ := ih child k
      refine ⟨.inr ⟨j,k'⟩,?_⟩
      change {(R₁) h child k with path := ((R₁) h child k).path ++ [(m.1,label,h+1)]} =
        {(R₂) h child k' with path := ((R₂) h child k').path ++ [(m.1,label,h+1)]}
      rw [hk]

theorem propagated_class_at_other_probe (height : ℕ) (m : ModulePlacement Client L C Alpha)
    (k : ParentSlice.ChildClasses (childSlice fallback ms time₁ slope probe₁ load₁ m height)) :
    ∃ j : ParentSlice.ChildClasses (childSlice fallback ms time₂ slope probe₂ load₂ m height),
      (R₁) (height+1) m (.inr k) = (R₂) (height+1) m (.inr j) := by
  obtain ⟨j,k⟩ := k
  let child := (children ms m.1 height).get j
  let label := (child.2.parent.map Prod.snd).getD fallback
  obtain ⟨k',hk⟩ := class_at_other_probe fallback ms time₁ time₂ slope probe₁ probe₂ load₁ load₂ height child k
  refine ⟨⟨j,k'⟩,?_⟩
  change {(R₁) height child k with path := ((R₁) height child k).path ++ [(m.1,label,height+1)]} =
    {(R₂) height child k' with path := ((R₂) height child k').path ++ [(m.1,label,height+1)]}
  rw [hk]

theorem output_normal_of_equal_routes (ε : ℕ → ℝ)
    (scale₁ : ∀ n ∈ ms, 0 < n.2.height → (load₁ n).data.ε = ε n.2.height)
    (scale₂ : ∀ n ∈ ms, 0 < n.2.height → (load₂ n).data.ε = ε n.2.height)
    (height : ℕ) (m : ModulePlacement Client L C Alpha) (hm : m ∈ ms) (hh : m.2.height = height)
    (k : ((N₁) height m).Class) (j : ((N₂) height m).Class)
    (same : (R₁) height m k = (R₂) height m j) (c : C)
    (y : Declared (entries ms) → ℝ) :
    ((N₁) height m).output k c (y ∘ declaredNames fallback ms time₁ slope probe₁ load₁ hm hh) =
    ((N₂) height m).output j c (y ∘ declaredNames fallback ms time₂ slope probe₂ load₂ hm hh) := by
  let full := Coordinate.extend (declaredIn (entries ms)) y
  have eq₁ : full ∘ coordinateNames fallback ms time₁ slope probe₁ load₁ height m =
      y ∘ declaredNames fallback ms time₁ slope probe₁ load₁ hm hh := by
    funext i
    exact Coordinate.extend_at (declaredIn (entries ms)) y (declaredNames fallback ms time₁ slope probe₁ load₁ hm hh i)
  have eq₂ : full ∘ coordinateNames fallback ms time₂ slope probe₂ load₂ height m =
      y ∘ declaredNames fallback ms time₂ slope probe₂ load₂ hm hh := by
    funext i
    exact Coordinate.extend_at (declaredIn (entries ms)) y (declaredNames fallback ms time₂ slope probe₂ load₂ hm hh i)
  rw [← eq₁, ← eq₂, native_output_normal fallback ms time₁ slope probe₁ load₁ ε height m hm hh scale₁,
    native_output_normal fallback ms time₂ slope probe₂ load₂ ε height m hm hh scale₂]
  rw [same]

end HirschJournal.Scheduler.Layout
