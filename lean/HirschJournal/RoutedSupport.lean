import HirschJournal.RoutedAncestry

/-!
# Shared supports over actual routed resource nodes (§6)

The incoming step is identified by its child occurrence. Representatives
using the same incoming step share its coordinate charge.
-/

noncomputable section

open scoped BigOperators

namespace HirschJournal.Scheduler.Layout

open SupportCount

variable {Client L C A : Type}
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype A] [DecidableEq L]

/-- Charge actual routed forms over the union of their origin nodes and
routed ancestor steps. Each step is counted once even if several red
representatives travel through it. -/
theorem routed_joint_support (first : L) (h H : ℕ)
    (roots : List (ResourceRequest Client L A (h+2*H)))
    (row : Finset Client) (weight : Client → ℝ)
    (place : Client → Placement Client L C A) (route : Client → List (ResourceStep Client L C A))
    (classes : Client → DirectClass L) (color : C) (ε : ℕ → ℝ)
    (hunique : ((modules first (h+2*H) roots (Placement.initial (Color := C) h H)).map Prod.fst).Nodup)
    (valid : ∀ c ∈ row, ((c,place c),route c) ∈
      tracedModules first (h+2*H) roots (Placement.initial h H) (fun _ => [])) :
    let _ : DecidableEq Client := Classical.decEq _
    let _ : DecidableEq (ResourceStep Client L C A) := Classical.decEq _
    let _ : DecidableEq (Coordinate Client L C) := Classical.decEq _
    let steps := row.biUnion (fun c => (route c).toFinset)
    let ancestry := row ∪ steps.image ResourceStep.child
    ∃ footprint : Finset (Coordinate Client L C),
      footprint = steps.biUnion (fun e => (stepCharge ε e).charge color) ∪
        row.biUnion (fun c => (chargedOrigin c (classes c)).charge color) ∧
      support (∑ c ∈ row, weight c • propagatedNormal ε (priceTrail (route c))
        (directNormal c color (classes c))) ⊆ footprint ∧
      (∀ c ∈ row, support (propagatedNormal ε (priceTrail (route c))
        (directNormal c color (classes c))) ⊆ footprint) ∧
      (∀ e ∈ steps, (stepCharge ε e).charge color ⊆ footprint) ∧
      footprint.card ≤ 5*ancestry.card := by
  dsimp only
  let : DecidableEq Client := Classical.decEq _
  let : DecidableEq (ResourceStep Client L C A) := Classical.decEq _
  let : DecidableEq (Coordinate Client L C) := Classical.decEq _
  let steps := row.biUnion (fun c => (route c).toFinset)
  let ancestry := row ∪ steps.image ResourceStep.child
  let edges := steps.biUnion (fun e => (stepCharge ε e).charge color)
  let direct := row.biUnion (fun c => (chargedOrigin c (classes c)).charge color)
  have hstep (e : ResourceStep Client L C A) (he : e ∈ steps) :
      ∃ item ∈ tracedModules first (h+2*H) roots (Placement.initial h H) (fun _ => []), e ∈ item.2 := by
    obtain ⟨c, hc, he⟩ := Finset.mem_biUnion.mp he
    exact ⟨_, valid c hc, List.mem_toFinset.mp he⟩
  have dedup : Set.InjOn ResourceStep.child (steps : Set (ResourceStep Client L C A)) := by
    intro a ha b hb eq
    exact traced_edges_injective first h H roots hunique (hstep a ha) (hstep b hb) eq
  have edgeCount : steps.card ≤ ancestry.card := by
    rw [← Finset.card_image_of_injOn dedup]
    exact Finset.card_le_card Finset.subset_union_right
  have baseCount : row.card ≤ ancestry.card := Finset.card_le_card Finset.subset_union_left
  have individual (c : Client) (hc : c ∈ row) :
      support (propagatedNormal ε (priceTrail (route c)) (directNormal c color (classes c))) ⊆
        edges ∪ direct := by
    intro i hmem
    rw [← charge_fold_eq, ← chargedOrigin_form] at hmem
    have marked := support_propagate (stepCharge ε) (route c) _ color hmem
    rcases Finset.mem_union.mp marked with edge | base
    · obtain ⟨step, belongs, hreach⟩ := Finset.mem_biUnion.mp edge
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨step, Finset.mem_biUnion.mpr ⟨c, hc, belongs⟩, hreach⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨c,hc,(chargedOrigin c (classes c)).support_subset_charge _ base⟩)
  refine ⟨edges ∪ direct, rfl, ?_, individual, ?_, ?_⟩
  · apply (support_sum row _).trans
    intro i hi
    obtain ⟨c, hc, hh⟩ := Finset.mem_biUnion.mp hi
    exact individual c hc (support_smul (weight c) _ hh)
  · exact fun e he i hi => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, he, hi⟩)
  · have he : edges.card ≤ 2*steps.card := calc
      _ ≤ ∑ e ∈ steps, ((stepCharge ε e).charge color).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ steps, 2 := Finset.sum_le_sum fun e _ => (stepCharge ε e).charge_card color
      _ = _ := by simp [Nat.mul_comm]
    have ho : direct.card ≤ 3*row.card := calc
      _ ≤ ∑ c ∈ row, ((chargedOrigin c (classes c)).charge color).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ row, 3 := Finset.sum_le_sum fun c _ => (chargedOrigin c (classes c)).charge_card color
      _ = _ := by simp [Nat.mul_comm]
    change (edges ∪ direct).card ≤ 5*ancestry.card
    exact (Finset.card_union_le _ _).trans (by omega)

omit [Fintype Client] in
/-- Evaluate an actual installed output along the price subsequence of its
traced resource route. The unique mounted client determines the path. -/
theorem physical_output_trace (first : L) (h H : ℕ) (roots : List (ResourceRequest Client L A (h+2*H)))
    (ε : ℕ → ℝ) (hε : ∀ height, 0 < ε height)
    (unique : ((modules first (h+2*H) roots (Placement.initial (Color := C) h H)).map Prod.fst).Nodup) :
    let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
    let ms := modules first (h+2*H) roots p
    ∀ (k : ProducedClass ms) (color : C) (route : List (ResourceStep Client L C A)),
      (origin ms k,route) ∈ tracedModules first (h+2*H) roots p (fun _ => []) →
      (allPhysicalOutputs ms (reaches_root first h H roots) ε hε).value k color =
        (propagate (stepCharge ε) route (directNormal (origin ms k).1 color (directOfLocal k.2))).comp
          (Coordinate.extend (declaredIn (entries ms))) := by
  let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
  let ms := modules first (h+2*H) roots p
  dsimp only
  intro k color route admitted
  let start := origin ms k
  obtain ⟨root, _, tagged⟩ := traced_price_chain (C := C) first h H roots start route admitted
  let chosen := Classical.choose (reaches_root first h H roots start (origin_mem ms k))
  let path := Classical.choose (Classical.choose_spec
    (reaches_root first h H roots start (origin_mem ms k))).2
  have built : AttachmentChain ms start chosen path :=
    Classical.choose_spec (Classical.choose_spec
      (reaches_root first h H roots start (origin_mem ms k))).2
  have nodup : ∀ m ∈ ms, ∀ n ∈ ms, m.1 = n.1 → m = n :=
    fun m hm n hn he => List.inj_on_of_nodup_map unique hm hn he
  have matchPath := (AttachmentChain.unique nodup built tagged).2
  change (propagatedNormal ε path (directNormal start.1 color (directOfLocal k.2))).comp _ = _
  rw [matchPath, charge_fold_eq]

end HirschJournal.Scheduler.Layout
