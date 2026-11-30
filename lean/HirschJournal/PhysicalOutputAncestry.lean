import HirschJournal.DriverFootprints
import HirschJournal.PhysicalSupports

/-!
# One-output and paired-output ancestry in the installed scheduler (§6)

Both colors of a class follow the same resource route. The route
contributes at most two charged coordinates per step even for a pair.
-/

noncomputable section
open scoped BigOperators

namespace HirschJournal.Scheduler.Layout

open SupportCount

variable {Client L C A : Type}
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype A] [DecidableEq L]

/-- A selected class contributes at most two coordinates per resource
level and four at its origin, even when both colors are used. The
bound includes the actual declared request ancestors. -/
theorem physical_two_color_ancestry (first : L) (h H : ℕ)
    (roots : List (ResourceRequest Client L A (h+2*H)))
    (ε : ℕ → ℝ) (hε : ∀ h, 0 < ε h)
    (unique : ((modules first (h+2*H) roots (Placement.initial (Color := C) h H)).map Prod.fst).Nodup) :
    let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
    let ms := modules first (h+2*H) roots p
    let _ : DecidableEq (Declared (entries ms)) := Classical.decEq _
    ∀ (k : ProducedClass ms) (c d : C) (seed : Finset (Declared (entries ms))),
      (∀ i ∈ seed, let output := allPhysicalOutputs ms (reaches_root first h H roots) ε hε
        0 < coefficient (output.value k c) i ∨ 0 < coefficient (output.value k d) i) →
      (Request.ancestorNames H (declaredList (entries ms) H .root) seed).card ≤ 2*(h+2*H)+4 := by
  classical
  let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
  let ms := modules first (h+2*H) roots p
  dsimp only
  intro k c d seed good
  let : DecidableEq (Coordinate Client L C) := Classical.decEq _
  let : DecidableEq (Declared (entries ms)) := Classical.decEq _
  let m := origin ms k
  let output := allPhysicalOutputs ms (reaches_root first h H roots) ε hε
  let cls := directOfLocal k.2
  let traced := tracedModules first (h+2*H) roots p (fun _ => [])
  have htrace : m ∈ traced.map Prod.fst := by
    change m ∈ (tracedModules first (h+2*H) roots p (fun _ => [])).map Prod.fst
    rw [traced_modules_project]
    exact origin_mem ms k
  obtain ⟨⟨origin,trail⟩,found,eq⟩ := List.mem_map.mp htrace
  change origin = m at eq
  subst origin
  have len : trail.length ≤ h+2*H := by
    simpa using traced_length first (h+2*H) roots p (fun _ => []) 0 (by simp) (m,trail) found
  let steps := trail.toFinset
  let direct := chargedOrigin (Color := C) m.1 cls
  let F (color : C) := steps.biUnion (fun e => (stepCharge ε e).charge color) ∪ direct.charge color
  let G := steps.biUnion (fun e => (stepCharge ε e).charge c ∪ (stepCharge ε e).charge d) ∪
    (direct.charge c ∪ direct.charge d)
  have closed (color : C) : Request.ancestorNames H (schedulerList (entries ms) H .root) (F color) ⊆ F color := by
    have claim := routeFootprint_closed first h H roots {m.1} (fun _ => m.2) (fun _ => trail)
      (fun _ => cls) color ε unique
      (fun i hi => by obtain rfl := Finset.mem_singleton.mp hi; exact found)
      (fun _ _ => directOfLocal_valid k.2)
    simpa only [routeFootprint, Finset.singleton_biUnion, F, steps, direct] using claim
  have inclusion : F c ∪ F d ⊆ G := by
    intro coord hc
    rcases Finset.mem_union.mp hc with left | right
    · rcases Finset.mem_union.mp left with edge | orig
      · obtain ⟨e,he,hm⟩ := Finset.mem_biUnion.mp edge
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_union_left _ hm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ orig)
    · rcases Finset.mem_union.mp right with edge | orig
      · obtain ⟨e,he,hm⟩ := Finset.mem_biUnion.mp edge
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_union_right _ hm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ orig)
  have count : G.card ≤ 2*(h+2*H)+4 := by
    have origins := direct.pair_charge_card c d
    have med : (steps.biUnion (fun e => (stepCharge ε e).charge c ∪ (stepCharge ε e).charge d)).card ≤
        2*(h+2*H) := calc
      _ ≤ ∑ e ∈ steps, ((stepCharge ε e).charge c ∪ (stepCharge ε e).charge d).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ steps, 2 := Finset.sum_le_sum fun e _ => (stepCharge ε e).pair_charge_card c d
      _ = 2*steps.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ ((List.toFinset_card_le _).trans len)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add med origins)
  let emb := declaredIn (entries ms)
  have supports (color : C) (i : Declared (entries ms)) (pos : 0 < coefficient (output.value k color) i) :
      emb i ∈ F color := by
    have equality := physical_output_trace (C := C) first h H roots ε hε unique k color trail found
    change 0 < coefficient (output.value k color) i at pos
    rw [equality] at pos
    simp only [coefficient, LinearMap.comp_apply, Pi.basisFun_apply, Coordinate.extend_single] at pos
    have f := support_propagate (stepCharge ε) trail (directNormal m.1 color cls) color
      (mem_support.mpr (ne_of_gt pos))
    rcases Finset.mem_union.mp f with edges | start
    · exact Finset.mem_union_left _ edges
    · apply Finset.mem_union_right
      apply direct.support_subset_charge color
      change emb i ∈ support ((chargedOrigin m.1 cls).form color)
      rw [chargedOrigin_form]
      exact start
  have seedWithin : seed.image emb ⊆ F c ∪ F d := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rcases good j hj with one | two
    · exact Finset.mem_union_left _ (supports c j one)
    · exact Finset.mem_union_right _ (supports d j two)
  rw [← Finset.card_image_of_injective _ emb.injective, ← Request.ancestorNames_embed, rename_declaredList]
  apply (Finset.card_le_card (Request.ancestorNames_mono _ _ seedWithin)).trans
  rw [Request.ancestorNames_union]
  exact (Finset.card_le_card ((Finset.union_subset_union (closed c) (closed d)).trans inclusion)).trans count

end HirschJournal.Scheduler.Layout
