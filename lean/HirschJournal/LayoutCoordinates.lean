import HirschJournal.LayoutCounts

/-!
# Coordinates inserted by the request layout (§6)

Only the slots used at the module's height are charged. The physical
coordinates are entries of the routed layout offered to scheduler lists.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

variable {Client Label Color Alpha : Type}
variable [Fintype Label] [Fintype Color] [Nonempty Label] [Nonempty Color]

/-- Indices for all the active slot names at this height. -/
def HeightSlots (Label Color : Type) : ℕ → Type
  | 0 => Color
  | _ + 1 => (Label × Bool) ⊕ (Label × Bool × Color)

instance (height : ℕ) : Fintype (HeightSlots Label Color height) := by
  cases height with
  | zero => exact inferInstanceAs (Fintype Color)
  | succ _ => exact inferInstanceAs (Fintype ((Label × Bool) ⊕ (Label × Bool × Color)))

private def slotNames (Label Color : Type) : (height : ℕ) → HeightSlots Label Color height → Slot Label Color
  | 0 => .leaf
  | _ + 1 => Sum.elim (fun pair => .common pair.1 pair.2)
      (fun triple => .color triple.1 triple.2.1 triple.2.2)

omit [Fintype Label] [Fintype Color] [Nonempty Label] [Nonempty Color] in
private theorem live_slot {p : Placement Client Label Color Alpha} {slot : Slot Label Color}
    {key : ListKey Client Label Color Alpha} (used : p.slotKey slot = some key) :
    ∃ index : HeightSlots Label Color p.height, slotNames Label Color p.height index = slot := by
  cases hh : p.height with
  | zero =>
    cases slot with
    | common i part => simp [Placement.slotKey, hh] at used
    | color i part c => simp [Placement.slotKey, hh] at used
    | leaf c => exact ⟨c, rfl⟩
  | succ k =>
    cases slot with
    | leaf c => simp [Placement.slotKey, hh] at used
    | common i part =>
      exact ⟨(Sum.inl (i, part) : (Label × Bool) ⊕ (Label × Bool × Color)), rfl⟩
    | color i part c =>
      exact ⟨(Sum.inr (i, part, c) : (Label × Bool) ⊕ (Label × Bool × Color)), rfl⟩

private theorem height_slots_bound (height : ℕ) :
    Fintype.card (HeightSlots Label Color height) ≤ 4 * Fintype.card Label * Fintype.card Color := by
  have hL : 1 ≤ Fintype.card Label := Fintype.card_pos
  have hC : 1 ≤ Fintype.card Color := Fintype.card_pos
  cases height with
  | zero =>
    change Fintype.card Color ≤ _
    calc
      Fintype.card Color = 1 * Fintype.card Color := (Nat.one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  | succ k =>
    change Fintype.card ((Label × Bool) ⊕ (Label × Bool × Color)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    calc
      _ ≤ Fintype.card Label * 2 * Fintype.card Color +
          Fintype.card Label * (2 * Fintype.card Color) := by
        have hm := Nat.mul_le_mul_left (Fintype.card Label * 2) hC
        rw [Nat.mul_one] at hm
        exact Nat.add_le_add_right hm _
      _ = _ := by ring

/-- Even with repeated layout entries, the installed coordinate names are
bounded by four times the product of label and color counts per module. -/
theorem mounted_coordinate_count (ms : List (ModulePlacement Client Label Color Alpha)) :
    Nat.card {coord : Coordinate Client Label Color // coord ∈ (entries ms).map Prod.fst} ≤
      4 * Fintype.card Label * Fintype.card Color * ms.length := by
  classical
  let seen := ((entries ms).map Prod.fst).toFinset
  have his : Nat.card {coord : Coordinate Client Label Color // coord ∈ (entries ms).map Prod.fst} =
      seen.card := by
    let eq : {coord : Coordinate Client Label Color // coord ∈ (entries ms).map Prod.fst} ≃ ↥seen :=
      Equiv.subtypeEquivProp (funext fun _ => propext List.mem_toFinset.symm)
    rw [Nat.card_congr eq, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [his]
  let coords (j : ModuleIndex ms) : Finset (Coordinate Client Label Color) :=
    Finset.univ.image fun i => (ms[j].1, slotNames Label Color ms[j].2.height i)
  let used := Finset.univ.biUnion coords
  have included : seen ⊆ used := by
    intro x hx
    obtain ⟨⟨coord, key⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨m, hl, hin⟩ := List.mem_flatMap.mp hm
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hl
    change ms[j] = m at hj
    subst m
    obtain ⟨slot, _, hh⟩ := List.mem_filterMap.mp hin
    change (ms[j].2.slotKey slot).map (fun k => ((ms[j].1, slot), k)) = some (coord, key) at hh
    obtain ⟨list, eq, same⟩ := Option.map_eq_some_iff.mp hh
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    obtain ⟨i, hi⟩ := live_slot eq
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨i, Finset.mem_univ _, congrArg (Prod.mk ms[j].1) hi⟩⟩
  apply (Finset.card_le_card included).trans
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _ : ModuleIndex ms, 4 * Fintype.card Label * Fintype.card Color :=
      Finset.sum_le_sum fun j _ => Finset.card_image_le.trans (by
        rw [Finset.card_univ]
        exact height_slots_bound ms[j].2.height)
    _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

end HirschJournal.Scheduler.Layout
