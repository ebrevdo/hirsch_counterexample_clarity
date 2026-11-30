import HirschJournal.PhysicalDriverCharges

/-!
# Local authored scheduler footprints (§6)

Common-coordinate tests use many labels of one module, so their origin
charge grows with the fixed label count. Every label in their support
shares the same routed request ancestors.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

open SupportCount

variable {Client L C A : Type}
variable [Fintype Client] [Fintype L] [Nonempty L] [Fintype C] [Fintype A] [DecidableEq L]

variable [DecidableEq (Coordinate Client L C)]

/-- All unpropagated coordinates of the designated module and two colors. -/
def originSlots (m : ModulePlacement Client L C A) (c d : C) : Finset (Coordinate Client L C) :=
  (Finset.univ : Finset (LocalClasses L m.2.height)).biUnion fun k =>
    (chargedOrigin m.1 (directOfLocal k)).charge c ∪ (chargedOrigin m.1 (directOfLocal k)).charge d

omit [Fintype Client] [Fintype C] [Fintype A] [DecidableEq L] in
theorem originSlots_count (m : ModulePlacement Client L C A) (c d : C) :
    (originSlots m c d).card ≤ 8*Fintype.card L := by
  classical
  unfold originSlots
  calc
    _ ≤ ∑ k : LocalClasses L m.2.height,
      ((chargedOrigin m.1 (directOfLocal k)).charge c ∪ (chargedOrigin m.1 (directOfLocal k)).charge d).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _ : LocalClasses L m.2.height, 4 :=
      Finset.sum_le_sum fun k _ => (chargedOrigin m.1 (directOfLocal k)).pair_charge_card c d
    _ = 4*Fintype.card (LocalClasses L m.2.height) := by simp [Nat.mul_comm]
    _ ≤ 4*(2*Fintype.card L) := Nat.mul_le_mul_left _ (local_class_count L _)
    _ = _ := by ring

omit [Fintype Client] [Fintype L] [Nonempty L] [Fintype C] [Fintype A] [DecidableEq L]
  [DecidableEq (Coordinate Client L C)] in
theorem class_of_valid_direct {height : ℕ} (cls : DirectClass L) (valid : cls.valid height) :
    ∃ k : LocalClasses L height, directOfLocal k = cls := by
  cases cls with
  | leaf =>
    change height = 0 at valid
    subst height
    exact ⟨(),rfl⟩
  | f i =>
    change 0 < height at valid
    cases height with
    | zero => omega
    | succ n => exact ⟨(false,i),rfl⟩
  | g i =>
    change 0 < height at valid
    cases height with
    | zero => omega
    | succ n => exact ⟨(true,i),rfl⟩

omit [Fintype Client] [Nonempty L] [Fintype C] [Fintype A] [DecidableEq L] in
theorem mem_originSlots (m : ModulePlacement Client L C A) (c d : C) (cls : DirectClass L)
    (valid : cls.valid m.2.height) {coord : Coordinate Client L C}
    (charged : coord ∈ (chargedOrigin m.1 cls).charge c ∪ (chargedOrigin m.1 cls).charge d) :
    coord ∈ originSlots m c d := by
  obtain ⟨k,rfl⟩ := class_of_valid_direct cls valid
  exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,charged⟩

omit [Fintype Client] [Nonempty L] [Fintype C] [Fintype A] [DecidableEq L] in
theorem common_in_originSlots (m : ModulePlacement Client L C A) (c d : C) (i : L) (bit : Bool)
    (pos : 0 < m.2.height) : (m.1,.common i bit) ∈ originSlots m c d := by
  apply mem_originSlots m c d (.g i) pos
  apply Finset.mem_union_left _
  cases bit <;> simp [chargedOrigin,OutputOrigin.charge]

omit [Fintype Client] [Nonempty L] [Fintype C] [Fintype A] [DecidableEq L] in
theorem color_in_originSlots (m : ModulePlacement Client L C A) (c d : C) (i : L) (bit : Bool)
    (pos : 0 < m.2.height) {e : C} (two : e = c ∨ e = d) :
    (m.1,.color i bit e) ∈ originSlots m c d := by
  let cls : DirectClass L := if bit then .g i else .f i
  have valid : cls.valid m.2.height := by cases bit <;> exact pos
  apply mem_originSlots m c d cls valid
  rcases two with rfl | rfl
  · apply Finset.mem_union_left _
    cases bit <;> simp [cls,chargedOrigin,OutputOrigin.charge]
  · apply Finset.mem_union_right _
    cases bit <;> simp [cls,chargedOrigin,OutputOrigin.charge]

omit [Fintype Client] [Nonempty L] [Fintype C] [Fintype A] [DecidableEq L] in
theorem leaf_in_originSlots (m : ModulePlacement Client L C A) (c d : C)
    (zero : m.2.height = 0) {e : C} (two : e = c ∨ e = d) :
    (m.1,.leaf e) ∈ originSlots m c d := by
  apply mem_originSlots m c d .leaf zero
  rcases two with rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

omit [DecidableEq (Coordinate Client L C)] [Fintype Client] in
/-- Every seed of coordinates from just one module and at most two
colors has bounded actual declared ancestry. The labels do not
multiply the charge for the traversed route. -/
theorem local_origin_ancestry (first : L) (h H : ℕ)
    (roots : List (ResourceRequest Client L A (h+2*H))) (ε : ℕ → ℝ)
    (unique : ((modules first (h+2*H) roots (Placement.initial (Color := C) h H)).map Prod.fst).Nodup)
    (m : ModulePlacement Client L C A) (c d : C) :
    let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
    let ms := modules first (h+2*H) roots p
    let _ : DecidableEq (Declared (entries ms)) := Classical.decEq _
    let _ : DecidableEq (Coordinate Client L C) := Classical.decEq _
    ∀ (_occurs : m ∈ ms) (seed : Finset (Declared (entries ms))),
      seed.image (declaredIn (entries ms)) ⊆ originSlots m c d →
      (Request.ancestorNames H (declaredList (entries ms) H .root) seed).card ≤
        2*(h+2*H)+8*Fintype.card L := by
  classical
  let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
  let ms := modules first (h+2*H) roots p
  let traced := tracedModules first (h+2*H) roots p (fun _ => [])
  dsimp only
  intro occurs seed supported
  let : DecidableEq (Coordinate Client L C) := Classical.decEq _
  let : DecidableEq (Declared (entries ms)) := Classical.decEq _
  have inTrace : m ∈ traced.map Prod.fst := by
    change m ∈ (tracedModules first (h+2*H) roots p (fun _ => [])).map Prod.fst
    rw [traced_modules_project]
    exact occurs
  obtain ⟨⟨t,trail⟩,found,eq⟩ := List.mem_map.mp inTrace
  change t = m at eq
  subst t
  have len : trail.length ≤ h+2*H := by
    simpa using traced_length first (h+2*H) roots p (fun _ => []) 0 (by simp) (m,trail) found
  let steps := trail.toFinset
  let together := steps.biUnion (fun e => (stepCharge ε e).charge c ∪ (stepCharge ε e).charge d)
  let F := together ∪ originSlots m c d
  let keys := schedulerList (entries ms) H .root
  have charges : together.card ≤ 2*(h+2*H) := calc
    _ ≤ ∑ e ∈ steps, ((stepCharge ε e).charge c ∪ (stepCharge ε e).charge d).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ steps, 2 := Finset.sum_le_sum fun e _ => (stepCharge ε e).pair_charge_card c d
    _ = 2*steps.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ ((List.toFinset_card_le _).trans len)
  have footprint (k : LocalClasses L m.2.height) (color : C) (two : color = c ∨ color = d) :
      let G := steps.biUnion (fun e => (stepCharge ε e).charge color) ∪
        (chargedOrigin m.1 (directOfLocal k)).charge color
      Request.ancestorNames H keys G ⊆ F := by
    dsimp only
    have one := routeFootprint_closed first h H roots {m.1} (fun _ => m.2) (fun _ => trail)
      (fun _ => directOfLocal k) color ε unique
      (fun i hi => by obtain rfl := Finset.mem_singleton.mp hi; exact found)
      (fun _ _ => directOfLocal_valid k)
    simp only [routeFootprint, Finset.singleton_biUnion] at one
    apply one.trans
    intro i hi
    rcases Finset.mem_union.mp hi with edge | atOrigin
    · obtain ⟨e, he, here⟩ := Finset.mem_biUnion.mp edge
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e,he,by
        rcases two with rfl | rfl
        · exact Finset.mem_union_left _ here
        · exact Finset.mem_union_right _ here⟩)
    · apply Finset.mem_union_right _
      exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,by
        rcases two with rfl | rfl
        · exact Finset.mem_union_left _ atOrigin
        · exact Finset.mem_union_right _ atOrigin⟩
  let emb := declaredIn (entries ms)
  rw [← Finset.card_image_of_injective _ emb.injective, ← Request.ancestorNames_embed,rename_declaredList]
  apply (Finset.card_le_card
    (Request.ancestorNames_mono _ _ supported)).trans
  have closed : Request.ancestorNames H keys (originSlots m c d) ⊆ F := by
    intro i hi
    rw [Request.mem_ancestorNames] at hi
    have belongs (a : Coordinate Client L C) (ha : a ∈ originSlots m c d) :
        ∃ k : LocalClasses L m.2.height, ∃ color, (color = c ∨ color = d) ∧
          a ∈ (chargedOrigin m.1 (directOfLocal k)).charge color := by
      obtain ⟨k,_,h⟩ := Finset.mem_biUnion.mp ha
      rcases Finset.mem_union.mp h with hc | hd
      · exact ⟨k,c,Or.inl rfl,hc⟩
      · exact ⟨k,d,Or.inr rfl,hd⟩
    rcases hi with mem | ⟨a,path,occur,hused,imem⟩
    · exact Finset.mem_union_right _ mem
    · obtain ⟨k,color,two,atOrigin⟩ := belongs a hused
      apply footprint k color two
      rw [Request.mem_ancestorNames]
      exact Or.inr ⟨a,path,occur,Finset.mem_union_right _ atOrigin,imem⟩
  exact (Finset.card_le_card closed).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add charges (originSlots_count m c d)))

end HirschJournal.Scheduler.Layout
