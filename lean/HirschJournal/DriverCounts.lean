import HirschJournal.Driver
import HirschJournal.RequestNames
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Counting the actual polygon-driver row labels (§6)

The packet remembers a choice only at positive weight. An entry of the
target clock has one representative. The idle entries in a clock packet
come from one capped clock and the joint red list. A resource packet uses
both capped clocks and its own supported clients.
-/

noncomputable section

open scoped BigOperators

namespace HirschJournal.FixedPolygon.ColorLists

variable {Clock Client Y : Type} [Fintype Clock] [Fintype Client] [Fintype Y] [Nonempty Client]
variable (lists : ColorLists Clock Client Y)

private abbrev Red := (i : Client) × lists.Class i

private def idleClockSlot (late : Bool) : Fin 3 := if late then 0 else 1

private theorem clock_target_choice_count (late : Bool) (Q j : ℕ) (r : BlockingRow Clock) :
    Fintype.card (ExpansionRows.Choices ((clockTarget late).packetWeights Q j lists.ε r)
      (lists.clockPacket late).Entry) ≤ (Fintype.card Clock + 1) * Fintype.card lists.Red := by
  classical
  let w := (clockTarget late).packetWeights Q j lists.ε r
  let E := (lists.clockPacket late).Entry
  have hclock : E (.inr (idleClockSlot late)) = Option Clock := by cases late <;> rfl
  have hred : E (.inr 2) = lists.Red := rfl
  let encode (choice : ExpansionRows.Choices w E) : Option Clock × lists.Red :=
    (cast hclock (ExpansionRows.fill choice (.inr (idleClockSlot late))),
     cast hred (ExpansionRows.fill choice (.inr 2)))
  have inj : Function.Injective encode := by
    intro left right he
    have clockEq : ExpansionRows.fill left (.inr (idleClockSlot late)) =
        ExpansionRows.fill right (.inr (idleClockSlot late)) := (Equiv.cast hclock).injective (congrArg Prod.fst he)
    have redEq : ExpansionRows.fill left (.inr 2) = ExpansionRows.fill right (.inr 2) :=
      (Equiv.cast hred).injective (congrArg Prod.snd he)
    funext k
    obtain ⟨k, hk⟩ := k
    change 0 < w k at hk
    have fromFill (same : ExpansionRows.fill left k = ExpansionRows.fill right k) :
        left ⟨k, hk⟩ = right ⟨k, hk⟩ := by simpa only [ExpansionRows.fill, dite_eq_left hk] using same
    cases k with
    | inl i =>
      have : Subsingleton (E (.inl i)) := inferInstanceAs (Subsingleton Unit)
      exact Subsingleton.elim _ _
    | inr b =>
      fin_cases b
      · cases late
        · simp [w, clockTarget, Target.packetWeights, Target.idleWeights] at hk
        · exact fromFill clockEq
      · cases late
        · exact fromFill clockEq
        · simp [w, clockTarget, Target.packetWeights, Target.idleWeights] at hk
      · exact fromFill redEq
  simpa only [Fintype.card_prod, Fintype.card_option] using Fintype.card_le_of_injective encode inj

private theorem resource_target_choice_count (Q j : ℕ) (r : BlockingRow Client) {K s : ℕ}
    (classSize : ∀ i, Fintype.card (lists.Class i) ≤ K) (hK : 0 < K)
    (used : Fintype.card {v // 0 < r.coefficients v} ≤ s) :
    Fintype.card (ExpansionRows.Choices (Target.resource.packetWeights Q j lists.ε r)
      lists.resourcePacket.Entry) ≤ (Fintype.card Clock + 1)^2 * K^s := by
  classical
  let w := Target.resource.packetWeights Q j lists.ε r
  let E := lists.resourcePacket.Entry
  let Active := {v // 0 < r.coefficients v}
  let encode (choice : ExpansionRows.Choices w E) :
      Option Clock × Option Clock × ((i : Active) → lists.Class i.val) :=
    (ExpansionRows.fill choice (.inr 0), ExpansionRows.fill choice (.inr 1),
      fun i => choice ⟨.inl i.val, i.property⟩)
  have inj : Function.Injective encode := by
    intro left right he
    have idle0 : ExpansionRows.fill left (.inr 0) = ExpansionRows.fill right (.inr 0) :=
      congrArg Prod.fst he
    have idle1 : ExpansionRows.fill left (.inr 1) = ExpansionRows.fill right (.inr 1) :=
      congrArg (fun p => p.2.1) he
    have both : (fun i : Active => left ⟨.inl i.val, i.property⟩) =
        (fun i : Active => right ⟨.inl i.val, i.property⟩) := congrArg (fun p => p.2.2) he
    funext k
    obtain ⟨k, hk⟩ := k
    change 0 < w k at hk
    have fromFill (same : ExpansionRows.fill left k = ExpansionRows.fill right k) :
        left ⟨k, hk⟩ = right ⟨k, hk⟩ := by simpa only [ExpansionRows.fill, dite_eq_left hk] using same
    cases k with
    | inl i => exact congrFun both ⟨i, hk⟩
    | inr b =>
      fin_cases b
      · exact fromFill idle0
      · exact fromFill idle1
      · simp [w, Target.packetWeights, Target.idleWeights] at hk
  apply (Fintype.card_le_of_injective encode inj).trans
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_pi, pow_two]
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ _ : Active, K :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => classSize i.val)
    _ = K ^ Fintype.card Active := by simp
    _ ≤ _ := Nat.pow_le_pow_right hK used

variable {R S : Type} [Fintype R] [Fintype S]

/-- One color uses two clock target families and one resource family in
each triple. Their actual index types give the bound below. -/
theorem window_label_count (clock : R → BlockingRow Clock) (resource : S → BlockingRow Client)
    (Q : ℕ) {K M s : ℕ} (classSize : ∀ i, Fintype.card (lists.Class i) ≤ K) (hK : 0 < K)
    (allClasses : Fintype.card lists.Red ≤ M)
    (used : ∀ r, Fintype.card {v // 0 < (resource r).coefficients v} ≤ s) :
    Fintype.card (lists.WindowLabel clock resource Q) ≤
      Q * (2 * ((Fintype.card R + 1) * (Fintype.card Clock + 1) * M) +
        Fintype.card S * (Fintype.card Clock + 1)^2 * K^s) := by
  classical
  rw [Fintype.card_sigma]
  trans ∑ _ : Fin Q, (2 * ((Fintype.card R + 1) * (Fintype.card Clock + 1) * M) +
    Fintype.card S * (Fintype.card Clock + 1)^2 * K^s)
  · apply Finset.sum_le_sum
    intro t _
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
    apply Nat.add_le_add
    · trans ∑ _ : Bool, ((Fintype.card R + 1) * (Fintype.card Clock + 1) * M)
      · apply Finset.sum_le_sum
        intro late _
        rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_option]
        have hclock := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) =>
          lists.clock_target_choice_count late Q (clockIndex t late) (clock r))
        have hsum : (∑ _ : R, (Fintype.card Clock + 1) * Fintype.card lists.Red) =
            Fintype.card R * ((Fintype.card Clock + 1) * Fintype.card lists.Red) := by
          simp
        rw [hsum] at hclock
        calc
          _ ≤ Fintype.card R * ((Fintype.card Clock + 1) * Fintype.card lists.Red) +
              (Fintype.card Clock + 1) * Fintype.card lists.Red := Nat.add_le_add_right hclock _
          _ = (Fintype.card R + 1) * (Fintype.card Clock + 1) * Fintype.card lists.Red := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ allClasses
      · simp
    · calc
        _ ≤ ∑ _ : S, (Fintype.card Clock + 1)^2 * K^s :=
          Finset.sum_le_sum fun r _ => lists.resource_target_choice_count Q (resourceIndex t)
            (resource r) classSize hK (used r)
        _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm]
  · simp

end HirschJournal.FixedPolygon.ColorLists

namespace HirschJournal.Driver.Data

variable {Γ Δ Color Client Jump : Type} {h d : ℕ} {scheduler clock : System Γ h}
  {resource : System Δ d} [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable (driver : Data scheduler clock resource Color Client Jump)

/-- The actual driver rows count the scheduler, each clock floor arm,
and every expanded polygon row separately. -/
theorem row_count {K M s : ℕ} (classSize : ∀ i, Fintype.card (driver.Class i) ≤ K) (hK : 0 < K)
    (allClasses : Fintype.card ((i : Client) × driver.Class i) ≤ M)
    (used : ∀ r : driver.ResLabel, Fintype.card {v // 0 < (driver.resRows r).coefficients v} ≤ s) :
    @Fintype.card driver.system.Row driver.system.labels ≤ Fintype.card scheduler.Row +
      Fintype.card Color * 2 * Fintype.card clock.Coord * (Fintype.card Jump + 1) +
      Fintype.card Color * driver.q *
        (2 * ((Fintype.card clock.Row + 1) * (Fintype.card clock.Coord + 1) * M) +
          Fintype.card resource.Row * (Fintype.card clock.Coord + 1)^2 * K^s) := by
  classical
  change Fintype.card driver.Label ≤ _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_option, Nat.mul_assoc, Nat.add_assoc]
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  have hrows : Fintype.card driver.ResLabel ≤ Fintype.card resource.Row := Fintype.card_subtype_le _
  let bound := 2 * ((Fintype.card clock.Row + 1) * (Fintype.card clock.Coord + 1) * M) +
    Fintype.card resource.Row * (Fintype.card clock.Coord + 1)^2 * K^s
  calc
    _ ≤ ∑ _ : Color, driver.q * bound := by
      apply Finset.sum_le_sum
      intro c _
      refine ((driver.lists c).window_label_count clock.rows driver.resRows driver.q
        classSize hK allClasses used).trans ?_
      unfold bound
      gcongr
    _ = _ := by simp [bound, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- Copy coordinates exactly once for the scheduler and twice for each
color's clock. -/
theorem coordinate_count :
    Fintype.card driver.system.Coord =
      Fintype.card scheduler.Coord + 2 * Fintype.card Color * Fintype.card clock.Coord := by
  change Fintype.card (Coord scheduler clock Color) = _
  simp [Fintype.card_sum, Fintype.card_prod, Nat.mul_comm, Nat.mul_left_comm]

private theorem allNames_flatMap {I Γ A : Type} [Fintype Γ] {depth : ℕ}
    (items : List A) (f : A → List (Request I Γ depth)) :
    Request.allNames depth (items.flatMap f) =
      items.flatMap (fun item => Request.allNames depth (f item)) := by
  induction items with
  | nil => cases depth <;> rfl
  | cons first rest ih =>
    simp only [List.flatMap_cons, Request.allNames_append, ih]

/-- The scheduler and the two physical clocks per color occupy disjoint
coordinate blocks. Copying their request forests preserves uniqueness. -/
theorem unique_requests [Fintype Γ] (sch : scheduler.UniqueRequests) (clk : clock.UniqueRequests) :
    driver.system.UniqueRequests := by
  let schedNames := (Request.allNames h scheduler.roots).map (schedIn scheduler clock Color)
  let clockNames (slot : Color × Bool) :=
    (Request.allNames h clock.roots).map (clockIn scheduler clock slot.1 slot.2)
  let slots := (Finset.univ : Finset (Color × Bool)).toList
  change (Request.allNames h (roots (scheduler := scheduler) (clock := clock) (Color := Color))).Nodup
  unfold roots
  rw [Request.allNames_append, Request.allNames_rename, allNames_flatMap]
  have clockMap : (fun slot : Color × Bool => Request.allNames h
      ((fun (c,b) => clock.roots.map (Request.rename (clockIn scheduler clock c b))) slot)) =
      clockNames := by
    funext slot
    rcases slot with ⟨c,b⟩
    exact Request.allNames_rename _ _ _
  rw [clockMap]
  change (schedNames ++ slots.flatMap clockNames).Nodup
  have each (slot : Color × Bool) : (clockNames slot).Nodup :=
    clk.map (clockIn scheduler clock slot.1 slot.2).injective
  have across {left right : Color × Bool} (distinct : left ≠ right) :
      (clockNames left).Disjoint (clockNames right) := by
    apply List.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hy
    have equal := Sum.inr_injective (hi.trans hj.symm)
    exact distinct (congrArg (fun triple : Color × Bool × clock.Coord => (triple.1, triple.2.1)) equal)
  apply (sch.map (schedIn scheduler clock Color).injective).append
  · exact List.nodup_flatMap.mpr ⟨fun slot _ => each slot, (Finset.nodup_toList _).imp across⟩
  · apply List.disjoint_left.mpr
    intro x hx hy
    obtain ⟨slot, _, hslot⟩ := List.mem_flatMap.mp hy
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hslot
    have impossible : Sum.inl i = Sum.inr (slot.1, slot.2, j) := hi.trans hj.symm
    cases impossible

end HirschJournal.Driver.Data
