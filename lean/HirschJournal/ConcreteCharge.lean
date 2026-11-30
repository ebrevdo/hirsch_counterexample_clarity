import HirschJournal.LayoutUniqueness
import HirschJournal.LayoutCoordinates
import HirschJournal.SchedulerInterface
import HirschJournal.BuiltStage

/-!
# Counting the installed scheduler and its physical representatives (§6)

The declared coordinates and client classes come from the actual routed
module list. The ordinary scheduler includes its constant two-color
rows in addition to the compiled height rows.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha : Type}
variable [Fintype Client] [Fintype L] [Fintype C] [Nonempty L]

/-- The actual global class type is precisely the union of represented
client fibers. -/
def clientClassesEquiv (ms : List (ModulePlacement Client L C Alpha)) :
    ((i : RepresentedClient ms) × ClientClass ms i) ≃ ProducedClass ms where
  toFun pair := pair.2.val
  invFun k := ⟨⟨(origin ms k).1, k, rfl⟩, ⟨k, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨i, hi⟩, ⟨k, hk⟩⟩
    dsimp only at hk
    subst i
    rfl
  right_inv _ := rfl

omit [Fintype Client] [Fintype L] [Fintype C] [Nonempty L] in
private theorem origin_index_injective {ms : List (ModulePlacement Client L C Alpha)}
    (unique : (ms.map Prod.fst).Nodup) {i j : ModuleIndex ms}
    (he : ms[i].1 = ms[j].1) : i = j := by
  let castIndex (k : ModuleIndex ms) : Fin (ms.map Prod.fst).length := Fin.cast (by simp) k
  have dedup : castIndex i = castIndex j := unique.injective_get (by
    have hf : ms[i.val].1 = ms[j.val].1 := he
    simpa only [castIndex, List.get_eq_getElem, Fin.val_cast, List.getElem_map] using hf)
  exact Fin.ext (congrArg (fun x : Fin (ms.map Prod.fst).length => x.val) dedup)

omit [Fintype Client] [Fintype C] in
/-- A client occurring at one module has at most two direct classes per
label. Propagation retains those identifiers. -/
theorem client_class_count (ms : List (ModulePlacement Client L C Alpha))
    (unique : (ms.map Prod.fst).Nodup) (i : RepresentedClient ms) :
    Fintype.card (ClientClass ms i) ≤ 2*Fintype.card L := by
  obtain ⟨base, hb⟩ := i.property
  have index (k : ClientClass ms i) : k.val.1 = base.1 :=
    origin_index_injective unique (k.property.trans hb.symm)
  let fiber (j : ModuleIndex ms) := SupportCount.LocalClasses L ms[j].2.height
  let encode (k : ClientClass ms i) : fiber base.1 := cast (congrArg fiber (index k)) k.val.2
  have inj : Function.Injective encode := by
    intro a b he
    apply Subtype.ext
    apply Sigma.ext ((index a).trans (index b).symm)
    exact (cast_heq (congrArg fiber (index a)) a.val.2).symm.trans
      ((heq_of_eq he).trans (cast_heq (congrArg fiber (index b)) b.val.2))
  exact (Fintype.card_le_of_injective encode inj).trans (SupportCount.local_class_count L _)

/-- Declared coordinates are exactly the coordinate names installed by
routing, identified independently of list repetitions. -/
theorem declared_coordinate_count [Nonempty C] (ms : List (ModulePlacement Client L C Alpha)) :
    Fintype.card (CoordinateType ms) ≤ 4*Fintype.card L*Fintype.card C*ms.length := by
  let e : CoordinateType ms ≃ {coord : Coordinate Client L C // coord ∈ (entries ms).map Prod.fst} :=
    Equiv.subtypeEquivProp (funext fun coord => propext (by
      constructor
      · rintro ⟨key, mem⟩
        exact List.mem_map_of_mem mem
      · intro hm
        obtain ⟨⟨x,key⟩, belongs, eq⟩ := List.mem_map.mp hm
        exact ⟨key, eq ▸ belongs⟩))
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e]
  exact mounted_coordinate_count ms

omit [Fintype Client] [Fintype L] [Fintype C] [Nonempty L] in
theorem declared_names_nodup [Fintype Alpha] (e : List (Entry Client L C Alpha)) (H : ℕ)
    (names : (e.map Prod.fst).Nodup) :
    (Request.allNames H (declaredList e H .root)).Nodup := by
  have hn := scheduler_names_nodup e names H
  rw [← rename_declaredList, Request.allNames_rename] at hn
  exact hn.of_map _

/-- The two-color ordinary constraints at the physical root are counted
once in addition to the compiled height rows. -/
theorem ordinary_system_row_count {R : Type} [Fintype R]
    (ms : List (ModulePlacement Client L C Alpha))
    (output : Outputs (CoordinateType ms) (ProducedClass ms) C) (H : ℕ)
    (ordinary : R → BlockingRow (CoordinateType ms)) (gap : ℝ) (floor)
    {m : ℕ} (modules : ms.length ≤ m) :
    Fintype.card (ordinarySystem ms output H ordinary gap floor).Row ≤
      Fintype.card R + 2*Fintype.card L*m*(Fintype.card C)^2 := by
  change Fintype.card (R ⊕ (ProducedClass ms × ColorPair C)) ≤ _
  rw [Fintype.card_sum]
  apply Nat.add_le_add_left
  exact (produced_pair_count ms).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ modules))

end HirschJournal.Scheduler.Layout

namespace HirschJournal.BlockingRow

/-- Projection to represented clients cannot increase the actual support.
This supplies the target-choice premise from any previously certified
resource support bound. -/
theorem represented_positive_count {I J : Type} [Fintype I] [Fintype J]
    (row : BlockingRow I) (e : J ↪ I) (represented : row.SupportedOn (Set.range e)) :
    Fintype.card {j // 0 < (row.onRepresented e represented).coefficients j} ≤
      Fintype.card {i // 0 < row.coefficients i} := by
  classical
  let forward (j : {j // 0 < (row.onRepresented e represented).coefficients j}) :
      {i // 0 < row.coefficients i} := ⟨e j.val, j.property⟩
  exact Fintype.card_le_of_injective forward
    (fun a b eq => Subtype.ext (e.injective (congrArg Subtype.val eq)))

end HirschJournal.BlockingRow

namespace HirschJournal.System

/-- Normalization rescales existing supports by a positive scalar and adds
only single-coordinate floors. -/
theorem normalized_positive_count {Γ : Type} {H S : ℕ} (resource : System Γ H)
    (hS : 1 ≤ S) (old : ∀ row, Fintype.card {i // 0 < (resource.rows row).coefficients i} ≤ S)
    (row : resource.normalized.Row) :
    Fintype.card {i // 0 < (resource.normalized.rows row).coefficients i} ≤ S := by
  classical
  cases row with
  | inl r =>
    have equivalent : {i // 0 < ((resource.rows r).resituate resource.shift).coefficients i} ≃
        {i // 0 < (resource.rows r).coefficients i} :=
      Equiv.subtypeEquivProp (funext fun i => propext
        (mul_pos_iff_of_pos_left (inv_pos.mpr (resource.rows r).totalWeight_pos)))
    exact (Fintype.card_congr equivalent).le.trans (old r)
  | inr i =>
    let toUnit : {j // 0 < (BlockingRow.zeroFloor i).coefficients j} → Unit := fun _ => ()
    have uniqueness (u : {j // 0 < (BlockingRow.zeroFloor i).coefficients j}) : u.val = i := by
      have hp := u.property
      by_contra hn
      simp [BlockingRow.zeroFloor, Ne.symm hn] at hp
    exact (Fintype.card_le_of_injective toUnit
      (fun a b _ => Subtype.ext ((uniqueness a).trans (uniqueness b).symm))).trans (by simpa using hS)

end HirschJournal.System

namespace HirschJournal.Scheduler.Layout

open StageBudget

variable {L C Alpha R : Type} [Fintype L] [Nonempty L] [DecidableEq L]
  [Fintype C] [Nonempty C] [Fintype Alpha] [Fintype R]
variable {h H P : ℕ}
variable (resource : System (Letter L Alpha) (h+2*H))
variable (clock : System Alpha H) (first : L)

abbrev Mounted := modules (Color := C) first (h+2*H) resource.roots (Placement.initial h H)

variable [Nonempty (RepresentedClient (Mounted (C := C) resource first))]
variable (output : Outputs (CoordinateType (Mounted (C := C) resource first))
  (ProducedClass (Mounted (C := C) resource first)) C)
variable (ordinary : R → BlockingRow (CoordinateType (Mounted (C := C) resource first))) (gap : ℝ)
variable (floor : ∀ i, ∃ r, ∃ w : ℝ, 0 < w ∧ (ordinary r).normal = w • LinearMap.proj i)

/-- The actual driver uses exactly the scheduler's declared coordinates,
ordinary compiled rows, and physical class fibers. -/
def compiledDriver
    (raise : ProducedClass (Mounted (C := C) resource first) → C → ℝ)
    (floors : C → Bool → ClockFloors.Jumps (Fin P × Bool))
    (cap ε : ℝ) (eps : 0 < ε) (Q : ℕ)
    (clockSmall : ∀ r, |4*ε*(clock.normalized.rows r).bound.linear 1| ≤ 1/8)
    (resSmall : ∀ r, |4*ε*(resource.normalized.rows r).bound.linear 1| ≤ 1/8) :
    Driver.Data (ordinarySystem _ output H ordinary gap floor) clock.normalized resource.normalized
      C (RepresentedClient (Mounted (C := C) resource first)) (Fin P × Bool) where
  represented := clientIn _
  Class := ClientClass _
  red := driverRed _ output raise
  floor := floors
  cap := cap
  ε := ε
  positive := eps
  q := Q
  clockSmall := clockSmall
  resSmall := resSmall

/-- All finite driver-charge fields follow for the actual scheduler.
The remaining numerical inputs are the compiled height-row budget and the
already installed resource rows' support bound. -/
theorem compiled_driver_charge
    (raise : ProducedClass (Mounted (C := C) resource first) → C → ℝ)
    (floors : C → Bool → ClockFloors.Jumps (Fin P × Bool))
    (cap ε : ℝ) (eps : 0 < ε) (Q : ℕ) (clockSmall) (resSmall)
    (resourceShape : Shape) (extra signal ordinaryBudget : ℕ)
    (capacity : 1 ≤ P)
    (unique : resource.UniqueRequests)
    (colors : Fintype.card C ≤ 4*Fintype.card L*Fintype.card resource.Coord+1)
    (count : Fintype.card R ≤ P*(Fintype.card C*Fintype.card resource.Coord *
      (signal+ordinaryBudget*(Fintype.card C*Fintype.card resource.Coord+2)^2)))
    (resourceRows : ∀ row, Fintype.card {i // 0 < (resource.rows row).coefficients i} ≤
      resourceShape.support h extra) :
    DriverCharge
      (compiledDriver resource clock first output ordinary gap floor raise floors cap ε eps Q clockSmall resSmall)
      (Fintype.card L) h extra signal (ordinaryBudget + 2*Fintype.card L) Q resourceShape := by
  let ms := Mounted (C := C) resource first
  let V := Fintype.card L
  let B := Fintype.card C
  let m := Fintype.card resource.Coord
  have listed : (allClients (h+2*H) resource.roots).Nodup := by
    rw [← Request.allNames_eq_layout]
    exact unique
  have names : (ms.map Prod.fst).Nodup := mounted_client_nodup first _ _ _ listed
  have size : ms.length ≤ m := by
    simpa only [Fintype.card_fin] using
      (mounted_module_count_by_coordinates (Color := C) first (h+2*H) resource.roots
        (Placement.initial h H) listed)
  have mpos : 1 ≤ m := Fintype.card_pos_iff.mpr
    (Nonempty.map (clientIn ms) (inferInstance : Nonempty (RepresentedClient ms)))
  have pair : 2*V*m*B^2 ≤ P*(B*m*(2*V*(B*m+2)^2)) := by
    have b' : B ≤ (B*m+2)^2 := calc
      _ ≤ B*m := by simpa using Nat.mul_le_mul_left B mpos
      _ ≤ B*m+2 := Nat.le_add_right ..
      _ ≤ _ := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    calc
      _ = (B*m)*(2*V*B) := by ring
      _ ≤ (B*m)*(2*V*(B*m+2)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b')
      _ ≤ _ := Nat.le_mul_of_pos_left _ capacity
  have supportPos : 1 ≤ resourceShape.support h extra := by
    clear resourceRows
    induction resourceShape with
    | base sig => simp [Shape.support]
    | application sig a b c ca cb cc =>
      have hc : c.support h extra ≤ max (c.support h extra)
          (max (a.support h extra) (5*b.support h extra)) := le_max_left ..
      exact cc.trans (hc.trans (by dsimp [Shape.support]; omega))
  let driver := compiledDriver resource clock first output ordinary gap floor raise floors cap ε eps Q clockSmall resSmall
  change DriverCharge driver V h extra signal (ordinaryBudget+2*V) Q resourceShape
  constructor
  · exact declared_names_nodup _ H (entries_nodup names)
  · rfl
  · exact colors
  · exact (declared_coordinate_count ms).trans (Nat.mul_le_mul_left _ size)
  · calc
      _ ≤ Fintype.card R+2*V*m*B^2 := ordinary_system_row_count ms output H ordinary gap floor size
      _ ≤ P*(B*m*(signal+ordinaryBudget*(B*m+2)^2)) + P*(B*m*(2*V*(B*m+2)^2)) :=
        Nat.add_le_add count pair
      _ = _ := by ring
  · exact client_class_count ms names
  · change Fintype.card ((i : RepresentedClient ms) × ClientClass ms i) ≤ _
    rw [Fintype.card_congr (clientClassesEquiv ms)]
    exact (produced_class_count ms).trans (Nat.mul_le_mul_left _ size)
  · intro row
    exact (BlockingRow.represented_positive_count _ _ row.property).trans
      (resource.normalized_positive_count supportPos resourceRows row.val)

end HirschJournal.Scheduler.Layout
