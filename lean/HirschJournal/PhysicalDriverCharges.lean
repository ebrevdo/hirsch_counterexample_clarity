import HirschJournal.ConcreteCharge
import HirschJournal.DriverFootprints
import HirschJournal.PhysicalOutputAncestry

/-!
# The complete ancestry bound for a physical resource window (§6)

The target representatives are selected by the actual packet. Their
coefficients come from the installed physical price routes of the
chosen origin classes.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

open FixedPolygon SupportCount

variable {L C A R : Type} [Fintype L] [DecidableEq L] [Fintype C] [Fintype A] [Fintype R]
variable {h H P : ℕ}
variable (resource : System (Letter L A) (h+2*H)) (clock : System A H) (first : L)
variable [Nonempty (RepresentedClient (Mounted (C := C) resource first))]

abbrev physicalOutputs (ε : ℕ → ℝ) (hε : ∀ height, 0 < ε height) :=
  allPhysicalOutputs (Mounted (C := C) resource first) (reaches_root first h H resource.roots) ε hε

variable (ε : ℕ → ℝ) (hε : ∀ height, 0 < ε height)
variable (ordinary : R → BlockingRow (CoordinateType (Mounted (C := C) resource first))) (gap : ℝ)
variable (floor : ∀ i, ∃ r, ∃ w : ℝ, 0 < w ∧ (ordinary r).normal = w • LinearMap.proj i)
variable (raise : ProducedClass (Mounted (C := C) resource first) → C → ℝ)
variable (floors : C → Bool → ClockFloors.Jumps (Fin P × Bool))
variable (cap scale : ℝ) (positiveScale : 0 < scale) (Q : ℕ)
variable (clockSmall : ∀ r, |4*scale*(clock.normalized.rows r).bound.linear 1| ≤ 1/8)
variable (resSmall : ∀ r, |4*scale*(resource.normalized.rows r).bound.linear 1| ≤ 1/8)

private abbrev physicalDriver :=
  compiledDriver resource clock first (physicalOutputs (C := C) resource first ε hε)
    ordinary gap floor raise floors cap scale positiveScale Q clockSmall resSmall

set_option maxHeartbeats 300000 in
/-- The actual installed resource window row, including scheduler and clock
request ancestors, has charge at most five times the old resource
ancestry plus the two idle clock paths. -/
theorem physical_resource_window_ancestry
    (unique : resource.UniqueRequests) (clockUnique : clock.UniqueRequests)
    (color : C) (triple : Fin Q) :
    let driver := physicalDriver resource clock first ε hε ordinary gap floor
      raise floors cap scale positiveScale Q clockSmall resSmall
    ∀ r : driver.ResLabel,
      ∀ choice : ExpansionRows.Choices
          (Target.resource.packetWeights driver.q (ColorLists.resourceIndex triple) driver.ε (driver.resRows r))
          ((driver.lists color).resourcePacket).Entry,
      (driver.system.rowAncestry (.inr (.inr ⟨color,triple,.inr ⟨r,choice⟩⟩))).card ≤
        5*(resource.normalized.rowAncestry r.val).card + 2*(H+1) := by
  classical
  let p := Placement.initial (Client := resource.Coord) (Label := L) (Color := C) (Alpha := A) h H
  let ms := modules first (h+2*H) resource.roots p
  let installed := physicalOutputs (C := C) resource first ε hε
  let driver := physicalDriver resource clock first ε hε ordinary gap floor
    raise floors cap scale positiveScale Q clockSmall resSmall
  dsimp only
  intro r choice
  let used := (resource.normalized.rows r.val).positiveNames
  let traced := tracedModules first (h+2*H) resource.roots p (fun _ => [])
  let pick (i : RepresentedClient ms) : ClientClass ms i :=
    ExpansionRows.fill choice (.inl i)
  have clientListed (i : resource.Coord) (hi : i ∈ used) :
      ∃ represented : RepresentedClient ms, represented.val = i :=
    r.property i ((Finset.mem_filter.mp hi).2)
  let get (i : resource.Coord) (hi : i ∈ used) := Classical.choose (clientListed i hi)
  let k (i : resource.Coord) : ProducedClass ms :=
    if hi : i ∈ used then (pick (get i hi)).val else (pick (Classical.choice inferInstance)).val
  have origin_at (i : resource.Coord) (hi : i ∈ used) : (origin ms (k i)).1 = i := by
    have eq := (pick (get i hi)).property
    simp only [k, dite_eq_left hi]
    exact eq.trans (Classical.choose_spec (clientListed i hi))
  have get_eq (i : RepresentedClient ms) (hi : i.val ∈ used) : k i.val = (pick i).val := by
    have he : get i.val hi = i := Subtype.ext (Classical.choose_spec (clientListed i.val hi))
    simp only [k, dite_eq_left hi]
    exact congrArg (fun j : RepresentedClient ms => (pick j).val) he
  have hasTrace (i : resource.Coord) : ∃ t, (origin ms (k i),t) ∈ traced := by
    have inModules : origin ms (k i) ∈ traced.map Prod.fst := by
      change origin ms (k i) ∈ (tracedModules first (h+2*H) resource.roots p (fun _ => [])).map Prod.fst
      rw [traced_modules_project]
      exact origin_mem ms (k i)
    obtain ⟨⟨m,t⟩, were, he⟩ := List.mem_map.mp inModules
    change m = origin ms (k i) at he
    subst m
    exact ⟨t,were⟩
  choose route has using hasTrace
  let place (i : resource.Coord) := (origin ms (k i)).2
  let form (i : resource.Coord) := directOfLocal (k i).2
  have admitted (i : resource.Coord) (hi : i ∈ used) : ((i,place i),route i) ∈ traced := by
    have same : origin ms (k i) = (i,place i) := Prod.ext (origin_at i hi) rfl
    simpa only [same] using has i
  have names : (ms.map Prod.fst).Nodup := by
    apply mounted_client_nodup
    rw [← Request.allNames_eq_layout]
    exact unique
  let : DecidableEq (Coordinate resource.Coord L C) := Classical.decEq _
  let : DecidableEq (Declared (entries ms)) := Classical.decEq _
  obtain ⟨F, each, budget⟩ := scheduler_declared_charge first h H resource.roots used place route form color ε
    names admitted (fun i _ => directOfLocal_valid (k i).2)
  let seed := Finset.univ.filter (fun d : Declared (entries ms) => declaredIn (entries ms) d ∈ F)
  have incl : seed.image (declaredIn (entries ms)) ⊆ F := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hd).2
  have count := budget seed incl
  have clockNames : clock.normalized.UniqueRequests := (System.normalized_unique_requests _).mpr clockUnique
  apply driver.resource_window_ancestry clockNames color triple r choice seed
    (5*(resource.normalized.rowAncestry r.val).card) count
  intro i hi y present
  let into := Driver.schedIn (ordinarySystem ms installed H ordinary gap floor) clock.normalized C
  let red := installed.red (pick i).val color (raise (pick i).val color)
  change 0 < scale⁻¹ * ExpansionRows.coefficient (EntryList.rowSlack (red.embed into)) y at present
  rw [EntryList.rowSlack_coeff] at present
  have outerPositive : 0 < (red.embed into).coefficients y :=
    (mul_pos_iff_of_pos_left (inv_pos.mpr positiveScale)).mp present
  have represented : ∃ d, into d = y := by
    by_contra absent
    have zero : (red.embed into).coefficients y = 0 := Coordinate.extend_outside _ _ absent
    rw [zero] at outerPositive
    exact (lt_irrefl _ outerPositive)
  obtain ⟨d,rfl⟩ := represented
  have coeff : 0 < red.coefficients d :=
    (Coordinate.extend_at into red.coefficients d) ▸ outerPositive
  have hiMem : i.val ∈ used := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  have actual := physical_output_trace (C := C) first h H resource.roots ε hε names (k i.val) color
    (route i.val) (has i.val)
  rw [charge_fold_eq] at actual
  let f := propagatedNormal ε (priceTrail (route i.val)) (directNormal i.val color (form i.val))
  have value : installed.value (pick i).val color =
      f.comp (Coordinate.extend (declaredIn (entries ms))) := by
    rw [← get_eq i hiMem]
    change installed.value (k i.val) color =
      (propagatedNormal ε (priceTrail (route i.val))
        (directNormal (origin ms (k i.val)).1 color (form i.val))).comp
          (Coordinate.extend (declaredIn (entries ms))) at actual
    rw [origin_at i.val hiMem] at actual
    exact actual
  change 0 < coefficient (installed.value (pick i).val color) d at coeff
  rw [value] at coeff
  let d' : Declared (entries ms) := d
  change 0 < f (Coordinate.extend (declaredIn (entries ms)) (Pi.single d' 1)) at coeff
  rw [Coordinate.extend_single (declaredIn (entries ms)) d'] at coeff
  have contained : declaredIn (entries ms) d ∈ F :=
    each i.val hiMem (mem_support.mpr (ne_of_gt coeff))
  have member : d' ∈ seed := by
    simp only [seed, Finset.mem_filter, Finset.mem_univ, true_and]
    exact contained
  exact ⟨d,member,rfl⟩

omit [Nonempty (RepresentedClient (Mounted (C := C) resource first))] in
private theorem physical_red_cover (unique : resource.UniqueRequests) (color : C)
    (k : ProducedClass (Mounted (C := C) resource first)) :
    let ms := Mounted (C := C) resource first
    let output := physicalOutputs (C := C) resource first ε hε
    let scheduler := ordinarySystem ms output H ordinary gap floor
    let red := (output.red k color (raise k color)).embed (Driver.schedIn scheduler clock.normalized C)
    ∃ seed : Finset scheduler.Coord,
      (by classical
          exact (Request.ancestorNames H scheduler.roots seed).card ≤ 2*(h+2*H)+4) ∧
      (∀ y, 0 < red.coefficients y → ∃ x ∈ seed, Driver.schedIn scheduler clock.normalized C x = y) := by
  classical
  let ms := Mounted (C := C) resource first
  let output := physicalOutputs (C := C) resource first ε hε
  let scheduler := ordinarySystem ms output H ordinary gap floor
  let into := Driver.schedIn scheduler clock.normalized C
  let row := output.red k color (raise k color)
  let seed := row.positiveNames
  have names : (ms.map Prod.fst).Nodup := by
    apply mounted_client_nodup
    rw [← Request.allNames_eq_layout]
    exact unique
  have small := physical_two_color_ancestry (C := C) first h H resource.roots ε hε names k color color seed
    (fun x hx => Or.inl (Finset.mem_filter.mp hx).2)
  dsimp only
  refine ⟨seed,small,?_⟩
  intro y hy
  change 0 < (row.embed into).coefficients y at hy
  have represented : ∃ d, into d = y := by
    by_contra absent
    have zero : (row.embed into).coefficients y = 0 := Coordinate.extend_outside _ _ absent
    rw [zero] at hy
    exact (lt_irrefl _ hy)
  obtain ⟨d,rfl⟩ := represented
  have coeff : 0 < row.coefficients d :=
    (Coordinate.extend_at into row.coefficients d) ▸ hy
  exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,coeff⟩,rfl⟩

set_option maxHeartbeats 300000 in
/-- The actual clock target adds one selected red route and one idle clock
path to the ancestry of the old clock row. -/
theorem physical_clock_window_ancestry
    (unique : resource.UniqueRequests) (clockUnique : clock.UniqueRequests)
    (color : C) (triple : Fin Q) (late : Bool) (r : clock.normalized.Row) :
    let driver := physicalDriver resource clock first ε hε ordinary gap floor
      raise floors cap scale positiveScale Q clockSmall resSmall
    ∀ choice : ExpansionRows.Choices
        ((clockTarget late).packetWeights driver.q (ColorLists.clockIndex triple late) driver.ε
          (clock.normalized.rows r))
        ((driver.lists color).clockPacket late).Entry,
      (driver.system.rowAncestry (.inr (.inr ⟨color,triple,.inl ⟨late,.inl ⟨r,choice⟩⟩⟩))).card ≤
        (clock.normalized.rowAncestry r).card + (2*(h+2*H)+4) + (H+1) := by
  classical
  let driver := physicalDriver resource clock first ε hε ordinary gap floor
    raise floors cap scale positiveScale Q clockSmall resSmall
  dsimp only
  intro choice
  let chosen : Σ i : RepresentedClient (Mounted (C := C) resource first),
      ClientClass (Mounted (C := C) resource first) i := ExpansionRows.fill choice (.inr 2)
  obtain ⟨seed,count,covered⟩ := physical_red_cover resource clock first ε hε ordinary gap floor raise
    unique color chosen.2.val
  have names : clock.normalized.UniqueRequests := (System.normalized_unique_requests _).mpr clockUnique
  apply driver.clock_window_ancestry names color triple late r choice seed (2*(h+2*H)+4) count
  intro y present
  let into := Driver.schedIn (ordinarySystem _ (physicalOutputs (C := C) resource first ε hε)
    H ordinary gap floor) clock.normalized C
  let red := (physicalOutputs (C := C) resource first ε hε).red chosen.2.val color (raise chosen.2.val color)
  change 0 < scale⁻¹ * ExpansionRows.coefficient (EntryList.rowSlack (red.embed into)) y at present
  rw [EntryList.rowSlack_coeff] at present
  exact covered y ((mul_pos_iff_of_pos_left (inv_pos.mpr positiveScale)).mp present)

set_option maxHeartbeats 300000 in
/-- The actual cap charges one selected red route and one idle clock path. -/
theorem physical_clock_cap_ancestry
    (unique : resource.UniqueRequests) (clockUnique : clock.UniqueRequests)
    (color : C) (triple : Fin Q) (late : Bool)
    (choice : Option clock.normalized.Coord ×
      (Σ i : RepresentedClient (Mounted (C := C) resource first),
        ClientClass (Mounted (C := C) resource first) i)) :
    let driver := physicalDriver resource clock first ε hε ordinary gap floor
      raise floors cap scale positiveScale Q clockSmall resSmall
    (driver.system.rowAncestry (.inr (.inr ⟨color,triple,.inl ⟨late,.inr choice⟩⟩))).card ≤
      (2*(h+2*H)+4) + (H+1) := by
  classical
  let driver := physicalDriver resource clock first ε hε ordinary gap floor
    raise floors cap scale positiveScale Q clockSmall resSmall
  dsimp only
  obtain ⟨seed,count,covered⟩ := physical_red_cover resource clock first ε hε ordinary gap floor raise
    unique color choice.2.2.val
  have names : clock.normalized.UniqueRequests := (System.normalized_unique_requests _).mpr clockUnique
  apply driver.clock_cap_ancestry names color triple late choice seed (2*(h+2*H)+4) count
  intro y present
  let into := Driver.schedIn (ordinarySystem _ (physicalOutputs (C := C) resource first ε hε)
    H ordinary gap floor) clock.normalized C
  let red := (physicalOutputs (C := C) resource first ε hε).red choice.2.2.val color (raise choice.2.2.val color)
  change 0 < scale⁻¹ * ExpansionRows.coefficient (EntryList.rowSlack (red.embed into)) y at present
  rw [EntryList.rowSlack_coeff] at present
  exact covered y ((mul_pos_iff_of_pos_left (inv_pos.mpr positiveScale)).mp present)

omit [Nonempty (RepresentedClient (Mounted (C := C) resource first))] in
/-- The global ordinary pair row charges the two colors along one actual
physical output route. -/
theorem physical_pair_ancestry (unique : resource.UniqueRequests)
    (k : ProducedClass (Mounted (C := C) resource first)) (pair : ColorPair C) :
    let ms := Mounted (C := C) resource first
    let output := physicalOutputs (C := C) resource first ε hε
    let scheduler := ordinarySystem ms output H ordinary gap floor
    (scheduler.rowAncestry (.inr (k,pair))).card ≤ 2*(h+2*H)+4 := by
  classical
  let ms := Mounted (C := C) resource first
  let out := physicalOutputs (C := C) resource first ε hε
  let seed := (out.pair gap k pair).positiveNames
  have names : (ms.map Prod.fst).Nodup := by
    apply mounted_client_nodup
    rw [← Request.allNames_eq_layout]
    exact unique
  apply physical_two_color_ancestry (C := C) first h H resource.roots ε hε names k pair.val.1 pair.val.2 seed
  intro i hi
  have pos : 0 < (out.pair gap k pair).coefficients i := (Finset.mem_filter.mp hi).2
  change 0 < coefficient (out.value k pair.val.1 + out.value k pair.val.2) i at pos
  change 0 < coefficient (out.value k pair.val.1) i + coefficient (out.value k pair.val.2) i at pos
  exact lt_or_lt_of_add_lt_add (by simpa only [zero_add] using pos)

set_option maxHeartbeats 300000 in
/-- The actual driver inherits the previous row footprints, charging a
resource window fivefold and adding an amount linear in the two depths.
The sole local input is the charge for the ordinary authored rows. -/
theorem physical_driver_ancestry
    (unique : resource.UniqueRequests) (clockUnique : clock.UniqueRequests)
    (sClock sResource extra : ℕ) (room : 5 ≤ extra)
    (ordinaryBudget : let ms := Mounted (C := C) resource first
       let output := physicalOutputs (C := C) resource first ε hε
       ∀ r : R,
         ((ordinarySystem ms output H ordinary gap floor).rowAncestry (.inl r)).card ≤
           2*h + 6*H + extra)
    (clockBudget : ∀ r, (clock.normalized.rowAncestry r).card ≤ sClock)
    (resBudget : ∀ r, (resource.normalized.rowAncestry r).card ≤ sResource) :
    let driver := physicalDriver resource clock first ε hε ordinary gap floor
      raise floors cap scale positiveScale Q clockSmall resSmall
    ∀ r, (driver.system.rowAncestry r).card ≤ max sClock (5*sResource) + 2*h + 6*H + extra := by
  classical
  let driver := physicalDriver resource clock first ε hε ordinary gap floor
    raise floors cap scale positiveScale Q clockSmall resSmall
  dsimp only
  intro r
  have hc := le_max_left sClock (5*sResource)
  have hr := le_max_right sClock (5*sResource)
  have clockNames : clock.normalized.UniqueRequests := (System.normalized_unique_requests _).mpr clockUnique
  change driver.Label at r
  change (driver.system.rowAncestry r).card ≤ _
  rcases r with ((r | ⟨k,pair⟩) | ⟨color,b,i,jump⟩ | ⟨color,triple,⟨late,⟨r,choice⟩ | choice⟩ | ⟨r,choice⟩⟩)
  · exact (driver.scheduler_row_ancestry (.inl r)).le.trans ((ordinaryBudget r).trans (by omega))
  · have hpair := physical_pair_ancestry resource first ε hε ordinary gap floor unique k pair
    exact (driver.scheduler_row_ancestry (.inr (k,pair))).le.trans (hpair.trans (by omega))
  · exact (driver.clock_floor_ancestry clockNames color b i jump).trans (by omega)
  · have new := physical_clock_window_ancestry resource clock first ε hε ordinary gap floor raise
      floors cap scale positiveScale Q clockSmall resSmall unique clockUnique color triple late r choice
    have old := clockBudget r
    exact new.trans (by omega)
  · have new := physical_clock_cap_ancestry resource clock first ε hε ordinary gap floor raise
      floors cap scale positiveScale Q clockSmall resSmall unique clockUnique color triple late choice
    exact new.trans (by omega)
  · have new := physical_resource_window_ancestry resource clock first ε hε ordinary gap floor raise
      floors cap scale positiveScale Q clockSmall resSmall unique clockUnique color triple r choice
    have old := resBudget r.val
    exact new.trans (by omega)

end HirschJournal.Scheduler.Layout
