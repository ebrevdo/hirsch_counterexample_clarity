import HirschJournal.PacketSupports
import HirschJournal.ClosedSchedulerCharges

/-!
# Counting ancestry in the actual driver coordinate blocks (§6)

A scheduler coordinate and each clock copy retain their own request
forests on disjoint coordinates. Outer packet rows use the resulting
charges additively.
-/

noncomputable section

namespace HirschJournal.Request

variable {I A X : Type} [Fintype A]

theorem namedPaths_flatMap {d : ℕ} (items : List X) (roots : X → List (Request I A d))
    (trailing : I → List I) :
    namedPaths d (items.flatMap roots) trailing = items.flatMap (fun i => namedPaths d (roots i) trailing) := by
  induction items with
  | nil => cases d <;> rfl
  | cons head tail ih => simp [List.flatMap_cons, namedPaths_append, ih]

theorem ancestorNames_union [DecidableEq I] (d : ℕ) (roots : List (Request I A d))
    (left right : Finset I) :
    ancestorNames d roots (left ∪ right) = ancestorNames d roots left ∪ ancestorNames d roots right := by
  ext i
  simp only [Finset.mem_union, mem_ancestorNames]
  aesop

end HirschJournal.Request

namespace HirschJournal.Driver

variable {Γ Color : Type} [Fintype Γ] [Fintype Color] {H : ℕ}
variable (scheduler clock : System Γ H)

private abbrev InitialPaths {I : Type} (roots : List (Request I Γ H)) :=
  Request.namedPaths H roots (fun i => [i])

private theorem copied_paths :
    InitialPaths (HirschJournal.Driver.Data.roots (scheduler := scheduler) (clock := clock) (Color := Color)) =
      (InitialPaths scheduler.roots).map (fun entry => (schedIn scheduler clock Color entry.1,
        entry.2.map (schedIn scheduler clock Color))) ++
      (Finset.univ : Finset (Color × Bool)).toList.flatMap (fun pair =>
        (InitialPaths clock.roots).map
          (fun entry => (clockIn scheduler clock pair.1 pair.2 entry.1,
            entry.2.map (clockIn scheduler clock pair.1 pair.2)))) := by
  unfold HirschJournal.Driver.Data.roots
  simp only [InitialPaths]
  rw [Request.namedPaths_append, Request.namedPaths_flatMap, Request.namedPaths_rename (schedIn scheduler clock Color) H scheduler.roots
      (fun i => [i]) (fun i => [i]) (fun _ => rfl)]
  congr 1
  apply congrArg (List.flatMap · (Finset.univ : Finset (Color × Bool)).toList)
  funext pair
  cases pair
  exact Request.namedPaths_rename _ H clock.roots (fun i => [i]) (fun i => [i]) (fun _ => rfl)

/-- A request path seen on the scheduler coordinate block is exactly a
copied scheduler request path. -/
private theorem scheduler_copied_path {i : scheduler.Coord} {trail : List (Coord scheduler clock Color)} :
    (schedIn scheduler clock Color i,trail) ∈ InitialPaths
        (HirschJournal.Driver.Data.roots (scheduler := scheduler) (clock := clock) (Color := Color)) ↔
      ∃ path, (i,path) ∈ InitialPaths scheduler.roots ∧ trail = path.map (schedIn scheduler clock Color) := by
  rw [copied_paths]
  constructor
  · intro original
    rcases List.mem_append.mp original with schedulerPart | clockPart
    · obtain ⟨⟨j,path⟩, ha, hb⟩ := List.mem_map.mp schedulerPart
      obtain ⟨hi,hp⟩ := Prod.mk.inj hb
      have same : j=i := (schedIn scheduler clock Color).injective hi
      subst j
      exact ⟨path,ha,hp.symm⟩
    · obtain ⟨pair, _, atClock⟩ := List.mem_flatMap.mp clockPart
      obtain ⟨⟨j,path⟩, _, he⟩ := List.mem_map.mp atClock
      have impossible : Sum.inr (pair.1,pair.2,j) = Sum.inl i := congrArg Prod.fst he
      cases impossible
  · rintro ⟨path,belongs,rfl⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨(i,path),belongs,rfl⟩)

/-- A request path seen on one clock copy is precisely the path copied
from that clock's original request forest. -/
private theorem clock_copied_path (color : Color) (side : Bool) {i : clock.Coord}
    {trail : List (Coord scheduler clock Color)} :
    (clockIn scheduler clock color side i,trail) ∈ InitialPaths
        (HirschJournal.Driver.Data.roots (scheduler := scheduler) (clock := clock) (Color := Color)) ↔
      ∃ path, (i,path) ∈ InitialPaths clock.roots ∧ trail = path.map (clockIn scheduler clock color side) := by
  rw [copied_paths]
  constructor
  · intro original
    rcases List.mem_append.mp original with schedulerPart | clockPart
    · obtain ⟨⟨j,path⟩, _, he⟩ := List.mem_map.mp schedulerPart
      have impossible : Sum.inl j = Sum.inr (color,side,i) := congrArg Prod.fst he
      cases impossible
    · obtain ⟨⟨c,b⟩, _, atClock⟩ := List.mem_flatMap.mp clockPart
      obtain ⟨⟨j,path⟩, ha, hb⟩ := List.mem_map.mp atClock
      obtain ⟨hi,hp⟩ := Prod.mk.inj hb
      have he : (c,b,j) = (color,side,i) :=
        Sum.inr_injective hi
      obtain ⟨hc,hbi⟩ := Prod.mk.inj he
      obtain ⟨hb,hj⟩ := Prod.mk.inj hbi
      subst c
      subst b
      subst j
      exact ⟨path,ha,hp.symm⟩
  · rintro ⟨path,belongs,rfl⟩
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨(color,side),by simp,List.mem_map.mpr ⟨(i,path),belongs,rfl⟩⟩

private theorem ancestry_copy {I Y : Type} [DecidableEq I] [DecidableEq Y] (d : ℕ)
    (small : List (Request I Γ d)) (large : List (Request Y Γ d)) (embed : I ↪ Y)
    (path_iff : ∀ i trail, (embed i,trail) ∈ Request.namedPaths d large (fun c => [c]) ↔
      ∃ path, (i,path) ∈ Request.namedPaths d small (fun c => [c]) ∧ trail = path.map embed)
    (active : Finset I) :
    Request.ancestorNames d large (active.image embed) = (Request.ancestorNames d small active).image embed := by
  ext j
  rw [Request.mem_ancestorNames]
  constructor
  · rintro (now | ⟨i,path,there,used,member⟩)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp now
      exact Finset.mem_image.mpr ⟨i,Request.mem_ancestorNames.mpr (Or.inl hi), rfl⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp used
      obtain ⟨inside,found,rfl⟩ := (path_iff _ _).mp there
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp member
      exact Finset.mem_image.mpr ⟨k, Request.mem_ancestorNames.mpr (Or.inr ⟨i,inside,found,hi,hk⟩), rfl⟩
  · intro named
    obtain ⟨i, used, rfl⟩ := Finset.mem_image.mp named
    rcases Request.mem_ancestorNames.mp used with here | ⟨c,path,found,hc,member⟩
    · exact Or.inl (Finset.mem_image_of_mem _ here)
    · exact Or.inr ⟨embed c,path.map embed,(path_iff _ _).mpr ⟨path,found,rfl⟩,
        Finset.mem_image_of_mem _ hc,List.mem_map_of_mem member⟩

/-- The ancestral cardinal for a seed in the scheduler block is unchanged. -/
theorem ancestry_scheduler [DecidableEq scheduler.Coord] [DecidableEq (Coord scheduler clock Color)]
    (active : Finset scheduler.Coord) :
    Request.ancestorNames H (HirschJournal.Driver.Data.roots (scheduler := scheduler) (clock := clock) (Color := Color))
      (active.image (schedIn scheduler clock Color)) =
      (Request.ancestorNames H scheduler.roots active).image (schedIn scheduler clock Color) :=
  ancestry_copy _ _ _ _ (fun _ _ => scheduler_copied_path scheduler clock) _

/-- The ancestral cardinal for a seed in one clock block is unchanged. -/
theorem ancestry_clock [DecidableEq clock.Coord] [DecidableEq (Coord scheduler clock Color)]
    (color : Color) (side : Bool) (active : Finset clock.Coord) :
    Request.ancestorNames H (HirschJournal.Driver.Data.roots (scheduler := scheduler) (clock := clock) (Color := Color))
      (active.image (clockIn scheduler clock color side)) =
      (Request.ancestorNames H clock.roots active).image (clockIn scheduler clock color side) :=
  ancestry_copy _ _ _ _ (fun _ _ => clock_copied_path scheduler clock color side) _

end HirschJournal.Driver

namespace HirschJournal.Driver.Data

open FixedPolygon
open scoped BigOperators

variable {Γ Δ Color Client Jump : Type} {H G : ℕ}
variable [Fintype Γ] [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable {scheduler clock : System Γ H} {resource : System Δ G}
variable (driver : Data scheduler clock resource Color Client Jump)

private def optionSeed {I : Type} : Option I → Finset I
  | none => ∅
  | some i => {i}

private theorem optionSeed_ancestry {I : Type} [DecidableEq I] (keys : List (Request I Γ H))
    (unique : (Request.allNames H keys).Nodup) (entry : Option I) :
    (Request.ancestorNames H keys (optionSeed entry)).card ≤ H+1 := by
  cases entry with
  | none => simp [optionSeed, Request.ancestorNames]
  | some i => exact Request.singleton_ancestor_count H keys unique i

omit [Fintype Γ] [Nonempty Client] [Fintype Jump] in
private theorem idle_covered (c : Color) (flag : Bool) [DecidableEq (Coord scheduler clock Color)]
    (selection : Option clock.Coord) (y : Coord scheduler clock Color)
    (positive : 0 < ExpansionRows.coefficient
      ((EntryList.capped (clockIn scheduler clock c flag) driver.cap).value selection) y) :
    y ∈ (optionSeed selection).image (clockIn scheduler clock c flag) := by
  cases selection with
  | none => simp [EntryList.capped, ExpansionRows.coefficient] at positive
  | some i =>
    have same : clockIn scheduler clock c flag i = y := by
      by_contra dne
      simp [EntryList.capped, EntryList.coordinate_coeff, dne] at positive
    exact Finset.mem_image.mpr ⟨i,by simp [optionSeed],same⟩

/-- The named ancestry of a resource window row consists of its scheduler
representative footprint and at most two idle clock paths. -/
theorem resource_window_ancestry (clockUnique : clock.UniqueRequests)
    (c : Color) (triple : Fin driver.q) (r : driver.ResLabel)
    (choice : ExpansionRows.Choices
      (Target.resource.packetWeights driver.q (ColorLists.resourceIndex triple) driver.ε (driver.resRows r))
      ((driver.lists c).resourcePacket).Entry)
    (seed : Finset scheduler.Coord) (bound : ℕ)
    (charge : by
      classical
      exact (Request.ancestorNames H scheduler.roots seed).card ≤ bound)
    (covers : ∀ i, 0 < (driver.resRows r).coefficients i → ∀ y,
      0 < ExpansionRows.coefficient
        (((driver.lists c).resourcePacket).entry (.inl i) (ExpansionRows.fill choice (.inl i))) y →
      ∃ x ∈ seed, schedIn scheduler clock Color x = y) :
    (driver.system.rowAncestry (.inr (.inr ⟨c,triple,.inr ⟨r,choice⟩⟩))).card ≤ bound + 2*(H+1) := by
  classical
  let : DecidableEq (Coord scheduler clock Color) := Classical.decEq _
  let lists := driver.lists c
  let a : Option clock.Coord := ExpansionRows.fill choice (.inr 0)
  let b : Option clock.Coord := ExpansionRows.fill choice (.inr 1)
  let seedA := (optionSeed a).image (clockIn scheduler clock c false)
  let seedB := (optionSeed b).image (clockIn scheduler clock c true)
  let seedS := seed.image (schedIn scheduler clock Color)
  let all := seedS ∪ seedA ∪ seedB
  let label : driver.Label := .inr (.inr ⟨c,triple,.inr ⟨r,choice⟩⟩)
  have hs : (driver.row label).positiveNames ⊆ all := by
    intro y hy
    have hpos : 0 < (driver.row label).coefficients y := (Finset.mem_filter.mp hy).2
    let start := (ColorLists.resourceIndex_bounds triple).1
    let stop := (ColorLists.resourceIndex_bounds triple).2
    obtain ⟨k,active,use⟩ := lists.resourcePacket.row_positive_in_entry .resource start stop
      driver.ε (driver.resRows r) (driver.resSmall r.val) choice y hpos
    cases k with
    | inl i =>
      obtain ⟨x,hx,same⟩ := covers i active y use
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hx,same⟩))
    | inr k =>
      fin_cases k
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (driver.idle_covered c false a y use))
      · exact Finset.mem_union_right _ (driver.idle_covered c true b y use)
      · simp [Target.packetWeights, Target.idleWeights] at active
  change (Request.ancestorNames H (HirschJournal.Driver.Data.roots (scheduler := scheduler) (clock := clock) (Color := Color))
    (driver.row label).positiveNames).card ≤ _
  apply (Finset.card_le_card (Request.ancestorNames_mono _ _ hs)).trans
  dsimp only [all,seedS,seedA,seedB]
  rw [Request.ancestorNames_union, Request.ancestorNames_union,
    ancestry_scheduler, ancestry_clock, ancestry_clock]
  apply (Finset.card_union_le _ _).trans
  apply (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans
  rw [Finset.card_image_of_injective _ (schedIn scheduler clock Color).injective,
    Finset.card_image_of_injective _ (clockIn scheduler clock c false).injective,
    Finset.card_image_of_injective _ (clockIn scheduler clock c true).injective]
  have hai := optionSeed_ancestry clock.roots clockUnique a
  have hbi := optionSeed_ancestry clock.roots clockUnique b
  omega

end HirschJournal.Driver.Data

namespace HirschJournal.Driver.Data

open FixedPolygon

variable {Γ Δ Color Client Jump : Type} {H G : ℕ}
variable [Fintype Γ] [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable {scheduler clock : System Γ H} {resource : System Δ G}
variable (driver : Data scheduler clock resource Color Client Jump)

/-- A clock-floor row has just one original clock coordinate and its request
ancestors. -/
theorem clock_floor_ancestry (clockUnique : clock.UniqueRequests)
    (c : Color) (b : Bool) (i : clock.Coord) (k : Option Jump) :
    (driver.system.rowAncestry (.inr (.inl (c,b,i,k)))).card ≤ H+1 := by
  classical
  let : DecidableEq (Coord scheduler clock Color) := Classical.decEq _
  change (Request.ancestorNames H (HirschJournal.Driver.Data.roots (scheduler := scheduler)
    (clock := clock) (Color := Color)) ((driver.floor c b).row (clockIn scheduler clock c b i) k).positiveNames).card ≤ H+1
  have names : ((driver.floor c b).row (clockIn scheduler clock c b i) k).positiveNames =
      ({i} : Finset clock.Coord).image (clockIn scheduler clock c b) := by
    rw [Finset.image_singleton]
    exact BlockingRow.zeroFloor_positiveNames _
  rw [names, ancestry_clock, Finset.card_image_of_injective _ (clockIn scheduler clock c b).injective]
  exact Request.singleton_ancestor_count H clock.roots clockUnique i

/-- The ancestry of a scheduler row copied verbatim into the driver is
unchanged. -/
theorem scheduler_row_ancestry (r : scheduler.Row) :
    (driver.system.rowAncestry (.inl r)).card = (scheduler.rowAncestry r).card := by
  classical
  let : DecidableEq (Coord scheduler clock Color) := Classical.decEq _
  change (Request.ancestorNames H (HirschJournal.Driver.Data.roots (scheduler := scheduler)
    (clock := clock) (Color := Color)) (((scheduler.rows r).embed (schedIn scheduler clock Color)).positiveNames)).card =
      (Request.ancestorNames H scheduler.roots (scheduler.rows r).positiveNames).card
  rw [BlockingRow.positiveNames_embed, ancestry_scheduler,
    Finset.card_image_of_injective _ (schedIn scheduler clock Color).injective]

/-- A clock target preserves its old clock row ancestry and adds one idle
clock path and the chosen scheduler representative. -/
theorem clock_window_ancestry (clockUnique : clock.UniqueRequests)
    (c : Color) (triple : Fin driver.q) (late : Bool) (r : clock.Row)
    (choice : ExpansionRows.Choices
      ((clockTarget late).packetWeights driver.q (ColorLists.clockIndex triple late) driver.ε (clock.rows r))
      ((driver.lists c).clockPacket late).Entry)
    (seed : Finset scheduler.Coord) (bound : ℕ)
    (charge : by
      classical
      exact (Request.ancestorNames H scheduler.roots seed).card ≤ bound)
    (covers : ∀ y, 0 < ExpansionRows.coefficient
        (((driver.lists c).clockPacket late).entry (.inr 2) (ExpansionRows.fill choice (.inr 2))) y →
      ∃ x ∈ seed, schedIn scheduler clock Color x = y) :
    (driver.system.rowAncestry (.inr (.inr ⟨c,triple,.inl ⟨late,.inl ⟨r,choice⟩⟩⟩))).card ≤
      (clock.rowAncestry r).card + bound + (H+1) := by
  classical
  let : DecidableEq (Coord scheduler clock Color) := Classical.decEq _
  let lists := driver.lists c
  let idle : Fin 3 := if late then 0 else 1
  have idleType : ((lists.clockPacket late).Entry (.inr idle)) = Option clock.Coord := by
    cases late <;> rfl
  let chosen := cast idleType (ExpansionRows.fill choice (.inr idle))
  let seedA := (clock.rows r).positiveNames.image (clockIn scheduler clock c late)
  let seedB := (optionSeed chosen).image (clockIn scheduler clock c (!late))
  let seedS := seed.image (schedIn scheduler clock Color)
  let all := seedA ∪ seedS ∪ seedB
  let label : driver.Label := .inr (.inr ⟨c,triple,.inl ⟨late,.inl ⟨r,choice⟩⟩⟩)
  have hs : (driver.row label).positiveNames ⊆ all := by
    intro y hy
    have hpos : 0 < (driver.row label).coefficients y := (Finset.mem_filter.mp hy).2
    let start := (ColorLists.clockIndex_bounds triple late).1
    let stop := (ColorLists.clockIndex_bounds triple late).2
    obtain ⟨k,active,use⟩ := (lists.clockPacket late).row_positive_in_entry (clockTarget late) start stop
      driver.ε (clock.rows r) (driver.clockSmall r) choice y hpos
    cases k with
    | inl i =>
      have eq : clockIn scheduler clock c late i = y := by
        change 0 < ExpansionRows.coefficient (EntryList.coordinate (clockIn scheduler clock c late i)) y at use
        by_contra distinct
        simp [EntryList.coordinate_coeff,distinct] at use
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩,eq⟩))
    | inr k =>
      fin_cases k
      · cases late
        · simp [clockTarget, Target.packetWeights, Target.idleWeights] at active
        · exact Finset.mem_union_right _ (driver.idle_covered c false chosen y use)
      · cases late
        · exact Finset.mem_union_right _ (driver.idle_covered c true chosen y use)
        · simp [clockTarget, Target.packetWeights, Target.idleWeights] at active
      · obtain ⟨x,hx,same⟩ := covers y use
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,same⟩))
  change (Request.ancestorNames H (HirschJournal.Driver.Data.roots
    (scheduler := scheduler) (clock := clock) (Color := Color)) (driver.row label).positiveNames).card ≤ _
  apply (Finset.card_le_card (Request.ancestorNames_mono _ _ hs)).trans
  dsimp only [all,seedA,seedS,seedB]
  rw [Request.ancestorNames_union, Request.ancestorNames_union, ancestry_clock,
    ancestry_scheduler, ancestry_clock]
  apply (Finset.card_union_le _ _).trans
  apply (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans
  rw [Finset.card_image_of_injective _ (schedIn scheduler clock Color).injective,
    Finset.card_image_of_injective _ (clockIn scheduler clock c late).injective,
    Finset.card_image_of_injective _ (clockIn scheduler clock c (!late)).injective]
  have idleCount := optionSeed_ancestry clock.roots clockUnique chosen
  have old : (Request.ancestorNames H clock.roots (clock.rows r).positiveNames).card =
      (clock.rowAncestry r).card := rfl
  omega

/-- The cap in a clock window charges the chosen idle clock and the
chosen red representative. -/
theorem clock_cap_ancestry (clockUnique : clock.UniqueRequests)
    (c : Color) (triple : Fin driver.q) (late : Bool)
    (choice : Option clock.Coord × (Σ i, driver.Class i))
    (seed : Finset scheduler.Coord) (bound : ℕ)
    (charge : by
      classical
      exact (Request.ancestorNames H scheduler.roots seed).card ≤ bound)
    (covers : ∀ y, 0 < ExpansionRows.coefficient ((driver.lists c).allRed.value choice.2) y →
      ∃ x ∈ seed, schedIn scheduler clock Color x = y) :
    (driver.system.rowAncestry (.inr (.inr ⟨c,triple,.inl ⟨late,.inr choice⟩⟩))).card ≤
      bound + (H+1) := by
  classical
  let : DecidableEq (Coord scheduler clock Color) := Classical.decEq _
  let lists := driver.lists c
  let seedS := seed.image (schedIn scheduler clock Color)
  let seedC := (optionSeed choice.1).image (clockIn scheduler clock c (!late))
  let label : driver.Label := .inr (.inr ⟨c,triple,.inl ⟨late,.inr choice⟩⟩)
  have hs : (driver.row label).positiveNames ⊆ seedS ∪ seedC := by
    intro y hy
    let j := ColorLists.clockIndex triple late
    let idle := (EntryList.capped (lists.clock (!late)) lists.cap).value choice.1
    let red := (lists.allRed).value choice.2
    have hp : 0 < ExpansionRows.coefficient (clockCapExpansion late driver.q j driver.cap idle red) y :=
      (Finset.mem_filter.mp hy).2
    rw [cap_normal] at hp
    have factors : 0 < capDenominator late driver.q j ∧ 0 < idleClockCoefficient late driver.q j := by
      obtain ⟨lo,hi⟩ := slope_bounds (ColorLists.clockIndex_bounds triple late).1
        (ColorLists.clockIndex_bounds triple late).2
      change _ < capDenominator late driver.q (ColorLists.clockIndex triple late) ∧
        _ < idleClockCoefficient late driver.q (ColorLists.clockIndex triple late)
      cases late <;> simp only [capDenominator,idleClockCoefficient,Bool.false_eq_true,ite_false,ite_true]
      all_goals constructor <;> linarith
    by_cases used : 0 < ExpansionRows.coefficient idle y
    · exact Finset.mem_union_right _ (driver.idle_covered c (!late) choice.1 y used)
    · have hr : 0 < ExpansionRows.coefficient red y := by
        have left := mul_nonpos_of_nonneg_of_nonpos (div_pos factors.2 factors.1).le (le_of_not_gt used)
        exact (mul_pos_iff_of_pos_left (inv_pos.mpr factors.1)).mp (by linarith)
      obtain ⟨x,hx,same⟩ := covers y hr
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hx,same⟩)
  change (Request.ancestorNames H (HirschJournal.Driver.Data.roots
    (scheduler := scheduler) (clock := clock) (Color := Color)) (driver.row label).positiveNames).card ≤ _
  apply (Finset.card_le_card (Request.ancestorNames_mono _ _ hs)).trans
  dsimp only [seedS,seedC]
  rw [Request.ancestorNames_union, ancestry_scheduler, ancestry_clock]
  apply (Finset.card_union_le _ _).trans
  rw [Finset.card_image_of_injective _ (schedIn scheduler clock Color).injective,
    Finset.card_image_of_injective _ (clockIn scheduler clock c (!late)).injective]
  exact Nat.add_le_add charge (optionSeed_ancestry clock.roots clockUnique choice.1)

end HirschJournal.Driver.Data
