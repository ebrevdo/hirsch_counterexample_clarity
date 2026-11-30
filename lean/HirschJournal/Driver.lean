import HirschJournal.ClockFloors
import HirschJournal.PolygonFamily
import HirschJournal.RepresentedRows

/-!
# The system of rows for one polygon driver (§3)

The scheduler and the two clocks of every color occupy disjoint coordinates.
Only the scheduler's ordinary rows are installed directly. Its red rows enter
through the resource representatives in the polygon inequalities. The separate
physical input is joined to this system once by `System.join`.
-/

noncomputable section

open Set AffineMap

namespace HirschJournal.Driver

variable {Γ Δ : Type} {h d : ℕ}
variable (scheduler clock : System Γ h) (resource : System Δ d)

abbrev Coord (Color : Type) := scheduler.Coord ⊕ (Color × Bool × clock.Coord)

def schedIn (Color : Type) : scheduler.Coord ↪ Coord scheduler clock Color := ⟨Sum.inl,Sum.inl_injective⟩

def clockIn {Color : Type} (c : Color) (b : Bool) : clock.Coord ↪ Coord scheduler clock Color :=
  ⟨fun i => .inr (c,b,i),fun _ _ eq => congrArg (fun t : Color × Bool × clock.Coord => t.2.2)
    (Sum.inr_injective eq)⟩

/-- The data used to write the finite driver system. The red rows here already
include their group raises. Only the represented clients have class indices. -/
structure Data (Color Client Jump : Type) [Fintype Client] where
  represented : Client ↪ resource.Coord
  Class : Client → Type
  [classes : ∀ i, Fintype (Class i)]
  [hasClass : ∀ i, Nonempty (Class i)]
  red : ∀ i, Class i → Color → BlockingRow scheduler.Coord
  floor : Color → Bool → ClockFloors.Jumps Jump
  cap : ℝ
  ε : ℝ
  positive : 0 < ε
  q : ℕ
  clockSmall : ∀ r, |4*ε*(clock.rows r).bound.linear 1| ≤ 1/8
  resSmall : ∀ r, |4*ε*(resource.rows r).bound.linear 1| ≤ 1/8

attribute [instance] Data.classes Data.hasClass

namespace Data

variable {scheduler clock resource} {Color Client Jump : Type}
variable [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable (driver : Data scheduler clock resource Color Client Jump)

def lists (color : Color) : FixedPolygon.ColorLists clock.Coord Client (Coord scheduler clock Color) where
  clock b := clockIn scheduler clock color b
  Class := driver.Class
  red i k := (driver.red i k color).embed (schedIn scheduler clock Color)
  cap := driver.cap
  ε := driver.ε
  positive := driver.positive

abbrev ResLabel := {r : resource.Row // (resource.rows r).SupportedOn (range driver.represented)}

def resRows (r : driver.ResLabel) : BlockingRow Client :=
  (resource.rows r.val).onRepresented driver.represented r.property

abbrev WindowLabel (c : Color) := (driver.lists c).WindowLabel clock.rows driver.resRows driver.q

abbrev Label := scheduler.Row ⊕
  ((Color × Bool × clock.Coord × Option Jump) ⊕ (Σ c, driver.WindowLabel c))

def row : driver.Label → BlockingRow (Coord scheduler clock Color)
  | .inl r => (scheduler.rows r).embed (schedIn scheduler clock Color)
  | .inr (.inl (c,b,i,k)) => (driver.floor c b).row (clockIn scheduler clock c b i) k
  | .inr (.inr ⟨c,win⟩) =>
    (driver.lists c).polygonRow clock.rows driver.resRows driver.q driver.clockSmall (fun r => driver.resSmall r.val) win

/-- The root requests of the scheduler and all the clock copies occur once each. -/
def roots : List (Request (Coord scheduler clock Color) Γ h) :=
  scheduler.roots.map (Request.rename (schedIn scheduler clock Color)) ++
    (Finset.univ : Finset (Color × Bool)).toList.flatMap
      (fun (c,b) => clock.roots.map (Request.rename (clockIn scheduler clock c b)))

/-- §3. The actual driver, before joining a physical system. -/
abbrev system : System Γ h := by
  classical
  exact {
    Coord := Coord scheduler clock Color
    Row := driver.Label
    rows := driver.row
    roots := roots (scheduler := scheduler) (clock := clock) (Color := Color)
    floors x := by
      cases x with
      | inl i =>
        obtain ⟨r,w,good,eq⟩ := scheduler.floors i
        exact ⟨.inl r,w,good,System.embed_floor (schedIn scheduler clock Color) eq⟩
      | inr t =>
        obtain ⟨c,b,i⟩ := t
        refine ⟨.inr (.inl (c,b,i,none)),1,by norm_num,?_⟩
        change (BlockingRow.zeroFloor (clockIn scheduler clock c b i)).normal = _
        rw [BlockingRow.zeroFloor_normal,one_smul]
        rfl }

/-- §3. Every certificate on the installed system serves all requests of the
scheduler and of each clock on that component's own retained coordinates. -/
theorem viable_components (U : Set (Coord scheduler clock Color)) (served : Viable driver.system.roots U) :
    Viable scheduler.roots ((schedIn scheduler clock Color) ⁻¹' U) ∧
    ∀ c b, Viable clock.roots ((clockIn scheduler clock c b) ⁻¹' U) := by
  constructor
  · intro r hr
    apply (Request.serves_rename _ U r).mp
    exact served _ (List.mem_append_left _ (List.mem_map_of_mem hr))
  · intro c b r hr
    apply (Request.serves_rename _ U r).mp
    apply served
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨(c,b),by simp,List.mem_map_of_mem hr⟩

/-- §3. Every polygon inequality identified in a single-color calculation is
an actual labeled row of the joint system, regardless of the other colors. -/
theorem window_installed (c : Color) (w : driver.WindowLabel c) :
    ∃ k : driver.system.Row, driver.system.rows k =
      (driver.lists c).polygonRow clock.rows driver.resRows driver.q driver.clockSmall
      (fun r => driver.resSmall r.val) w := ⟨.inr (.inr ⟨c,w⟩),rfl⟩

/-- §3. At a feasible point both clocks are above their intended floor and
all the single-color window rows hold. -/
theorem feasible_components {p : Point (Coord scheduler clock Color)} (feas : Feasible driver.system.rows p) :
    Feasible scheduler.rows (p.1,p.2 ∘ schedIn scheduler clock Color) ∧
    (∀ c b i, (driver.floor c b).value p.1 ≤ p.2 (clockIn scheduler clock c b i)) ∧
    ∀ c, Feasible ((driver.lists c).polygonRow clock.rows driver.resRows driver.q
      driver.clockSmall (fun r => driver.resSmall r.val)) p := by
  refine ⟨fun r => ?_,fun c b i => ?_,fun c w => feas (.inr (.inr ⟨c,w⟩))⟩
  · exact ((scheduler.rows r).slack_embed (schedIn scheduler clock Color) p) ▸ feas (.inl r)
  · apply ((driver.floor c b).rows_iff _ p).mp
    exact fun k => feas (.inr (.inl (c,b,i,k)))

end Data
end HirschJournal.Driver
