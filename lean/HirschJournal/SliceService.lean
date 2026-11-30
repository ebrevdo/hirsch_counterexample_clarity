import HirschJournal.GeometricStep

/-!
# Vertex service on the scheduler's physical coordinates (§§3–4)

At a feasible basis extend its retained coordinate values by zero. Every
supported row has exactly its basis slack there. Its tight equations admit
no nonzero retained motion, and its tight client set is exactly the set of
represented client groups used by the resource transfer.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.Driver.Data

open FixedPolygon FixedNormals

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {C I J : Type} [Fintype C] [Fintype I] [Nonempty I] [Fintype J]
variable (driver : Data scheduler clock resource C I J)

/-- The client set exhibited by supported tight physical red outputs. -/
def sliceClients (V : Set scheduler.Coord) (p : Point scheduler.Coord) (c : C) : Set I :=
  {i | ∃ k, (driver.red i k c).SupportedOn V ∧ (driver.red i k c).slack p = 0}

open Classical in
/-- §4, scheduler vertex alternative, stated on the physical scheduler slice.
The tight supported equations characterize a vertex by their common kernel. -/
def ServesVertices (s : ℝ) (c : C) : Prop :=
  ∀ V : Set scheduler.Coord, Viable scheduler.roots V → ∀ y : scheduler.Coord → ℝ,
    (∀ r : driver.ProbeLabel, (driver.probeRow r).SupportedOn V → 0 ≤ (driver.probeRow r).slack (s,y)) →
    (∀ v : V → ℝ, (∀ r ∈ tightSupported driver.probeRow V (s,y), (driver.probeRow r).normalOn V v = 0) → v = 0) →
    Viable resource.roots (driver.represented '' driver.sliceClients V (s,y) c)

omit [Fintype C] [Nonempty I] [Fintype J] in
open Classical in
/-- §3, why the scheduler's vertex statement suffices for the fixed-normal
argument. A feasible basis gives the identical supported red equalities. -/
theorem service_of_vertices {s : ℝ} {c : C} {parameter : C × I → ℝ} (service : driver.ServesVertices s c)
    (generic : ∀ V : Set scheduler.Coord, parameter ∈ genericParameters
      (groupedSlack (restrictedNormal driver.probeRow V) (driver.probeFixed V s parameter)
        (fun r => driver.group r.val))) : driver.ProbeService s c parameter := by
  intro V viable
  refine ⟨generic V,?_⟩
  intro basis feasible
  let normal := restrictedNormal driver.probeRow V
  let bounds (r : SupportedRows driver.probeRow V) := (driver.probeRow r.val).bound s
  let vertex := basis.point bounds
  let e : V ↪ scheduler.Coord := ⟨Subtype.val,Subtype.val_injective⟩
  let y := Coordinate.extend e vertex
  have values : (fun i : V => y i.val) = vertex := funext fun i => Coordinate.extend_at e vertex i
  have slack (r : SupportedRows driver.probeRow V) : (driver.probeRow r.val).slack (s,y) = basis.slack r bounds := by
    have eq := restrictedNormal_apply driver.probeRow V r y
    rw [values] at eq
    exact congrArg (· - bounds r) eq.symm
  have actual (r : driver.ProbeLabel) (hr : (driver.probeRow r).SupportedOn V) : 0 ≤ (driver.probeRow r).slack (s,y) :=
    (slack ⟨r,hr⟩).symm ▸ feasible ⟨r,hr⟩
  have rigid (v : V → ℝ) (motion : ∀ r ∈ tightSupported driver.probeRow V (s,y), (driver.probeRow r).normalOn V v = 0) : v = 0 := by
    apply basis.property.1
    rw [map_zero]
    funext i
    have fixed := basis.point_eq bounds i
    have zero : basis.slack i.val bounds = 0 := sub_eq_zero.mpr fixed
    have kept : i.val.val ∈ tightSupported driver.probeRow V (s,y) := ⟨i.val.property,(slack i.val).trans zero⟩
    exact motion i.val.val kept
  have clients : driver.sliceClients V (s,y) c =
      representedClients basis (fun r => driver.group r.val) bounds c := by
    ext i
    constructor
    · rintro ⟨k,sup,eq⟩
      let r : SupportedRows driver.probeRow V := ⟨.inr (c,⟨i,k⟩),sup⟩
      exact ⟨r,(slack r).symm.trans eq,rfl⟩
    · rintro ⟨⟨r|⟨b,j,k⟩,sup⟩,zero,group⟩
      · contradiction
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj group)
        exact ⟨k,sup,(slack ⟨.inr (b,⟨j,k⟩),sup⟩).trans zero⟩
  rw [← clients]
  exact service V viable y actual rigid

end HirschJournal.Driver.Data
