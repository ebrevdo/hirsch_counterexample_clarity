import HirschJournal.UsedRed
import HirschJournal.ResourcePassage

/-!
# The fixed normal matrix on a retained scheduler slice (§3)

Its rows are precisely the supported ordinary and red rows. Each red row
keeps its color and client as the common raise parameter. Retained scheduler
velocities extend by zero to the outer retained coordinates.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal

namespace Coordinate

variable {I J : Type} (e : I ↪ J) (U : Set J)

def retained : e ⁻¹' U ↪ U :=
  ⟨fun x => ⟨e x.val,x.property⟩,fun _ _ eq => Subtype.ext (e.injective (congrArg Subtype.val eq))⟩

/-- Restrict the outer row normal along the zero extension of velocities. -/
theorem retained_normal [Fintype U] [Fintype (e ⁻¹' U)] (r : BlockingRow J) :
    (r.normalOn U).comp (extend (retained e U)) =
      ∑ i : e ⁻¹' U, r.coefficients (e i.val) • (LinearMap.proj i : (e ⁻¹' U → ℝ) →ₗ[ℝ] ℝ) := by
  ext v
  simp only [BlockingRow.normalOn,LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul]
  exact sum_extend (retained e U) (fun x : U => r.coefficients x.val) v

theorem extend_injective : Function.Injective (extend e) := by
  intro a b eq
  funext i
  simpa only [extend_at] using congrFun eq (e i)

end Coordinate

namespace Driver.Data

open FixedPolygon FixedNormals

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client Jump : Type} [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable (driver : Data scheduler clock resource Color Client Jump)

abbrev ProbeLabel := scheduler.Row ⊕ (Color × (Σ i, driver.Class i))

/-- The normals are written separately from the time bounds, so changing the
group raises leaves the supported row labels and their fixed matrix the same. -/
def probeRow (r : driver.ProbeLabel) : BlockingRow scheduler.Coord where
  coefficients := r.elim (fun s => (scheduler.rows s).coefficients) (fun (c,k) => (driver.red k.1 k.2 c).coefficients)
  bound := r.elim (fun s => (scheduler.rows s).bound) (fun (c,k) => (driver.red k.1 k.2 c).bound)
  nonneg_coefficients := by
    rcases r with s|⟨c,k⟩
    exacts [(scheduler.rows s).nonneg_coefficients,(driver.red k.1 k.2 c).nonneg_coefficients]
  exists_pos_coefficient := by
    rcases r with s|⟨c,k⟩
    exacts [(scheduler.rows s).exists_pos_coefficient,(driver.red k.1 k.2 c).exists_pos_coefficient]

def group : driver.ProbeLabel → Option (Color × Client) :=
  Sum.elim (fun _ => none) (fun (c,k) => some (c,k.1))

def usedAt (U : Set (Coord scheduler clock Color)) (p : Point (Coord scheduler clock Color)) :
    Set driver.ProbeLabel :=
  {s | ∃ c k, s = .inr (c,k) ∧ ∃ w : driver.WindowLabel c,
    (driver.row (.inr (.inr ⟨c,w⟩))).SupportedOn U ∧
    (driver.row (.inr (.inr ⟨c,w⟩))).slack p = 0 ∧ driver.UsesRed c w k}

omit [Nonempty Client] [Fintype Jump] [Fintype Color] in
/-- Individual coordinate floors persist on the combined ordinary/red slice
after erasing every row whose support leaves the retained set. -/
theorem probe_floors (V : Set scheduler.Coord) [Fintype V] :
    ∀ i, ∃ (r : SupportedRows driver.probeRow V) (w : ℝ), 0 < w ∧
      restrictedNormal driver.probeRow V r = w • LinearMap.proj i := by
  classical
  apply restricted_individual_floors
  intro i
  obtain ⟨r,w,positive,eq⟩ := scheduler.floors i
  refine ⟨.inl r,w,positive,?_⟩
  intro j
  have eval := congrArg (fun (f : (scheduler.Coord → ℝ) →ₗ[ℝ] ℝ) => f (Pi.single j 1)) eq
  simpa [probeRow,BlockingRow.normal,Pi.single_apply,eq_comm] using eval

/-- The affine bounds of ordinary rows at a given probe time and the
unraised bounds of red rows. Adding the selected group raise recovers the
actual right-hand sides. -/
def probeFixed (V : Set scheduler.Coord) (s : ℝ) (parameter : Color × Client → ℝ)
    (r : SupportedRows driver.probeRow V) : ℝ :=
  (driver.probeRow r.val).bound s - (driver.group r.val).elim 0 parameter

omit [Nonempty Client] [Fintype Jump] [Fintype Color] in
theorem probeBounds (V : Set scheduler.Coord) (s : ℝ) (parameter : Color × Client → ℝ)
    (r : SupportedRows driver.probeRow V) :
    groupedBounds (driver.probeFixed V s parameter) (fun r => driver.group r.val) parameter r =
      (driver.probeRow r.val).bound s := by
  change (driver.group r.val).elim 0 (fun g => LinearMap.proj g) parameter + _ = _
  rcases r with ⟨r,hr⟩
  cases r <;> simp [probeFixed,group]

end Driver.Data
end HirschJournal
