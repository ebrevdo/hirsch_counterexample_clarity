import HirschJournal.SliceService

/-!
# One rational raise per color and client (§3)

Changing a lower bound adds a constant to its affine time bound. All classes
of a client receive the same raise at a given color, so the fixed matrices
are identical across choices. The finitely many probes and restricted
coordinate sets admit a single rational vector inside any prescribed open box.
-/

noncomputable section

open Set AffineMap

namespace HirschJournal.Driver.Data

open FixedNormals

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {C I J S : Type} [Fintype C] [Fintype I] [Fintype S]
variable (seed : Data scheduler clock resource C I J)

/-- Raise only the affine bounds of the scheduler's red rows. -/
def raiseBy (parameter : C × I → ℝ) : Data scheduler clock resource C I J :=
  {seed with red := fun i k c => {seed.red i k c with
    bound := (seed.red i k c).bound + AffineMap.const ℝ ℝ (parameter (c,i))}}

omit [Fintype C] [Fintype S] in
/-- The right-hand side used before adding the common raise is precisely the
unraised physical right-hand side of this row. -/
theorem fixed_after_raise (parameter : C × I → ℝ) (s : ℝ) (V : Set scheduler.Coord)
    (r : SupportedRows seed.probeRow V) :
    (seed.raiseBy parameter).probeFixed V s parameter r = (seed.probeRow r.val).bound s := by
  rcases r with ⟨r|⟨c,k⟩,sup⟩
  · change _ - 0 = _; exact sub_zero _
  · change (seed.red k.1 k.2 c).bound s + parameter (c,k.1) - parameter (c,k.1) = _
    exact add_sub_cancel_right ..

/-- §3. The same rational raises give the generic velocities and the
geometric service property at every designated probe. -/
theorem choose_serving_raises (sites : S → ℚ) (color : S → C) (allowed : Set (C × I → ℝ))
    (openBox : IsOpen allowed) (has : allowed.Nonempty)
    (service : ∀ p ∈ allowed, ∀ i, (seed.raiseBy p).ServesVertices (sites i) (color i)) :
    ∃ q : C × I → ℚ, (fun x => (q x:ℝ)) ∈ allowed ∧ ∀ i,
      (seed.raiseBy (fun x => (q x:ℝ))).ProbeService (sites i) (color i) (fun x => (q x:ℝ)) := by
  classical
  obtain ⟨q,member,generic⟩ := generic_on_slices seed.probeRow seed.group
    (fun s r => (seed.probeRow r).bound (sites s)) allowed openBox has
  let p (x) : ℝ := q x
  refine ⟨q,member,fun i => (seed.raiseBy p).service_of_vertices (service p member i) ?_⟩
  intro V
  have fixed := funext (seed.fixed_after_raise p (sites i) V)
  rw [fixed]
  exact generic V i

end HirschJournal.Driver.Data
