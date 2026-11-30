import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One inner piece per outer piece

A component of §2 and §3 of
`a-self-contained-polynomial-hirsch-counterexample-journal.tex`.
The construction of the midpoint certificate from the clock or scheduler
velocities is a hypothesis of the transfer theorem.
-/

open AffineMap
open scoped BigOperators

namespace HirschJournal

universe u

/-- §2, “Which coordinates suffice?” A request at depth zero names one
coordinate. At positive depth each letter gives a list of lower-depth requests. -/
def Request (ι Γ : Type u) : ℕ → Type u
  | 0 => ι
  | h + 1 => ι × (Γ → List (Request ι Γ h))

/-- §2, “Which coordinates suffice?” Retaining a request's coordinate serves it,
as does serving every request in one of its letter lists. -/
def Request.Serves {ι Γ : Type u} (U : Set ι) : {h : ℕ} → Request ι Γ h → Prop
  | 0, i => i ∈ U
  | _ + 1, node =>
    node.1 ∈ U ∨ ∃ letter, ∀ child ∈ node.2 (letter : Γ), Request.Serves (Γ := Γ) U child

/-- §2, “Which coordinates suffice?” Adding coordinates preserves service. -/
theorem Request.serves_mono {ι Γ : Type u} {U W : Set ι} (hUW : U ⊆ W) :
    {h : ℕ} → (request : Request ι Γ h) → request.Serves U → request.Serves W
  | 0, _, h => hUW h
  | _ + 1, node, h => by
    obtain ⟨i, choices⟩ := node
    change i ∈ U ∨ ∃ letter, ∀ child ∈ choices letter, child.Serves U at h
    change i ∈ W ∨ ∃ letter, ∀ child ∈ choices letter, child.Serves W
    rcases h with hi | ⟨letter, hchildren⟩
    · exact Or.inl (hUW hi)
    · exact Or.inr ⟨letter, fun child hmem => Request.serves_mono hUW child (hchildren child hmem)⟩

/-- §2, “Which coordinates suffice?” A viable set serves all root requests. -/
def Viable {ι Γ : Type u} {h : ℕ} (roots : List (Request ι Γ h)) (U : Set ι) : Prop :=
  ∀ request ∈ roots, request.Serves U

/-- §2, “Which coordinates suffice?” Adding coordinates preserves viability. -/
theorem viable_mono {ι Γ : Type u} {h : ℕ} {roots : List (Request ι Γ h)}
    {U W : Set ι} (hUW : U ⊆ W) (hU : Viable roots U) : Viable roots W :=
  fun request hmem => request.serves_mono hUW (hU request hmem)

/-- The same root condition holds on each component of a concatenated root list. -/
theorem viable_append_iff {ι Γ : Type u} {h : ℕ} {left right : List (Request ι Γ h)}
    {U : Set ι} : Viable (left ++ right) U ↔ Viable left U ∧ Viable right U := by
  simp only [Viable, List.mem_append]
  constructor
  · intro h
    exact ⟨fun request hmem => h request (Or.inl hmem), fun request hmem => h request (Or.inr hmem)⟩
  · rintro ⟨hleft, hright⟩ request (hmem | hmem)
    · exact hleft request hmem
    · exact hright request hmem

/-- §2, “From crossings to edge distance.” The fixed-time variables follow
the time coordinate. -/
abbrev Point (ι : Type*) := ℝ × (ι → ℝ)

/-- §2, equation (blocking). A row is (b \cdot y \ge \ell(x)). Row labels belong
to the indexing type of the family, so equal inequalities can have distinct
labels. -/
structure BlockingRow (ι : Type*) where
  coefficients : ι → ℝ
  nonneg_coefficients : ∀ i, 0 ≤ coefficients i
  exists_pos_coefficient : ∃ i, 0 < coefficients i
  bound : ℝ →ᵃ[ℝ] ℝ

namespace BlockingRow

variable {ι : Type*}

/-- The row is retained by a restriction to (U) precisely when no
coordinate with positive coefficient is omitted. -/
def SupportedOn (row : BlockingRow ι) (U : Set ι) : Prop :=
  ∀ i, 0 < row.coefficients i → i ∈ U

/-- The row's linear form on the retained coordinate subspace. -/
noncomputable def normalOn (row : BlockingRow ι) (U : Set ι) [Fintype U] :
    (U → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : U, row.coefficients i • (LinearMap.proj i : (U → ℝ) →ₗ[ℝ] ℝ)

variable [Fintype ι]

/-- The row's linear form on the full coordinate space. -/
noncomputable def normal (row : BlockingRow ι) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, row.coefficients i • (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)

/-- The row slack is (b \cdot y - \ell(x)). -/
noncomputable def slack (row : BlockingRow ι) (p : Point ι) : ℝ :=
  row.normal p.2 - row.bound p.1

/-- The linear-form definition of slack agrees with the manuscript's sum. -/
theorem slack_eq_sum (row : BlockingRow ι) (p : Point ι) :
    row.slack p = (∑ i, row.coefficients i * p.2 i) - row.bound p.1 := by
  simp [slack, normal, LinearMap.sum_apply, smul_eq_mul]

/-- An input row has affine slack on a chord, even if the reading used
to find the chord's endpoints is not affine. -/
theorem slack_lineMap (row : BlockingRow ι) (p q : Point ι) (t : ℝ) :
    row.slack (lineMap p q t) = lineMap (row.slack p) (row.slack q) t := by
  rw [slack, fst_lineMap, snd_lineMap, row.bound.apply_lineMap,
    lineMap_apply_ring, lineMap_apply_ring, lineMap_apply_module]
  simp only [map_add, map_smul, smul_eq_mul, slack]
  ring

end BlockingRow

/-- §2, “Which coordinates suffice?” Simultaneous feasibility of the rows. -/
def Feasible {ι R : Type*} [Fintype ι] (rows : R → BlockingRow ι) (p : Point ι) : Prop :=
  ∀ r, 0 ≤ (rows r).slack p

/-- §2, “Which coordinates suffice?” Tight row labels supported on the chosen
set of retained coordinates. -/
def tightSupported {ι R : Type*} [Fintype ι] (rows : R → BlockingRow ι)
    (U : Set ι) (p : Point ι) : Set R :=
  {r | (rows r).SupportedOn U ∧ (rows r).slack p = 0}

/-- §2, “Which coordinates suffice?” The subspace (K_U(x,y)) of fixed-time
motions annihilating every tight supported row. -/
noncomputable def restrictedKernel {ι R : Type*} [Fintype ι]
    (rows : R → BlockingRow ι) (U : Set ι) [Fintype U] (p : Point ι) :
    Submodule ℝ (U → ℝ) :=
  ⨅ r : tightSupported rows U p, LinearMap.ker ((rows r).normalOn U)

/-- Adding tight rows shrinks the restricted kernel for a fixed retained set. -/
theorem restrictedKernel_anti {ι R : Type*} [Fintype ι]
    (rows : R → BlockingRow ι) (U : Set ι) [Fintype U] {p q : Point ι}
    (h : tightSupported rows U p ⊆ tightSupported rows U q) :
    restrictedKernel rows U q ≤ restrictedKernel rows U p := by
  refine le_iInf fun r => ?_
  exact iInf_le (fun i : tightSupported rows U q => LinearMap.ker ((rows i).normalOn U))
    ⟨r, h r.property⟩

/-- §3, “One inner piece per outer piece.” If a nonnegative affine slack
vanishes at an interior point, both endpoint slacks are zero. -/
theorem endpoint_slacks_eq_zero_of_interior {left right t : ℝ}
    (hl : 0 ≤ left) (hr : 0 ≤ right) (ht : 0 < t) (ht' : t < 1)
    (hzero : lineMap left right t = 0) : left = 0 ∧ right = 0 := by
  rw [lineMap_apply_ring] at hzero
  have hleft : 0 ≤ (1 - t) * left := mul_nonneg (by linarith) hl
  have hright : 0 ≤ t * right := mul_nonneg ht.le hr
  have hleft' : (1 - t) * left = 0 := by linarith
  have hright' : t * right = 0 := by linarith
  exact ⟨(mul_eq_zero.mp hleft').resolve_left (by linarith),
    (mul_eq_zero.mp hright').resolve_left ht.ne'⟩

/-- §3, “One inner piece per outer piece.” Feasibility holds on the chord
between feasible endpoints. -/
theorem feasible_lineMap {ι R : Type*} [Fintype ι] {rows : R → BlockingRow ι}
    {p q : Point ι} (hp : Feasible rows p) (hq : Feasible rows q)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : Feasible rows (lineMap p q t) := by
  intro r
  rw [BlockingRow.slack_lineMap, lineMap_apply_ring]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hp r)) (mul_nonneg ht.1 (hq r))

/-- The tight supported rows at an interior point of a feasible chord are
exactly the tight supported rows common to both endpoints. -/
theorem tightSupported_lineMap_interior {ι R : Type*} [Fintype ι]
    {rows : R → BlockingRow ι} (U : Set ι) {p q : Point ι}
    (hp : Feasible rows p) (hq : Feasible rows q) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    tightSupported rows U (lineMap p q t) = tightSupported rows U p ∩ tightSupported rows U q := by
  ext r
  change ((rows r).SupportedOn U ∧ (rows r).slack (lineMap p q t) = 0) ↔
    (((rows r).SupportedOn U ∧ (rows r).slack p = 0) ∧
      ((rows r).SupportedOn U ∧ (rows r).slack q = 0))
  rw [BlockingRow.slack_lineMap]
  constructor
  · rintro ⟨hsupport, hzero⟩
    obtain ⟨hl, hr⟩ := endpoint_slacks_eq_zero_of_interior (hp r) (hq r) ht ht' hzero
    exact ⟨⟨hsupport, hl⟩, ⟨hsupport, hr⟩⟩
  · rintro ⟨⟨hsupport, hl⟩, ⟨_, hr⟩⟩
    simp [hsupport, hl, hr]

/-- §3, “One inner piece per outer piece.” Each row tight at the midpoint
reading has an affine expansion with zero midpoint slack. Nonnegativity of
the expansion at the outer endpoints forces that same row to be tight at
the two endpoint readings, since input slack scaled by `ε` is bounded above
by every expansion slack. Consequently the same row stays tight on the
whole chord, including its endpoints. -/
theorem tightSupported_le_chord {ι R A : Type*} [Fintype ι] [AddCommGroup A] [Module ℝ A]
    {rows : R → BlockingRow ι} (U : Set ι) {p q : A} (read : A → Point ι)
    (hp : Feasible rows (read p)) (hq : Feasible rows (read q)) {ε : ℝ} (hε : 0 < ε)
    (expansions : R → Set (A →ᵃ[ℝ] ℝ))
    (hmajor : ∀ r e, e ∈ expansions r →
      ε * (rows r).slack (read p) ≤ e p ∧ ε * (rows r).slack (read q) ≤ e q)
    (hattain : ∀ r ∈ tightSupported rows U (read (lineMap p q (1 / 2 : ℝ))),
      ∃ e ∈ expansions r, e (lineMap p q (1 / 2 : ℝ)) = 0)
    (t : ℝ) :
    tightSupported rows U (read (lineMap p q (1 / 2 : ℝ))) ⊆
      tightSupported rows U (lineMap (read p) (read q) t) := by
  intro r hrow
  obtain ⟨e, he, hezero⟩ := hattain r hrow
  obtain ⟨hl, hr⟩ := hmajor r e he
  rw [e.apply_lineMap] at hezero
  obtain ⟨hel, her⟩ := endpoint_slacks_eq_zero_of_interior
    ((mul_nonneg hε.le (hp r)).trans hl) ((mul_nonneg hε.le (hq r)).trans hr)
    (by norm_num) (by norm_num) hezero
  have hl' : (rows r).slack (read p) = 0 := by
    rw [hel] at hl
    exact le_antisymm (nonpos_of_mul_nonpos_right hl hε) (hp r)
  have hr' : (rows r).slack (read q) = 0 := by
    rw [her] at hr
    exact le_antisymm (nonpos_of_mul_nonpos_right hr hε) (hq r)
  exact ⟨hrow.1, by simp [(rows r).slack_lineMap, hl', hr']⟩

/-- Appendix B, “Allowing moves in a face”. The restriction certifies
a feasible point when at most `J` fixed-time directions remain. -/
def CertifiesAt (J : ℕ) {ι Γ : Type u} {R : Type*} [Fintype ι] {h : ℕ}
    (roots : List (Request ι Γ h)) (rows : R → BlockingRow ι)
    (U : Set ι) [Fintype U] (p : Point ι) : Prop :=
  Feasible rows p ∧ Viable roots U ∧ Module.finrank ℝ (restrictedKernel rows U p) ≤ J

/-- §2, “Which coordinates suffice?” A fixed retained set certifies a point if
it is viable and its restricted fixed-time kernel has dimension at most two.
Feasibility is included to distinguish certificates of feasible points. -/
def Certifies {ι Γ : Type u} {R : Type*} [Fintype ι] {h : ℕ} (roots : List (Request ι Γ h))
    (rows : R → BlockingRow ι) (U : Set ι) [Fintype U] (p : Point ι) : Prop :=
  CertifiesAt 2 roots rows U p

/-- Appendix B, kernel transfer. The linear injection at a window preserves
every chosen upper bound on the transverse dimension. -/
theorem certifiesAt_of_injective_kernel_lift {J : ℕ} {ι Γ : Type u} {R V : Type*}
    [Fintype ι] [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    {h : ℕ} {roots : List (Request ι Γ h)} {rows : R → BlockingRow ι}
    {U : Set ι} [Fintype U] {p : Point ι} (feasible : Feasible rows p)
    (served : Viable roots U) (lift : restrictedKernel rows U p →ₗ[ℝ] V)
    (injective : Function.Injective lift) (bound : Module.finrank ℝ V ≤ J) :
    CertifiesAt J roots rows U p :=
  ⟨feasible, served, (LinearMap.finrank_le_finrank_of_injective injective).trans bound⟩

/-- Appendix B, “Allowing moves in a face”. A certified set larger than
the allowance must support a tight row. -/
theorem exists_tightSupported_of_certifiesAt {J : ℕ} {ι Γ : Type u} {R : Type*}
    [Fintype ι] {h : ℕ} {roots : List (Request ι Γ h)} {rows : R → BlockingRow ι}
    {U : Set ι} [Fintype U] {p : Point ι} (cert : CertifiesAt J roots rows U p)
    (size : J < Fintype.card U) : ∃ r, r ∈ tightSupported rows U p := by
  by_contra none
  have full : restrictedKernel rows U p = ⊤ :=
    top_unique (le_iInf fun r => False.elim (none ⟨r, r.property⟩))
  have bound := cert.2.2
  rw [full, finrank_top, Module.finrank_fintype_fun_eq_card] at bound
  exact size.not_ge bound

/-- §3, “Transferring the kernel bound.” An injective linear velocity lift
into a finite-dimensional outer kernel with dimension at most two
supplies the input certificate once feasibility and viability are established. -/
theorem certifies_of_injective_kernel_lift {ι Γ : Type u} {R V : Type*}
    [Fintype ι] [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    {h : ℕ} {roots : List (Request ι Γ h)} {rows : R → BlockingRow ι}
    {U : Set ι} [Fintype U] {p : Point ι} (hp : Feasible rows p)
    (hU : Viable roots U) (lift : restrictedKernel rows U p →ₗ[ℝ] V)
    (hinjective : Function.Injective lift) (hV : Module.finrank ℝ V ≤ 2) :
    Certifies roots rows U p :=
  certifiesAt_of_injective_kernel_lift hp hU lift hinjective hV

/-- §3, “Transferring the kernel bound.” A certifying set of size at least
three supports a tight row. With no tight rows the kernel would be the
entire retained coordinate space. -/
theorem exists_tightSupported_of_certifies {ι Γ : Type u} {R : Type*}
    [Fintype ι] {h : ℕ} {roots : List (Request ι Γ h)} {rows : R → BlockingRow ι}
    {U : Set ι} [Fintype U] {p : Point ι} (hcert : Certifies roots rows U p)
    (hsize : 3 ≤ Fintype.card U) : ∃ r, r ∈ tightSupported rows U p :=
  exists_tightSupported_of_certifiesAt (J := 2) hcert hsize

/-- §3, “One inner piece per outer piece.” The reading of the midpoint need
not lie on the chord. Its viable set and dimension bound nevertheless
certify the entire feasible chord through the two endpoint readings. -/
theorem certifies_chord {allowance : ℕ} {ι Γ : Type u} {R A : Type*} [Fintype ι] [AddCommGroup A] [Module ℝ A]
    {h : ℕ} {roots : List (Request ι Γ h)} {rows : R → BlockingRow ι}
    (U : Set ι) [Fintype U] {p q : A} (read : A → Point ι)
    (hp : Feasible rows (read p)) (hq : Feasible rows (read q)) {ε : ℝ} (hε : 0 < ε)
    (expansions : R → Set (A →ᵃ[ℝ] ℝ))
    (hmajor : ∀ r e, e ∈ expansions r →
      ε * (rows r).slack (read p) ≤ e p ∧ ε * (rows r).slack (read q) ≤ e q)
    (hattain : ∀ r ∈ tightSupported rows U (read (lineMap p q (1 / 2 : ℝ))),
      ∃ e ∈ expansions r, e (lineMap p q (1 / 2 : ℝ)) = 0)
    (hmid : CertifiesAt allowance roots rows U (read (lineMap p q (1 / 2 : ℝ))))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    CertifiesAt allowance roots rows U (lineMap (read p) (read q) t) := by
  have hrows := tightSupported_le_chord U read hp hq hε expansions hmajor hattain t
  have hker := restrictedKernel_anti rows U hrows
  exact ⟨feasible_lineMap hp hq ht, hmid.2.1, (Submodule.finrank_mono hker).trans hmid.2.2⟩

/-- §3, “Reading an earlier system from a tangent.” An affine expansion chooses
one affine entry independently from each list used in an input row. A
singleton list represents a term that was already affine. -/
noncomputable def weightedExpansion {J A : Type*} [Fintype J] [AddCommGroup A] [Module ℝ A]
    {E : J → Type*} (weight : J → ℝ) (entry : ∀ j, E j → A →ᵃ[ℝ] ℝ)
    (offset : A →ᵃ[ℝ] ℝ) (choice : ∀ j, E j) : A →ᵃ[ℝ] ℝ :=
  offset + ∑ j, weight j • entry j (choice j)

theorem weightedExpansion_apply {J A : Type*} [Fintype J] [AddCommGroup A] [Module ℝ A]
    {E : J → Type*} (weight : J → ℝ) (entry : ∀ j, E j → A →ᵃ[ℝ] ℝ)
    (offset : A →ᵃ[ℝ] ℝ) (choice : ∀ j, E j) (p : A) :
    weightedExpansion weight entry offset choice p =
      offset p + ∑ j, weight j * entry j (choice j) p := by
  have evaluateSum (indices : Finset J) :
      (∑ j ∈ indices, weight j • entry j (choice j)) p =
        ∑ j ∈ indices, weight j * entry j (choice j) p := by
    classical
    induction indices using Finset.induction_on with
    | empty => simp
    | insert j indices hmem ih =>
      rw [Finset.sum_insert hmem, Finset.sum_insert hmem]
      change weight j * entry j (choice j) p + (∑ i ∈ indices, weight i • entry i (choice i)) p = _
      rw [ih]
  change offset p + (∑ j, weight j • entry j (choice j)) p = _
  rw [evaluateSum]

/-- §3, equation (polygon-row). A weighted sum of minima with nonnegative
weights is the least slack over the affine expansions. The minima may be
nested: flattening the choices for a resource entry amounts to including the
choices of its client and representative in its list. -/
theorem weightedExpansion_least {J A : Type*} [Fintype J] [AddCommGroup A] [Module ℝ A]
    {E : J → Type*} (weight : J → ℝ) (hweight : ∀ j, 0 ≤ weight j)
    (entry : ∀ j, E j → A →ᵃ[ℝ] ℝ) (offset : A →ᵃ[ℝ] ℝ) (p : A)
    (minimum : J → ℝ)
    (hminimum : ∀ j, IsLeast (Set.range fun e : E j => entry j e p) (minimum j)) :
    IsLeast (Set.range fun choice => weightedExpansion weight entry offset choice p)
      (offset p + ∑ j, weight j * minimum j) := by
  classical
  choose choice hchoice using fun j => (hminimum j).1
  constructor
  · use choice
    simp only [weightedExpansion_apply, hchoice]
  · rintro _ ⟨other, rfl⟩
    change _ ≤ weightedExpansion weight entry offset other p
    rw [weightedExpansion_apply]
    apply add_le_add_right
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ((hminimum j).2 ⟨other j, rfl⟩) (hweight j)

/-- §3, “One inner piece per outer piece.” Applying the manuscript's exact
identity between scaled input slack and the least expansion slack gives
feasibility and a single qualifying set for the whole chord. The hypotheses
express this identity on one outer piece, feasibility of its imposed
expansion rows, and the certificate constructed at the midpoint. -/
theorem certifies_chord_of_least_slack {allowance : ℕ} {ι Γ : Type u} {R A : Type*}
    [Fintype ι] [AddCommGroup A] [Module ℝ A] {h : ℕ} {roots : List (Request ι Γ h)}
    {rows : R → BlockingRow ι} (U : Set ι) [Fintype U] {p q : A}
    (read : A → Point ι) {ε : ℝ} (hε : 0 < ε) (expansions : R → Set (A →ᵃ[ℝ] ℝ))
    (hslack : ∀ r (s : ℝ), s ∈ Set.Icc 0 1 →
      IsLeast ((fun e : A →ᵃ[ℝ] ℝ => e (lineMap p q s)) '' expansions r)
        (ε * (rows r).slack (read (lineMap p q s))))
    (houter : ∀ r e, e ∈ expansions r → 0 ≤ e p ∧ 0 ≤ e q)
    (hmid : CertifiesAt allowance roots rows U (read (lineMap p q (1 / 2 : ℝ))))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    CertifiesAt allowance roots rows U (lineMap (read p) (read q) t) := by
  have hleft r : IsLeast ((fun e : A →ᵃ[ℝ] ℝ => e p) '' expansions r)
      (ε * (rows r).slack (read p)) := by
    simpa using hslack r 0 (by simp)
  have hright r : IsLeast ((fun e : A →ᵃ[ℝ] ℝ => e q) '' expansions r)
      (ε * (rows r).slack (read q)) := by
    simpa using hslack r 1 (by simp)
  have hp : Feasible rows (read p) := by
    intro r
    obtain ⟨e, he, hval⟩ := (hleft r).1
    exact nonneg_of_mul_nonneg_right (hval ▸ (houter r e he).1) hε
  have hq : Feasible rows (read q) := by
    intro r
    obtain ⟨e, he, hval⟩ := (hright r).1
    exact nonneg_of_mul_nonneg_right (hval ▸ (houter r e he).2) hε
  apply certifies_chord U read hp hq hε expansions _ _ hmid ht
  · intro r e he
    exact ⟨(hleft r).2 ⟨e, he, rfl⟩, (hright r).2 ⟨e, he, rfl⟩⟩
  · intro r hrow
    obtain ⟨e, he, hval⟩ := (hslack r (1 / 2) (by norm_num)).1
    have htight : (rows r).slack (read (lineMap p q (1 / 2 : ℝ))) = 0 := hrow.2
    exact ⟨e, he, hval.trans (by rw [htight, mul_zero])⟩

/-- §3, “One inner piece per outer piece.” Interpolation on prescribed
parameter knots joins consecutive chords continuously. Each knot interval
uses a single affine parametrization. -/
theorem exists_polygonal_interpolation {ι : Type*} {n : ℕ}
    (knot : Fin (n + 1) → ℝ) (hknot : StrictMono knot)
    (vertex : Fin (n + 1) → Point ι) :
    ∃ path : ℝ → Point ι,
      ContinuousOn path (Set.Icc (knot 0) (knot (Fin.last n))) ∧
      (∀ i, path (knot i) = vertex i) ∧
      ∀ (i : Fin n) s, s ∈ Set.Icc (knot i.castSucc) (knot i.succ) →
        path s = lineMap (vertex i.castSucc) (vertex i.succ)
          ((s - knot i.castSucc) / (knot i.succ - knot i.castSucc)) := by
  induction n with
  | zero =>
    refine ⟨fun _ => vertex 0, continuousOn_const, ?_, fun i => Fin.elim0 i⟩
    intro i
    have hi : i = 0 := by apply Fin.ext; omega
    simp [hi]
  | succ n ih =>
    let prevKnot : Fin (n + 1) → ℝ := knot ∘ Fin.castSucc
    let prevVertex : Fin (n + 1) → Point ι := vertex ∘ Fin.castSucc
    obtain ⟨prev, hprev, hvertices, hpieces⟩ :=
      ih prevKnot (hknot.comp Fin.strictMono_castSucc) prevVertex
    let join := knot (Fin.last n).castSucc
    let far := knot (Fin.last (n + 1))
    let edge : ℝ → Point ι := fun s =>
      lineMap (vertex (Fin.last n).castSucc) (vertex (Fin.last (n + 1)))
        ((s - join) / (far - join))
    have hjoin : prev join = edge join := by
      dsimp [edge, join, far]
      simpa [prevKnot, prevVertex] using hvertices (Fin.last n)
    have hfar : join < far := hknot (Fin.castSucc_lt_last _)
    have hleft : knot 0 ≤ join := hknot.monotone (Fin.zero_le _)
    have hedge : Continuous edge :=
      lineMap_continuous.comp ((continuous_id.sub continuous_const).div_const _)
    let path : ℝ → Point ι := fun s => if s ≤ join then prev s else edge s
    have hpathLeft {s : ℝ} (hs : s ≤ join) : path s = prev s := by
      simp [path, hs]
    have hpathRight {s : ℝ} (hs : join ≤ s) : path s = edge s := by
      obtain rfl | hlt := eq_or_lt_of_le hs
      · rw [hpathLeft le_rfl, hjoin]
      · simp [path, hlt.not_ge]
    have hleftContinuous : ContinuousOn path (Set.Icc (knot 0) join) := by
      apply hprev.congr
      exact fun s hs => hpathLeft hs.2
    have hrightContinuous : ContinuousOn path (Set.Icc join far) :=
      hedge.continuousOn.congr (fun s hs => hpathRight hs.1)
    refine ⟨path, ?_, ?_, ?_⟩
    · rw [← Set.Icc_union_Icc_eq_Icc hleft hfar.le]
      exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr
        ⟨hleftContinuous, hrightContinuous⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hpathRight hfar.le]
        have hratio : (far - join) / (far - join) = 1 := div_self (sub_ne_zero.mpr hfar.ne')
        simp [edge, hratio]
      · have hj : knot j.castSucc ≤ join :=
          hknot.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
        exact (hpathLeft hj).trans (hvertices j)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro s hs
        exact hpathRight hs.1
      · intro s hs
        have hj : knot j.castSucc.succ ≤ join :=
          hknot.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j.succ))
        exact (hpathLeft (hs.2.trans hj)).trans (hpieces j s hs)

/-- Every parameter in a sequence of knot intervals belongs to an adjacent
interval, except that the point in a zero-piece subdivision is alone. -/
theorem knotInterval_cover {n : ℕ} (knot : Fin (n + 1) → ℝ) (hknot : StrictMono knot)
    {s : ℝ} (hs : s ∈ Set.Icc (knot 0) (knot (Fin.last n))) :
    s = knot 0 ∨ ∃ i : Fin n, s ∈ Set.Icc (knot i.castSucc) (knot i.succ) := by
  induction n with
  | zero =>
    have hlast : Fin.last 0 = 0 := rfl
    exact Or.inl (le_antisymm (hlast ▸ hs.2) hs.1)
  | succ n ih =>
    by_cases hleft : s ≤ knot (Fin.last n).castSucc
    · rcases ih (knot ∘ Fin.castSucc) (hknot.comp Fin.strictMono_castSucc) ⟨hs.1, hleft⟩ with
        heq | ⟨i, hi⟩
      · exact Or.inl heq
      · exact Or.inr ⟨i.castSucc, hi⟩
    · exact Or.inr ⟨Fin.last n, le_of_not_ge hleft, hs.2⟩

/-- Appendix B. The certifying restriction may depend on the point. -/
def QualifiesAt (J : ℕ) {ι Γ : Type u} {R : Type*} [Fintype ι] {h : ℕ}
    (roots : List (Request ι Γ h)) (rows : R → BlockingRow ι) (p : Point ι) : Prop :=
  ∃ (U : Set ι) (finite : Fintype U), @CertifiesAt J ι Γ R _ h roots rows U finite p

/-- §2, “Which coordinates suffice?” An input point qualifies if one set
certifies it. The finite coordinate type lets every retained set be equipped
with a `Fintype` structure. -/
def Qualifies {ι Γ : Type u} {R : Type*} [Fintype ι]
    {h : ℕ} (roots : List (Request ι Γ h)) (rows : R → BlockingRow ι) (p : Point ι) : Prop :=
  QualifiesAt 2 roots rows p

/-- §3, “One inner piece per outer piece.” A passage with `n` affine pieces
has a continuous qualifying reading with at most `n` affine pieces, with
the same endpoint readings. Each outer piece must satisfy the expansion
identity and have a qualifying midpoint reading. Its certificate may
change between pieces. -/
theorem exists_qualifying_chord_path {allowance : ℕ} {ι Γ : Type u} {R A : Type*} {n h : ℕ}
    [Fintype ι] [AddCommGroup A] [Module ℝ A]
    {roots : List (Request ι Γ h)} {rows : R → BlockingRow ι}
    (hn : 0 < n) (knot : Fin (n + 1) → ℝ) (hknot : StrictMono knot)
    (outer : Fin (n + 1) → A) (read : A → Point ι) {ε : ℝ} (hε : 0 < ε)
    (expansions : R → Set (A →ᵃ[ℝ] ℝ))
    (hslack : ∀ (i : Fin n) r (s : ℝ), s ∈ Set.Icc 0 1 →
      IsLeast ((fun e : A →ᵃ[ℝ] ℝ => e (lineMap (outer i.castSucc) (outer i.succ) s)) ''
        expansions r)
        (ε * (rows r).slack (read (lineMap (outer i.castSucc) (outer i.succ) s))))
    (houter : ∀ (i : Fin n) r e, e ∈ expansions r →
      0 ≤ e (outer i.castSucc) ∧ 0 ≤ e (outer i.succ))
    (hmid : ∀ i : Fin n,
      QualifiesAt allowance roots rows (read (lineMap (outer i.castSucc) (outer i.succ) (1 / 2 : ℝ)))) :
    ∃ path : ℝ → Point ι,
      ContinuousOn path (Set.Icc (knot 0) (knot (Fin.last n))) ∧
      (∀ i, path (knot i) = read (outer i)) ∧
      (∀ (i : Fin n) s, s ∈ Set.Icc (knot i.castSucc) (knot i.succ) →
        path s = lineMap (read (outer i.castSucc)) (read (outer i.succ))
          ((s - knot i.castSucc) / (knot i.succ - knot i.castSucc))) ∧
      ∀ s ∈ Set.Icc (knot 0) (knot (Fin.last n)), QualifiesAt allowance roots rows (path s) := by
  obtain ⟨path, hcontinuous, hvertices, hpieces⟩ :=
    exists_polygonal_interpolation knot hknot (read ∘ outer)
  refine ⟨path, hcontinuous, hvertices, hpieces, fun s hs => ?_⟩
  have hadjacent : ∃ i : Fin n, s ∈ Set.Icc (knot i.castSucc) (knot i.succ) := by
    rcases knotInterval_cover knot hknot hs with hs₀ | H
    · let i : Fin n := ⟨0, hn⟩
      exact ⟨i, hs₀.ge, hs₀.le.trans (hknot.monotone (Fin.castSucc_le_succ i))⟩
    · exact H
  obtain ⟨i, hi⟩ := hadjacent
  have hgap : 0 < knot i.succ - knot i.castSucc :=
    sub_pos.mpr (hknot Fin.castSucc_lt_succ)
  have hratio : (s - knot i.castSucc) / (knot i.succ - knot i.castSucc) ∈ Set.Icc 0 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hi.1) hgap.le, ?_⟩
    rw [div_le_iff₀ hgap, one_mul]
    exact sub_le_sub_right hi.2 _
  obtain ⟨U, finiteU, hcertificate⟩ := hmid i
  let : Fintype U := finiteU
  rw [hpieces i s hi]
  exact ⟨U, finiteU, certifies_chord_of_least_slack U read hε expansions
    (hslack i) (houter i) hcertificate hratio⟩

end HirschJournal
