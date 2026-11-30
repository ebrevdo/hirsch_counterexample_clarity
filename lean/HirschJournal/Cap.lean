import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Capping a transverse system on the unit slab

The time bounds and one sum bound are the only added inequalities. Faces and
vertices below are defined geometrically in the original capped body.
-/

noncomputable section

open Set Filter Module
open scoped Topology

namespace HirschNative

abbrev Point (Coord : Type) := ℝ × (Coord → ℝ)

structure Halfspaces (Space Row : Type) [AddCommGroup Space] [Module ℝ Space] where
  normal : Row → Space →ₗ[ℝ] ℝ
  bound : Row → ℝ

namespace Halfspaces

variable {Space Row : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [FiniteDimensional ℝ Space] (system : Halfspaces Space Row)

def body : Set Space := {p | ∀ row, system.bound row ≤ system.normal row p}

omit [FiniteDimensional ℝ Space] in
theorem convex_body : Convex ℝ system.body := by
  intro x hx y hy a b ha hb hab row
  have h := add_le_add (mul_le_mul_of_nonneg_left (hx row) ha) (mul_le_mul_of_nonneg_left (hy row) hb)
  change system.bound row ≤ system.normal row (a • x + b • y)
  simpa only [map_add, map_smul, smul_eq_mul, ← add_mul a b, hab, one_mul] using h

theorem closed_body : IsClosed system.body := by
  have hbody : system.body = ⋂ row, {p | system.bound row ≤ system.normal row p} := by ext; simp [body]
  rw [hbody]
  exact isClosed_iInter fun row => isClosed_le continuous_const (system.normal row).continuous_of_finiteDimensional

variable [Finite Row]

omit [FiniteDimensional ℝ Space] in
/-- A direction annihilating the tight rows can be taken a small distance in
both signs. Finiteness makes the slack margin simultaneous over the other rows. -/
theorem along_line {p d : Space} (hp : p ∈ system.body)
    (hd : ∀ row, system.normal row p = system.bound row → system.normal row d = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, p + t • d ∈ system.body := by
  apply eventually_all.mpr
  intro row
  by_cases hrow : system.normal row p = system.bound row
  · exact Eventually.of_forall fun t => by simp [map_add, map_smul, hrow, hd row hrow]
  · have hstrict : system.bound row < system.normal row p := lt_of_le_of_ne (hp row) (Ne.symm hrow)
    have hcont : Continuous (fun t : ℝ => system.normal row p + t * system.normal row d) := by fun_prop
    have hev := (hcont.tendsto 0).eventually (eventually_gt_nhds
      (show system.bound row < system.normal row p + 0 * system.normal row d by simpa using hstrict))
    filter_upwards [hev] with t ht
    simpa only [map_add, map_smul, smul_eq_mul] using ht.le

omit [FiniteDimensional ℝ Space] in
/-- A two-sided feasible direction at a point of a face lies parallel to the face. -/
theorem direction_mem_span {face : Set Space} (hf : IsExtreme ℝ system.body face)
    {p d : Space} (hp : p ∈ face)
    (hd : ∀ row, system.normal row p = system.bound row → system.normal row d = 0) :
    d ∈ vectorSpan ℝ face := by
  have hnear := system.along_line (hf.subset hp) hd
  have hnegative : ∀ᶠ t : ℝ in 𝓝 0, p + (-t) • d ∈ system.body := by
    apply (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by simpa using continuous_neg.tendsto (0 : ℝ)).eventually hnear
  have hpositive : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0 := eventually_mem_nhdsWithin
  obtain ⟨t, ht, hplus, hminus⟩ :=
    (hpositive.and ((hnear.and hnegative).filter_mono nhdsWithin_le_nhds)).exists
  have hmid : p ∈ openSegment ℝ (p + t • d) (p + (-t) • d) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have hface := hf.left_mem_of_mem_openSegment hplus hminus hp hmid
  have hdir : t • d ∈ vectorSpan ℝ face := by
    convert vsub_mem_vectorSpan ℝ hface hp using 1
    simp only [vsub_eq_sub, add_sub_cancel_left]
  change 0 < t at ht
  have h := (vectorSpan ℝ face).smul_mem t⁻¹ hdir
  simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt ht)] using h

end Halfspaces

structure Transverse (Coord Row : Type) where
  normal : Row → (Coord → ℝ) →ₗ[ℝ] ℝ
  slope : Row → ℝ
  offset : Row → ℝ
  positive : ∀ row, 0 < normal row 1
  coordinateFloor : ∀ c, ∃ row, ∃ weight : ℝ, 0 < weight ∧ normal row = weight • LinearMap.proj c

namespace Transverse

variable {Coord Row : Type} [Fintype Coord] (system : Transverse Coord Row)

def feasible (p : Point Coord) : Prop :=
  ∀ row, system.slope row * p.1 + system.offset row ≤ system.normal row p.2

def transverseDirections (p : Point Coord) : Submodule ℝ (Coord → ℝ) :=
  ⨅ row : {row // system.normal row p.2 = system.slope row * p.1 + system.offset row},
    (system.normal row).ker

def qualifies (p : Point Coord) : Prop :=
  system.feasible p ∧ finrank ℝ (system.transverseDirections p) ≤ 2

def total : (Coord → ℝ) →ₗ[ℝ] ℝ := ∑ c, LinearMap.proj c

@[simp] theorem total_apply (v : Coord → ℝ) : total v = ∑ c, v c := by simp [total, LinearMap.sum_apply]

inductive Wall where
  | low | high | roof
  deriving DecidableEq

instance : Fintype Wall where
  elems := {.low, .high, .roof}
  complete wall := by cases wall <;> simp

def capped (roof : ℝ) : Halfspaces (Point Coord) (Row ⊕ Wall) where
  normal
    | .inl row => (system.normal row).comp (LinearMap.snd ℝ ℝ (Coord → ℝ)) -
        system.slope row • LinearMap.fst ℝ ℝ (Coord → ℝ)
    | .inr .low => LinearMap.fst ℝ ℝ (Coord → ℝ)
    | .inr .high => -LinearMap.fst ℝ ℝ (Coord → ℝ)
    | .inr .roof => -(total.comp (LinearMap.snd ℝ ℝ (Coord → ℝ)))
  bound
    | .inl row => system.offset row
    | .inr .low => 0
    | .inr .high => -1
    | .inr .roof => -roof

theorem mem_capped {roof : ℝ} {p : Point Coord} :
    p ∈ (system.capped roof).body ↔ system.feasible p ∧ p.1 ∈ Icc 0 1 ∧ total p.2 ≤ roof := by
  constructor
  · intro hp
    refine ⟨fun row => ?_, ⟨hp (.inr .low), ?_⟩, ?_⟩
    · have h := hp (.inl row)
      change system.offset row ≤ system.normal row p.2 - system.slope row * p.1 at h
      linarith
    · exact neg_le_neg_iff.mp (hp (.inr .high))
    · exact neg_le_neg_iff.mp (hp (.inr .roof))
  · rintro ⟨hrows, htime, hsum⟩ (row | wall)
    · change system.offset row ≤ system.normal row p.2 - system.slope row * p.1
      linarith [hrows row]
    · cases wall
      · exact htime.1
      · exact neg_le_neg htime.2
      · exact neg_le_neg hsum

/-- The coordinate floors and the sum cap give a compact box containing the slab. -/
theorem compact_capped (roof : ℝ) : IsCompact (system.capped roof).body := by
  classical
  choose row weight hweight hrow using system.coordinateFloor
  let lower (c : Coord) := (system.offset (row c) - |system.slope (row c)|) / weight c
  let upper (c : Coord) := roof - (∑ i, lower i) + lower c
  refine (isCompact_Icc (a := (0, lower)) (b := (1, upper))).of_isClosed_subset
    (system.capped roof).closed_body ?_
  intro p hp
  obtain ⟨hrows, htime, hsum⟩ := system.mem_capped.mp hp
  have hlo (c : Coord) : lower c ≤ p.2 c := by
    apply (div_le_iff₀ (hweight c)).mpr
    have hr := hrows (row c)
    rw [hrow c, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at hr
    have ht : |system.slope (row c) * p.1| ≤ |system.slope (row c)| := by
      rw [abs_mul, abs_of_nonneg htime.1]
      exact mul_le_of_le_one_right (abs_nonneg _) htime.2
    linarith [neg_abs_le (system.slope (row c) * p.1)]
  refine ⟨⟨htime.1, hlo⟩, ⟨htime.2, fun c => ?_⟩⟩
  have hc := Finset.single_le_sum (f := fun i => p.2 i - lower i)
    (fun i _ => sub_nonneg.mpr (hlo i)) (Finset.mem_univ c)
  rw [Finset.sum_sub_distrib] at hc
  change p.2 c ≤ roof - _ + _
  rw [total_apply] at hsum
  linarith

variable [Finite Row]

/-- A constant transverse vector satisfies every original row strictly on
the entire slab, with its sum strictly below the chosen cap. -/
theorem exists_strict_slab : ∃ roof : ℝ, ∃ v : Coord → ℝ,
    (∀ t ∈ Icc (0:ℝ) 1, ∀ r, system.slope r*t + system.offset r < system.normal r v) ∧
      total v < roof := by
  obtain ⟨base, hbase⟩ := Finite.bddAbove_range fun row =>
    (system.offset row + |system.slope row|) / system.normal row 1
  let v : Coord → ℝ := (base + 1) • 1
  have hfeasible (t : ℝ) (ht : t ∈ Icc 0 1) :
      ∀ r, system.slope r*t + system.offset r < system.normal r v := by
    intro row
    have hrow := (div_le_iff₀ (system.positive row)).mp (hbase (mem_range_self row))
    have ht' : system.slope row * t ≤ |system.slope row| := by
      calc
        _ ≤ |system.slope row| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.1
        _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) ht.2
    change system.slope row * t + system.offset row < system.normal row v
    rw [show v = (base + 1) • 1 from rfl, map_smul, smul_eq_mul]
    linarith [system.positive row]
  exact ⟨total v + 1,v,hfeasible,lt_add_one _⟩

/-- The capped slab meets both time bounds. -/
theorem exists_capped_endpoints : ∃ roof : ℝ, ∃ v : Coord → ℝ,
    (0, v) ∈ (system.capped roof).body ∧ (1, v) ∈ (system.capped roof).body := by
  obtain ⟨roof,v,strict,below⟩ := system.exists_strict_slab
  have hcap (t : ℝ) (ht : t ∈ Icc 0 1) : (t, v) ∈ (system.capped roof).body :=
    system.mem_capped.mpr ⟨fun r => (strict t ht r).le, ht, below.le⟩
  exact ⟨roof, v, hcap 0 (by simp), hcap 1 (by simp)⟩

/-- §2, the sum cap. At a point of a face, the tight transverse directions
that also preserve the sum embed in the direction space of the face.
Dropping that one equation adds at most one dimension. -/
theorem transverse_finrank_le_face_add_one {roof : ℝ} {face : Set (Point Coord)}
    (hf : IsExtreme ℝ (system.capped roof).body face) {p : Point Coord} (hp : p ∈ face) :
    finrank ℝ (system.transverseDirections p) ≤ finrank ℝ (vectorSpan ℝ face) + 1 := by
  let directions := system.transverseDirections p
  let sumMap := (total (Coord := Coord)).domRestrict directions
  let embed := (LinearMap.inr ℝ ℝ (Coord → ℝ)).comp directions.subtype
  have hmaps : ∀ d ∈ sumMap.ker, embed d ∈ vectorSpan ℝ face := by
    intro d hd
    apply (system.capped roof).direction_mem_span hf hp
    intro row hr
    cases row with
    | inl row =>
      have ha : system.normal row p.2 = system.slope row * p.1 + system.offset row := by
        change system.normal row p.2 - system.slope row * p.1 = system.offset row at hr
        linarith
      have hm := (Submodule.mem_iInf (fun i : {r // system.normal r p.2 =
        system.slope r * p.1 + system.offset r} => (system.normal i.val).ker)).mp d.property ⟨row, ha⟩
      have hz : system.normal row d.val = 0 := LinearMap.mem_ker.mp hm
      change system.normal row d.val - system.slope row * 0 = 0
      simp [hz]
    | inr wall =>
      cases wall
      · rfl
      · exact neg_zero
      · exact neg_eq_zero.mpr (LinearMap.mem_ker.mp hd)
  have hinj : Function.Injective (embed.restrict hmaps) := by
    intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg (fun p => p.val.2) hab))
  have hker := LinearMap.finrank_le_finrank_of_injective hinj
  have hrange : finrank ℝ sumMap.range ≤ 1 := by simpa using sumMap.range.finrank_le
  have hrank := sumMap.finrank_range_add_finrank_ker
  change finrank ℝ directions ≤ finrank ℝ (vectorSpan ℝ face) + 1
  omega

/-- §2. Every point on an edge of the capped polytope qualifies with
the two free transverse directions used by the crossing induction. -/
theorem qualifies_on_face {roof : ℝ} {face : Set (Point Coord)}
    (hf : IsExtreme ℝ (system.capped roof).body face) (hdim : finrank ℝ (vectorSpan ℝ face) ≤ 1)
    {p : Point Coord} (hp : p ∈ face) : system.qualifies p :=
  ⟨(system.mem_capped.mp (hf.subset hp)).1,
    (system.transverse_finrank_le_face_add_one hf hp).trans (Nat.add_le_add_right hdim 1)⟩

end Transverse

section Geometry

variable {Space : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [FiniteDimensional ℝ Space]

/-- The ordinary geometric edge graph. Vertices are extreme points and
adjacency means belonging to a common one-dimensional face. -/
def edgeGraph (body : Set Space) : SimpleGraph ↥(body.extremePoints ℝ) where
  Adj x y := x ≠ y ∧ ∃ face, Convex ℝ face ∧ IsExtreme ℝ body face ∧
    finrank ℝ (vectorSpan ℝ face) = 1 ∧ x.val ∈ face ∧ y.val ∈ face
  symm := ⟨fun _ _ ⟨hne, face, hc, hf, hdim, hx, hy⟩ => ⟨hne.symm, face, hc, hf, hdim, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem exists_maximizing_vertex {body : Set Space} (hc : IsCompact body)
    (hne : body.Nonempty) (obj : Space →ₗ[ℝ] ℝ) :
    ∃ vertex : ↥(body.extremePoints ℝ), ∀ point ∈ body, obj point ≤ obj vertex.val := by
  let f := obj.toContinuousLinearMap
  let maxFace := f.toExposed body
  have hex : IsExposed ℝ body maxFace := ContinuousLinearMap.toExposed.isExposed
  obtain ⟨p, hp, hmax⟩ := hc.exists_isMaxOn hne f.continuous.continuousOn
  have hnonempty : maxFace.Nonempty := ⟨p, hp, isMaxOn_iff.mp hmax⟩
  obtain ⟨v, hv⟩ := (hex.isCompact hc).extremePoints_nonempty hnonempty
  exact ⟨⟨v, hex.isExtreme.extremePoints_subset_extremePoints hv⟩, hv.1.2⟩

end Geometry

namespace Halfspaces

variable {Space Row : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [FiniteDimensional ℝ Space] [Finite Row] (system : Halfspaces Space Row)

abbrev Tight (p : Space) := {row : Row | system.normal row p = system.bound row}

omit [FiniteDimensional ℝ Space] in
private theorem vertex_direction_zero {p d : Space} (hp : p ∈ system.body.extremePoints ℝ)
    (hd : ∀ row : system.Tight p, system.normal row.val d = 0) : d = 0 := by
  have he : IsExtreme ℝ system.body {p} := isExtreme_singleton.mpr hp
  simpa using system.direction_mem_span he (mem_singleton p) fun row h => hd ⟨row, h⟩

omit [FiniteDimensional ℝ Space] in
private theorem feasible_step {p d : Space} (hp : p ∈ system.body)
    (hd : ∀ row : system.Tight p, 0 ≤ system.normal row.val d) :
    ∃ t : ℝ, 0 < t ∧ p + t • d ∈ system.body := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioi 0 := eventually_mem_nhdsWithin
  have hfeasible : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), p + t • d ∈ system.body := by
    apply eventually_all.mpr
    intro row
    by_cases ht : system.normal row p = system.bound row
    · filter_upwards [hpos] with t h
      change 0 < t at h
      rw [map_add, map_smul, smul_eq_mul, ht]
      exact le_add_of_nonneg_right (mul_nonneg h.le (hd ⟨row, ht⟩))
    · have hstrict := lt_of_le_of_ne (hp row) (Ne.symm ht)
      have hcont : Continuous (fun t : ℝ => system.normal row p + t * system.normal row d) := by fun_prop
      have hev := (hcont.tendsto 0).eventually (eventually_gt_nhds
        (show system.bound row < system.normal row p + 0 * system.normal row d by simpa using hstrict))
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with t ht
      simpa only [map_add, map_smul, smul_eq_mul] using ht.le
  obtain ⟨t, ht, hbody⟩ := (hpos.and hfeasible).exists
  exact ⟨t, ht, hbody⟩

/-- §2 and Appendix B. An intersection of tight row hyperplanes is the exposed face obtained by
minimizing the sum of the corresponding row normals. -/
theorem equalities_exposed {rows : Set Row} {p : Space} (hp : p ∈ system.body)
    (hrows : ∀ row ∈ rows, system.normal row p = system.bound row) :
    IsExposed ℝ system.body {q ∈ system.body | ∀ row ∈ rows, system.normal row q = system.bound row} := by
  classical
  let : Fintype rows := Fintype.ofFinite _
  let score : Space →ₗ[ℝ] ℝ := ∑ row : rows, system.normal row.val
  refine fun _ => ⟨(-score).toContinuousLinearMap, ?_⟩
  ext q
  constructor
  · rintro ⟨hq, heq⟩
    refine ⟨hq, fun z hz => ?_⟩
    change -(score z) ≤ -(score q)
    apply neg_le_neg
    simp only [score, LinearMap.sum_apply]
    exact Finset.sum_le_sum (fun row _ => (heq row.val row.property).trans_le (hz row.val))
  · rintro ⟨hq, hmax⟩
    have hscore := hmax p hp
    change -(score p) ≤ -(score q) at hscore
    have hle : ∀ row : rows, system.normal row.val p ≤ system.normal row.val q :=
      fun row => (hrows row.val row.property).trans_le (hq row.val)
    have heq : score p = score q := le_antisymm
      (by simp only [score, LinearMap.sum_apply]; exact Finset.sum_le_sum (fun row _ => hle row))
      (neg_le_neg_iff.mp hscore)
    simp only [score, LinearMap.sum_apply] at heq
    have hterms := (Finset.sum_eq_sum_iff_of_le (fun row _ => hle row)).mp heq
    exact ⟨hq, fun row hr => (hterms ⟨row, hr⟩ (Finset.mem_univ _)).symm.trans (hrows row hr)⟩

omit [FiniteDimensional ℝ Space] in
/-- §2 and Appendix B. The directions parallel to a set on one level of a
linear form lie in the kernel of that form. -/
theorem linear_constant_on_span (f : Space →ₗ[ℝ] ℝ) {s : Set Space} {b : ℝ}
    (h : ∀ p ∈ s, f p = b) : vectorSpan ℝ s ≤ f.ker := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro v ⟨p, hp, q, hq, rfl⟩
  change f (p - q) = 0
  rw [map_sub, h p hp, h q hq, sub_self]

private theorem row_sum_zero_iff {ι : Type} [Fintype ι] {v : ι → ℝ} (h : ∀ i, 0 ≤ v i) :
    ∑ i, v i = 0 ↔ ∀ i, v i = 0 := by
  simpa using (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := v) (fun i _ => h i))

/-- From a vertex that does not maximize an objective, there is an improving
edge, even when the vertex has more tight rows than the dimension. The proof
uses a compact normalized section of its cone of feasible directions. -/
theorem exists_improving_edge (hc : IsCompact system.body) (score : Space →ₗ[ℝ] ℝ)
    (start : ↥(system.body.extremePoints ℝ)) {target : Space} (htarget : target ∈ system.body)
    (hbetter : score start.val < score target) :
    ∃ finish, (edgeGraph system.body).Adj start finish ∧ score start.val < score finish.val := by
  classical
  let A := system.Tight start.val
  let : Fintype A := Fintype.ofFinite _
  let eval : Space →ₗ[ℝ] (A → ℝ) := LinearMap.pi (fun row : A => system.normal row.val)
  let mass : Space →ₗ[ℝ] ℝ := ∑ row : A, system.normal row.val
  have heval (u : Space) (row : A) : eval u row = system.normal row.val u := rfl
  have hmass (u : Space) : mass u = ∑ row : A, eval u row := by
    simp only [mass, LinearMap.sum_apply, heval]
  have heval_inj : Function.Injective eval := by
    intro u v he
    apply sub_eq_zero.mp
    apply system.vertex_direction_zero start.property
    intro row
    have heq := congrFun he row
    simpa [map_sub, heval] using sub_eq_zero.mpr heq
  let big : Space := target - start.val
  have hbig (i : A) : 0 ≤ eval big i := by
    change 0 ≤ system.normal i.val (target - start.val)
    rw [map_sub, i.property]
    exact sub_nonneg.mpr (htarget i.val)
  have hbig_score : 0 < score big := by simpa [big, map_sub] using sub_pos.mpr hbetter
  have hmass_pos : 0 < mass big := by
    rw [hmass]
    apply lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => hbig i))
    intro he
    have hzero := (row_sum_zero_iff hbig).mp he.symm
    have heq : big = 0 := heval_inj (by ext i; simpa using hzero i)
    exact hbig_score.ne' (by simp [heq])
  let normalized : Halfspaces Space (A ⊕ Bool) :=
    ⟨fun row => match row with
      | .inl i => system.normal i.val
      | .inr false => mass
      | .inr true => -mass,
     fun row => match row with
      | .inl _ => 0
      | .inr false => 1
      | .inr true => -1⟩
  have hnorm (u : Space) : u ∈ normalized.body ↔ 0 ≤ eval u ∧ mass u = 1 := by
    constructor
    · intro h
      refine ⟨fun i => h (.inl i), le_antisymm ?_ (h (.inr false))⟩
      exact neg_le_neg_iff.mp (h (.inr true))
    · rintro ⟨h, hsum⟩ (i | side)
      · exact h i
      · cases side
        · exact hsum.ge
        · exact neg_le_neg hsum.le
  let simplex : Set (A → ℝ) := {b | 0 ≤ b ∧ ∑ r, b r = 1}
  have hs_eq : normalized.body = eval ⁻¹' simplex := by
    ext u
    simp [simplex, hnorm, hmass]
  have hs_compact : IsCompact simplex := by
    apply (isCompact_Icc (a := (0 : A → ℝ)) (b := 1)).of_isClosed_subset
    · exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
    · rintro b ⟨hb, hsum⟩
      refine ⟨hb, fun i => ?_⟩
      have h := Finset.single_le_sum (fun j _ => show 0 ≤ b j from hb j) (Finset.mem_univ i)
      exact h.trans_eq hsum
  have hncompact : IsCompact normalized.body :=
    hs_eq.symm ▸ (eval.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot_of_injective heval_inj)).isCompact_preimage hs_compact
  let u := (mass big)⁻¹ • big
  have hu : u ∈ normalized.body := (hnorm u).mpr
    ⟨fun i => by simp [u, mul_nonneg (inv_nonneg.mpr hmass_pos.le) (hbig i)],
     by simp [u, hmass_pos.ne']⟩
  have hu_score : 0 < score u := by
    simpa [u] using mul_pos (inv_pos.mpr hmass_pos) hbig_score
  obtain ⟨direction, hmax⟩ := exists_maximizing_vertex hncompact ⟨u, hu⟩ score
  have hpositive : 0 < score direction.val := hu_score.trans_le (hmax u hu)
  obtain ⟨t, ht, hstep⟩ := system.feasible_step start.property.1
    (fun row => (hnorm direction.val).mp direction.property.1 |>.1 row)
  let keep : Set Row := {row | system.normal row start.val = system.bound row ∧ system.normal row direction.val = 0}
  let face := {q ∈ system.body | ∀ row ∈ keep, system.normal row q = system.bound row}
  have hex : IsExposed ℝ system.body face := system.equalities_exposed start.property.1 (fun _ row => row.1)
  have hstart : start.val ∈ face := ⟨start.property.1, fun _ row => row.1⟩
  have hpoint : start.val + t • direction.val ∈ face := by
    refine ⟨hstep, fun row hrow => ?_⟩
    simp [map_add, map_smul, hrow.1, hrow.2]
  have hstrict : score start.val < score (start.val + t • direction.val) := by
    simpa [map_add, map_smul] using lt_add_of_pos_right (score start.val) (mul_pos ht hpositive)
  have hdim_up : finrank ℝ (vectorSpan ℝ face) ≤ 1 := by
    let restricted := mass.domRestrict (vectorSpan ℝ face)
    have hker : restricted.ker = ⊥ := by
      apply LinearMap.ker_eq_bot_of_injective
      intro a b he
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply normalized.vertex_direction_zero direction.property
      intro row
      obtain ⟨idx, htight⟩ := row
      cases idx with
      | inl j =>
        change system.normal j.val direction.val = 0 at htight
        have := linear_constant_on_span (system.normal j.val) (b := system.bound j.val)
          (s := face) (fun q hq => hq.2 j.val ⟨j.property, htight⟩)
        exact LinearMap.mem_ker.mp (this (Submodule.sub_mem _ a.property b.property))
      | inr side =>
        have hzero : mass (a.val - b.val) = 0 := by
          change mass a.val = mass b.val at he
          rw [map_sub, he, sub_self]
        cases side
        · exact hzero
        · exact neg_eq_zero.mpr hzero
    have he := restricted.finrank_range_add_finrank_ker
    rw [hker, finrank_bot, add_zero] at he
    rw [← he]
    simpa using restricted.range.finrank_le
  have hdim_pos : 0 < finrank ℝ (vectorSpan ℝ face) := by
    by_contra! h
    have hin : (start.val + t • direction.val) - start.val ∈ vectorSpan ℝ face :=
      vsub_mem_vectorSpan ℝ hpoint hstart
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h), Submodule.mem_bot] at hin
    exact hstrict.ne (congrArg score (sub_eq_zero.mp hin).symm)
  obtain ⟨finish, hfinish⟩ := exists_maximizing_vertex (hex.isCompact hc) ⟨_, hstart⟩ score
  let later : ↥(system.body.extremePoints ℝ) := ⟨finish.val, hex.isExtreme.extremePoints_subset_extremePoints finish.property⟩
  have himprove : score start.val < score later.val := hstrict.trans_le (hfinish _ hpoint)
  refine ⟨later, ⟨fun h => himprove.ne (congrArg (fun p => score p.val) h), face,
    hex.convex system.convex_body, hex.isExtreme, by omega, hstart, finish.property.1⟩, himprove⟩

omit [FiniteDimensional ℝ Space] in
private theorem same_tight_rows {first last : ↥(system.body.extremePoints ℝ)}
    (h : ∀ row : system.Tight last.val, system.normal row.val first.val = system.bound row.val) : first = last := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply system.vertex_direction_zero last.property
  intro row
  rw [map_sub, h row, row.property, sub_self]

omit [FiniteDimensional ℝ Space] in
private theorem finite_vertex_type : Finite ↥(system.body.extremePoints ℝ) := by
  let encode (v : ↥(system.body.extremePoints ℝ)) : Set Row :=
    {row | system.normal row v.val = system.bound row}
  apply Finite.of_injective encode
  intro first last he
  apply system.same_tight_rows
  intro row
  change row.val ∈ encode first
  rw [he]
  exact row.property

/-- The ordinary edge graph of a compact finite intersection of halfspaces
has a walk between every pair of vertices. -/
theorem edge_reachable (hc : IsCompact system.body) (first last : ↥(system.body.extremePoints ℝ)) :
    (edgeGraph system.body).Reachable first last := by
  classical
  let : Finite ↥(system.body.extremePoints ℝ) := system.finite_vertex_type
  let : Fintype (system.Tight last.val) := Fintype.ofFinite _
  let obj : Space →ₗ[ℝ] ℝ := -(∑ row : system.Tight last.val, system.normal row.val)
  have hunique (v : ↥(system.body.extremePoints ℝ)) (unequal : v ≠ last) : obj v.val < obj last.val := by
    have hle (row : system.Tight last.val) : system.normal row.val last.val ≤ system.normal row.val v.val :=
      row.property.trans_le (v.property.1 row.val)
    have hsum : (∑ row : system.Tight last.val, system.normal row.val last.val) ≤
        ∑ row : system.Tight last.val, system.normal row.val v.val :=
      Finset.sum_le_sum fun row _ => hle row
    have hstrict := lt_of_le_of_ne hsum (fun he => unequal (system.same_tight_rows (fun row =>
      ((Finset.sum_eq_sum_iff_of_le (fun row _ => hle row)).mp he row (Finset.mem_univ _)).symm.trans row.property)))
    simpa only [obj, LinearMap.neg_apply, LinearMap.sum_apply, neg_lt_neg_iff] using hstrict
  let reachable := {v | (edgeGraph system.body).Reachable first v}
  obtain ⟨best, hbest, hmax⟩ := exists_max_image reachable (fun v => obj v.val) (Set.toFinite reachable)
    ⟨first, SimpleGraph.Reachable.refl first⟩
  suffices best = last from this ▸ hbest
  by_contra hne
  obtain ⟨next, hedge, hgreater⟩ := system.exists_improving_edge hc obj best last.property.1 (hunique best hne)
  exact hgreater.not_ge (hmax next (hbest.trans hedge.reachable))

/-- Facets are the nonempty convex extreme faces of codimension one. -/
def geometricFacets (body : Set Space) : Set (Set Space) :=
  {face | face.Nonempty ∧ Convex ℝ face ∧ IsExtreme ℝ body face ∧
    finrank ℝ (vectorSpan ℝ face) + 1 = finrank ℝ (vectorSpan ℝ body)}

omit [FiniteDimensional ℝ Space] in
/-- §2 and Appendix B. In a nonempty convex subset of the body, there is a
point whose tight rows are precisely the rows tight throughout the subset. -/
theorem point_with_common_tight_rows {face : Set Space} (hne : face.Nonempty)
    (hcv : Convex ℝ face) (hf : face ⊆ system.body) :
    ∃ p ∈ face, ∀ row : system.Tight p, ∀ q ∈ face, system.normal row.val q = system.bound row.val := by
  classical
  let : Fintype Row := Fintype.ofFinite _
  obtain ⟨p₀, hp₀⟩ := hne
  have hselect (row : Row) : ∃ q ∈ face,
      (∃ x ∈ face, system.bound row < system.normal row x) → system.bound row < system.normal row q := by
    by_cases h : ∃ x ∈ face, system.bound row < system.normal row x
    · obtain ⟨x, hx, hx'⟩ := h
      exact ⟨x, hx, fun _ => hx'⟩
    · exact ⟨p₀, hp₀, fun he => (h he).elim⟩
  choose chosen hchosen hstrict using hselect
  let sample : Option Row → Space := fun index => index.elim p₀ chosen
  have hsample (index : Option Row) : sample index ∈ face := by
    cases index
    · exact hp₀
    · exact hchosen _
  let w : ℝ := (Fintype.card (Option Row) : ℝ)⁻¹
  have hw : 0 < w := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hone : (∑ _ : Option Row, w) = 1 := by
    have hpos : 0 < (Fintype.card (Option Row) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w] using mul_inv_cancel₀ hpos.ne'
  let avg := ∑ i : Option Row, w • sample i
  have havg : avg ∈ face := hcv.sum_mem (fun _ _ => hw.le) hone (fun i _ => hsample i)
  refine ⟨avg, havg, fun row q hq => ?_⟩
  let slack (i : Option Row) := w * (system.normal row.val (sample i) - system.bound row.val)
  have hslack_nonneg (i : Option Row) : 0 ≤ slack i :=
    mul_nonneg hw.le (sub_nonneg.mpr (hf (hsample i) row.val))
  have hzero : ∑ i, slack i = 0 := by
    calc
      ∑ i, slack i = (∑ i : Option Row, w * system.normal row.val (sample i)) -
          (∑ _ : Option Row, w) * system.bound row.val := by
        simp only [slack, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = system.normal row.val avg - system.bound row.val := by
        rw [hone, one_mul]
        simp [avg, map_sum, map_smul]
      _ = 0 := sub_eq_zero.mpr row.property
  by_contra hneq
  have hslack : 0 < slack (some row.val) := mul_pos hw (sub_pos.mpr (hstrict row.val
    ⟨q, hq, lt_of_le_of_ne (hf hq row.val) (Ne.symm hneq)⟩))
  exact hslack.ne' ((row_sum_zero_iff hslack_nonneg).mp hzero (some row.val))

/-- A finite inequality description contains a defining row for every facet. -/
theorem facet_is_row_hyperplane {face : Set Space} (hf : face ∈ geometricFacets system.body) :
    ∃ row, face = {p ∈ system.body | system.normal row p = system.bound row} := by
  classical
  obtain ⟨hne, hcv, hextreme, hdim⟩ := hf
  obtain ⟨p, hp, hcommon⟩ := system.point_with_common_tight_rows hne hcv hextreme.subset
  have hcut : ∃ row : system.Tight p, ∃ q ∈ system.body, system.normal row.val q ≠ system.bound row.val := by
    by_contra! hall
    have hspan : vectorSpan ℝ system.body ≤ vectorSpan ℝ face := by
      rw [vectorSpan_def ℝ system.body, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      apply system.direction_mem_span hextreme hp
      intro r hr
      change system.normal r (x - y) = 0
      rw [map_sub, hall ⟨r, hr⟩ x hx, hall ⟨r, hr⟩ y hy, sub_self]
    have h := Submodule.finrank_mono hspan
    omega
  obtain ⟨row, q, hq, hstrict⟩ := hcut
  let wall := {x ∈ system.body | system.normal row.val x = system.bound row.val}
  have hsub : face ⊆ wall := fun x hx => ⟨hextreme.subset hx, hcommon row x hx⟩
  have hwallspan : vectorSpan ℝ wall < vectorSpan ℝ system.body := by
    apply lt_of_le_of_ne (vectorSpan_mono ℝ fun x (hx : x ∈ wall) => hx.1)
    intro he
    have hdiff : q - p ∈ vectorSpan ℝ wall := he.symm ▸ vsub_mem_vectorSpan ℝ hq (hextreme.subset hp)
    have hz := LinearMap.mem_ker.mp (linear_constant_on_span (system.normal row.val)
      (s := wall) (fun x hx => hx.2) hdiff)
    rw [map_sub, row.property] at hz
    exact hstrict (sub_eq_zero.mp hz)
  have hsame : vectorSpan ℝ face = vectorSpan ℝ wall := by
    apply Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ hsub)
    have hlt := Submodule.finrank_lt_finrank_of_lt hwallspan
    omega
  refine ⟨row.val, hsub.antisymm ?_⟩
  intro x hx
  have hparallel : p - x ∈ vectorSpan ℝ face := by
    rw [hsame]
    exact vsub_mem_vectorSpan ℝ (hsub hp) hx
  have hdir (r : system.Tight p) : system.normal r.val (p - x) = 0 := LinearMap.mem_ker.mp
    (linear_constant_on_span (system.normal r.val) (hcommon r) hparallel)
  obtain ⟨t, ht, hy⟩ := system.feasible_step (hextreme.subset hp) (fun r => (hdir r).ge)
  have htden : 0 < 1 + t := by linarith
  have heq : t / (1 + t) + 1 / (1 + t) = 1 := by
    field_simp
    ring
  have hsegment : p ∈ openSegment ℝ x (p + t • (p - x)) := by
    refine ⟨t / (1 + t), 1 / (1 + t), div_pos ht htden, div_pos one_pos htden, heq, ?_⟩
    match_scalars <;> field_simp
    ring
  exact hextreme.left_mem_of_mem_openSegment hx.1 hy hp hsegment

private theorem facets_subset_walls :
    geometricFacets system.body ⊆ range (fun row : Row => {p ∈ system.body | system.normal row p = system.bound row}) := by
  intro face member
  obtain ⟨row,eq⟩ := system.facet_is_row_hyperplane member
  exact ⟨row,eq.symm⟩

/-- §2. Each geometric facet is cut out by an actual row, so the set of facets is finite. -/
theorem finite_facets : (geometricFacets system.body).Finite :=
  (Set.finite_range _).subset system.facets_subset_walls

/-- Redundancies and repeated rows can only lower the geometric facet count. -/
theorem facet_count_le [Fintype Row] : (geometricFacets system.body).ncard ≤ Fintype.card Row := by
  let wall (row : Row) := {p ∈ system.body | system.normal row p = system.bound row}
  have hsub : geometricFacets system.body ⊆ wall '' (Set.univ : Set Row) := by
    simpa only [image_univ] using system.facets_subset_walls
  exact (Set.ncard_le_ncard hsub).trans (by simpa using Set.ncard_image_le (s := Set.univ) (f := wall))

omit [FiniteDimensional ℝ Space] in
/-- A compact finite intersection of halfspaces is the convex hull
of finitely many vertices. -/
theorem finite_vertex_hull (hc : IsCompact system.body) :
    (system.body.extremePoints ℝ).Finite ∧ convexHull ℝ (system.body.extremePoints ℝ) = system.body := by
  let : Finite ↥(system.body.extremePoints ℝ) := system.finite_vertex_type
  have hv : (system.body.extremePoints ℝ).Finite := Set.toFinite _
  have hh := closure_convexHull_extremePoints hc system.convex_body
  exact ⟨hv, (hv.isClosed_convexHull ℝ).closure_eq ▸ hh⟩

end Halfspaces

namespace Transverse

variable {Coord Row : Type} [Fintype Coord] [Finite Row] (system : Transverse Coord Row)

omit [Finite Row] in
/-- Endpoint slices of a given capped body each contain an actual vertex. -/
theorem exists_end_vertices_at {roof : ℝ} {vector : Coord → ℝ}
    (hlow : (0,vector) ∈ (system.capped roof).body)
    (hhigh : (1,vector) ∈ (system.capped roof).body) :
    ∃ first last : ↥((system.capped roof).body.extremePoints ℝ), first.val.1 = 0 ∧ last.val.1 = 1 := by
  let x : Point Coord →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (Coord → ℝ)
  have hc := system.compact_capped roof
  have hne : (system.capped roof).body.Nonempty := ⟨(0, vector), hlow⟩
  obtain ⟨first, hfirst⟩ := exists_maximizing_vertex hc hne (-x)
  obtain ⟨last, hlast⟩ := exists_maximizing_vertex hc hne x
  refine ⟨first, last, ?_, ?_⟩
  · have hnonneg := (system.mem_capped.mp first.property.1).2.1.1
    have hmin := hfirst (0, vector) hlow
    change -(0 : ℝ) ≤ -first.val.1 at hmin
    linarith
  · have hle := (system.mem_capped.mp last.property.1).2.1.2
    have hmax := hlast (1, vector) hhigh
    change (1 : ℝ) ≤ last.val.1 at hmax
    linarith

/-- There are vertices of the unperturbed capped body in both end faces. -/
theorem exists_end_vertices : ∃ roof : ℝ,
    ∃ first last : ↥((system.capped roof).body.extremePoints ℝ), first.val.1 = 0 ∧ last.val.1 = 1 := by
  obtain ⟨roof,vector,hlow,hhigh⟩ := system.exists_capped_endpoints
  exact ⟨roof,system.exists_end_vertices_at hlow hhigh⟩

/-- The all-episode construction supplies this bound for every piecewise
affine path through the unit slab whose pieces qualify. -/
def CrossingLowerBound (cost : ℕ) : Prop :=
  ∀ (len : ℕ) (points : Fin (len + 1) → Point Coord),
    (points 0).1 = 0 → (points (Fin.last len)).1 = 1 →
    (∀ idx : Fin len, segment ℝ (points idx.castSucc) (points idx.succ) ⊆
      {p | system.qualifies p ∧ p.1 ∈ Icc 0 1}) →
    cost ≤ len

/-- Realize each edge of a walk by its line segment. Every point of every
segment, including its endpoints, qualifies for the transverse crossing bound. -/
theorem walk_length_ge {cost : ℕ} (hcross : system.CrossingLowerBound cost) {roof : ℝ}
    {first last : ↥((system.capped roof).body.extremePoints ℝ)}
    (hfirst : first.val.1 = 0) (hlast : last.val.1 = 1)
    (walk : (edgeGraph (system.capped roof).body).Walk first last) : cost ≤ walk.length := by
  let points (idx : Fin (walk.length + 1)) := (walk.getVert idx.val).val
  apply hcross walk.length points
  · simpa [points] using hfirst
  · simpa [points] using hlast
  intro i point hpoint
  obtain ⟨_, face, convex, extreme, hdim, hleft, hright⟩ := walk.adj_getVert_succ i.isLt
  have hface := convex.segment_subset hleft hright hpoint
  exact ⟨system.qualifies_on_face extreme hdim.le hface,
    (system.mem_capped.mp (extreme.subset hface)).2.1⟩

/-- The shortest edge walk in the original capped polytope inherits the same
lower bound. -/
theorem edge_distance_ge {cost : ℕ} (hcross : system.CrossingLowerBound cost) {roof : ℝ}
    {first last : ↥((system.capped roof).body.extremePoints ℝ)}
    (hfirst : first.val.1 = 0) (hlast : last.val.1 = 1) :
    cost ≤ (edgeGraph (system.capped roof).body).dist first last := by
  have hreachable := (system.capped roof).edge_reachable (system.compact_capped roof) first last
  obtain ⟨walk, hlength⟩ := hreachable.exists_walk_length_eq_dist
  rw [← hlength]
  exact system.walk_length_ge hcross hfirst hlast walk

/-- The exact slab cap of §2. The resulting polytope is presented by a finite
convex hull, has the claimed facet bound, and retains the all-episode crossing
bound in ordinary edge distance. -/
theorem exact_slab_cap [Fintype Row] {cost : ℕ} (hcross : system.CrossingLowerBound cost) :
    ∃ roof : ℝ, let body := (system.capped roof).body
      IsCompact body ∧ (body.extremePoints ℝ).Finite ∧ convexHull ℝ (body.extremePoints ℝ) = body ∧
      (Halfspaces.geometricFacets body).ncard ≤ Fintype.card Row + 3 ∧
      ∃ first last : ↥(body.extremePoints ℝ),
        first.val.1 = 0 ∧ last.val.1 = 1 ∧ cost ≤ (edgeGraph body).dist first last := by
  obtain ⟨roof, first, last, hfirst, hlast⟩ := system.exists_end_vertices
  have hcompact := system.compact_capped roof
  have hull := (system.capped roof).finite_vertex_hull hcompact
  have hfacets := (system.capped roof).facet_count_le
  have hcard : Fintype.card Wall = 3 := by decide
  refine ⟨roof, hcompact, hull.1, hull.2, ?_, first, last, hfirst, hlast, ?_⟩
  · simpa only [Fintype.card_sum, hcard] using hfacets
  · exact system.edge_distance_ge hcross hfirst hlast

end Transverse
end HirschNative
