import HirschJournal.Cap
import HirschJournal.DiagonalSizes
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# The statements of Appendix B and the implication from B.1 to B.2

Both statements use geometric facets and genuine vertices, with a step across
a common face of the indicated dimension. The final theorem proves the
diagonal deduction of the manuscript, conditional on its prescribed-size
theorem B.1.
-/

noncomputable section

open Filter Set HirschNative

namespace HirschJournal.PrescribedSizes

/-- Appendix B. A full-dimensional simple rational polytope with an objective
whose range on the polytope is exactly the closed unit interval. -/
structure SimpleRationalPolytope where
  dim : ℕ
  body : Set (Fin dim → ℝ)
  compact : IsCompact body
  vertices : (body.extremePoints ℝ).Finite
  hull : convexHull ℝ (body.extremePoints ℝ) = body
  full : Module.finrank ℝ (vectorSpan ℝ body) = dim
  facets : (Halfspaces.geometricFacets body).Finite
  simple : ∀ v ∈ body.extremePoints ℝ, {F ∈ Halfspaces.geometricFacets body | v ∈ F}.ncard = dim
  rational : ∀ v ∈ body.extremePoints ℝ, ∀ i, ∃ q : ℚ, (q : ℝ) = v i
  edge_reachable : ∀ u v : body.extremePoints ℝ, (edgeGraph body).Reachable u v
  objective : (Fin dim → ℝ) →ₗ[ℝ] ℝ
  range_eq : objective '' body = Icc 0 1

/-- Appendix B. Distinct vertices joined by one move in an at most
`s`-dimensional face. This applies before and after perturbation. -/
def faceMoves {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (body : Set X) (s : ℕ) : SimpleGraph (body.extremePoints ℝ) where
  Adj u v := u ≠ v ∧ ∃ F, Convex ℝ F ∧ IsExtreme ℝ body F ∧
    Module.finrank ℝ (vectorSpan ℝ F) ≤ s ∧ u.val ∈ F ∧ v.val ∈ F
  symm := by
    constructor
    rintro u v ⟨ne, F, convex, face, dim, hu, hv⟩
    exact ⟨ne.symm, F, convex, face, dim, hv, hu⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

namespace SimpleRationalPolytope

variable (P : SimpleRationalPolytope)

/-- Appendix B. The face moves of the prescribed rational polytope. -/
def moves (s : ℕ) : SimpleGraph (P.body.extremePoints ℝ) := faceMoves P.body s

theorem moves_mono {s j : ℕ} (le : s ≤ j) : P.moves s ≤ P.moves j := by
  rintro u v ⟨ne, F, convex, face, dim, hu, hv⟩
  exact ⟨ne, F, convex, face, dim.trans le, hu, hv⟩

/-- Absolute difference of the objective at the endpoints of a walk. -/
def gap (u v : P.body.extremePoints ℝ) : ℝ := |P.objective u.val - P.objective v.val|

/-- The fixed-gap lower bound used in Corollary B.2. -/
def costsAtLeast (s : ℕ) (gap cost : ℝ) : Prop :=
  ∀ u v, gap ≤ P.gap u v → ∀ w : (P.moves s).Walk u v, cost ≤ w.length

end SimpleRationalPolytope

/-- Theorem B.1, including the objective gap and growing face dimension. -/
def PrescribedSizeTheorem : Prop :=
  ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∃ threshold : ℕ, ∀ d E : ℕ,
    threshold ≤ min d E → 0 < d → 0 < E → ∃ P : SimpleRationalPolytope,
      P.dim = d ∧ (Halfspaces.geometricFacets P.body).ncard = d+E ∧
      ∀ u v, 8 * Real.sqrt ((min d E : ℕ):ℝ) / E ≤ P.gap u v →
        ∀ w : (P.moves ⌊((min d E : ℕ):ℝ)^δ⌋₊).Walk u v,
          (E:ℝ)*((min d E : ℕ):ℝ)^t * P.gap u v ≤ w.length

/-- Corollary B.2 stated using every positive power as an upper bound for
dimension and every positive power as a lower bound for the number of moves. -/
def PrescribedFacetCorollary : Prop :=
  ∀ s : ℕ → ℕ, (∀ n, 0 < s n) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (s n:ℝ) ≤ (n:ℝ)^ε) →
    ∃ P : ℕ → SimpleRationalPolytope,
      (∀ᶠ n in atTop, (Halfspaces.geometricFacets (P n).body).ncard = n) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ((P n).dim:ℝ) ≤ (n:ℝ)^ε) ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop,
        (P n).costsAtLeast (s n) ((n:ℝ)^(-α)) ((n:ℝ)^c)

/-- Corollary B.2 follows from Theorem B.1. For fixed `b` the choice
`t = 2*b²` gives a lower bound of `n^b`. Diagonal selection chooses a single
family for the prescribed function `s`, uniformly in each later gap exponent. -/
theorem prescribed_facets_of_prescribed_sizes (sizes : PrescribedSizeTheorem) :
    PrescribedFacetCorollary := by
  intro s _ hs
  let good (n b : ℕ) (P : SimpleRationalPolytope) :=
    (Halfspaces.geometricFacets P.body).ncard = n ∧
    (P.dim:ℝ) ≤ (n:ℝ)^(1/(b:ℝ)) ∧
    P.costsAtLeast (s n) ((n:ℝ)^(-1+1/(b:ℝ))) (n^b : ℕ)
  have fixed (b : ℕ) (hb : 2 ≤ b) : ∀ᶠ n : ℕ in atTop, ∃ P, good n b P := by
    let t : ℕ := 2*b^2
    have positive : 0 < t := Nat.mul_pos (by decide) (pow_pos (by omega) _)
    obtain ⟨δ,hδ,K,existsP⟩ := sizes t (by exact_mod_cast positive)
    filter_upwards [fixed_index_bounds b hb hδ s hs (max K 1)] with n hn
    let d := ⌊(n:ℝ)^(1/(b:ℝ))⌋₊
    let E := n-d
    let g := (n:ℝ)^(-1+1/(b:ℝ))
    obtain ⟨beyond,hdE,facets,dim,sle,threshold,pay,cost⟩ := hn
    have mn : min d E = d := min_eq_left hdE
    have dp : 0 < d := (le_max_right ..).trans beyond
    obtain ⟨P,hd,hf,hwalk⟩ := existsP d E (by rw [mn]; exact (le_max_left ..).trans beyond)
      dp (dp.trans_le hdE)
    refine ⟨P,hf.trans facets,hd ▸ dim,?_⟩
    intro u v gap w
    rw [mn] at hwalk
    have walk := hwalk u v (threshold.trans gap) (w.mapLe (P.moves_mono sle))
    rw [SimpleGraph.Walk.length_mapLe, Real.rpow_natCast] at walk
    have one : 1 ≤ (E:ℝ)*P.gap u v := pay.trans (mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg E))
    have base : ((n^b:ℕ):ℝ) ≤ (d:ℝ)^t := by exact_mod_cast cost
    calc
      ((n^b:ℕ):ℝ) ≤ (d:ℝ)^t := base
      _ ≤ (E:ℝ)*(d:ℝ)^t*P.gap u v := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          mul_le_mul_of_nonneg_left one (show 0 ≤ (d:ℝ)^t by positivity)
      _ ≤ _ := walk
  obtain ⟨_,⟨w₀,_⟩⟩ := (fixed 2 le_rfl).exists
  let _ : Nonempty SimpleRationalPolytope := ⟨w₀⟩
  obtain ⟨b,P,grow,chosen⟩ := diagonal_witness good fixed
  refine ⟨P, chosen.mono (fun _ h => h.2.1), ?_, ?_⟩
  · intro ε he
    filter_upwards [chosen,diagonal_exponents grow he (show (0:ℝ) < 1 by norm_num) 0] with n pick bound
    exact pick.2.2.1.trans bound.1
  · intro α _ ha c _
    filter_upwards [chosen,diagonal_exponents grow zero_lt_one ha ⌈c⌉₊,eventually_ge_atTop 1]
      with n pick bound hn
    intro u v hgap w
    have cost := pick.2.2.2 u v (bound.2.1.trans hgap) w
    have round : (n:ℝ)^c ≤ (n:ℝ)^(⌈c⌉₊:ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (Nat.le_ceil c)
    exact round.trans ((show (n:ℝ)^⌈c⌉₊ ≤ (n^(b n):ℕ) by exact_mod_cast bound.2.2).trans cost)

end HirschJournal.PrescribedSizes
