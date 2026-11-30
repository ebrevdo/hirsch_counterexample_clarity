import HirschJournal.SizeTheorem
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Objective endpoints and the logarithmic formulation of Appendix B

An objective gap of one occurs at vertices. For large prescribed dimensions
and facet excesses this gap meets the threshold in Theorem B.1. The last
consequence of Corollary B.2 concerns the diameter of the ordinary edge graph.
-/

namespace HirschJournal.PrescribedSizes

open Filter HirschNative
open scoped Topology

/-- Theorem B.1, its two-exponent consequence. Opposite objective ends give
a pair at the stated cost on the same simple rational polytope. -/
theorem opposite_end_cost {α β : ℝ}
    (hα : 0 < α) (_hβ : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ threshold : ℕ, ∀ d E : ℕ, threshold ≤ min d E →
      ∃ P : SimpleRationalPolytope, P.dim = d ∧
        (Halfspaces.geometricFacets P.body).ncard = d+E ∧
        ∃ u v : P.body.extremePoints ℝ, P.objective u.val = 0 ∧ P.objective v.val = 1 ∧
          ∀ w : (P.moves ⌊((min d E : ℕ):ℝ)^δ⌋₊).Walk u v,
            (E:ℝ)*min ((E:ℝ)^α) ((d:ℝ)^β) ≤ w.length := by
  let t := max α β
  obtain ⟨δ,hδ,threshold,choose⟩ := prescribed_size_polytopes t (hα.trans_le (le_max_left ..))
  refine ⟨δ, hδ, max threshold 64, ?_⟩
  intro d E h
  let v := min d E
  have large : 64 ≤ v := (le_max_right ..).trans h
  have dpos : 0 < d := (show 0 < v by omega).trans_le (min_le_left ..)
  have Epos : 0 < E := (show 0 < v by omega).trans_le (min_le_right ..)
  obtain ⟨P,dim,facets,hard⟩ := choose d E ((le_max_left ..).trans h) dpos Epos
  obtain ⟨a,b,zero,one⟩ := P.end_vertices
  have gap : P.gap a b = 1 := by simp [SimpleRationalPolytope.gap, zero, one]
  have sqrtLarge : (8:ℝ) ≤ Real.sqrt v := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast large)
  have sqrtBudget : 8*Real.sqrt v ≤ (E:ℝ) := calc
    _ ≤ (Real.sqrt v)^2 := by nlinarith [Real.sqrt_nonneg (v:ℝ)]
    _ = v := Real.sq_sqrt (Nat.cast_nonneg v)
    _ ≤ E := by exact_mod_cast (min_le_right d E)
  have cut : 8*Real.sqrt v/E ≤ P.gap a b := by
    rw [gap, div_le_iff₀ (show (0:ℝ)<E by exact_mod_cast Epos), one_mul]
    exact sqrtBudget
  have hpower : min ((E:ℝ)^α) ((d:ℝ)^β) ≤ (v:ℝ)^t := by
    rcases le_total d E with hd | hE
    · rw [show v = d from min_eq_left hd]
      exact (min_le_right ..).trans (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast dpos) (le_max_right ..))
    · rw [show v = E from min_eq_right hE]
      exact (min_le_left ..).trans (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast Epos) (le_max_left ..))
  refine ⟨P, dim, facets, a, b, zero, one, ?_⟩
  intro w
  have earned := hard a b cut w
  rw [gap, mul_one] at earned
  exact (mul_le_mul_of_nonneg_left hpower (Nat.cast_nonneg E)).trans earned

private theorem ratio_le_iff {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) (a : ℝ) :
    Real.log x / Real.log n ≤ a ↔ x ≤ (n:ℝ)^a := by
  have one : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  rw [div_le_iff₀ (Real.log_pos one), ← Real.log_rpow (zero_lt_one.trans one),
    Real.log_le_log_iff hx (by positivity)]

private theorem le_ratio_iff {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) (a : ℝ) :
    a ≤ Real.log x / Real.log n ↔ (n:ℝ)^a ≤ x := by
  have one : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  rw [le_div_iff₀ (Real.log_pos one), ← Real.log_rpow (zero_lt_one.trans one),
    Real.log_le_log_iff (by positivity) hx]

/-- The logarithmic definition of subpolynomial growth used in Appendix B,
for sequences eventually at least one (in particular, positive integers). -/
theorem subpolynomial_iff {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 1 ≤ u n) :
    Tendsto (fun n : ℕ => Real.log (u n)/Real.log n) atTop (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, u n ≤ (n:ℝ)^ε := by
  constructor
  · intro h ε he
    filter_upwards [eventually_ge_atTop 2, hu, (tendsto_order.mp h).2 ε he] with n hn hp ratio
    exact (ratio_le_iff hn (zero_lt_one.trans_le hp) ε).mp ratio.le
  · intro bounds
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [eventually_ge_atTop 2, hu] with n hn hp
      exact ha.trans_le ((le_ratio_iff hn (zero_lt_one.trans_le hp) 0).mpr (by simpa using hp))
    · intro a ha
      filter_upwards [eventually_ge_atTop 2, hu, bounds (a/2) (half_pos ha)] with n hn hp h
      exact ((ratio_le_iff hn (zero_lt_one.trans_le hp) (a/2)).mpr h).trans_lt (half_lt_self ha)

/-- The logarithmic definition of superpolynomial growth used in Appendix B.
Changing finitely many terms, including at facet counts zero and one, has
no effect on either formulation. -/
theorem superpolynomial_iff {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 < u n) :
    Tendsto (fun n : ℕ => Real.log (u n)/Real.log n) atTop atTop ↔
      ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, (n:ℝ)^c ≤ u n := by
  constructor
  · intro h c _
    filter_upwards [eventually_ge_atTop 2, hu, h.eventually_ge_atTop c] with n hn hp h
    exact (le_ratio_iff hn hp c).mp h
  · intro bounds
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop 2, hu, bounds (max 1 a) (zero_lt_one.trans_le
      (le_max_left ..))] with n hn hp h
    exact (le_max_right ..).trans ((le_ratio_iff hn hp _).mpr h)

/-- A polytope whose objective occupies the whole unit interval has
positive dimension. This licenses the logarithm of its integer dimension. -/
theorem SimpleRationalPolytope.dimension_pos (P : SimpleRationalPolytope) : 0 < P.dim := by
  obtain ⟨u,v,hu,hv⟩ := P.end_vertices
  by_contra! h
  have eqv : u.val = v.val := funext fun i => False.elim (by have := i.isLt; omega)
  rw [eqv, hv] at hu
  norm_num at hu

/-- Corollary B.2 with the manuscript's logarithmic convention on the
prescribed move dimensions and on the dimensions of the resulting polytopes. -/
theorem prescribed_log_facet_family (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (slow : Tendsto (fun n : ℕ => Real.log (s n)/Real.log n) atTop (𝓝 0)) :
    ∃ P : ℕ → SimpleRationalPolytope,
      (∀ᶠ n in atTop, (Halfspaces.geometricFacets (P n).body).ncard = n) ∧
      Tendsto (fun n : ℕ => Real.log (P n).dim / Real.log n) atTop (𝓝 0) ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop,
        (P n).costsAtLeast (s n) ((n:ℝ)^(-α)) ((n:ℝ)^c) := by
  have spos : ∀ᶠ n in atTop, (1:ℝ) ≤ s n := Eventually.of_forall fun n => by exact_mod_cast hs n
  obtain ⟨P,facets,dimension,cost⟩ :=
    prescribed_facet_family s hs ((subpolynomial_iff spos).mp slow)
  have dpos : ∀ᶠ n in atTop, (1:ℝ) ≤ (P n).dim :=
    Eventually.of_forall fun n => by exact_mod_cast (P n).dimension_pos
  exact ⟨P, facets, (subpolynomial_iff dpos).mpr dimension, cost⟩

/-- The ordinary edge diameter claimed after Corollary B.2. The finite
connected edge graph has a shortest walk between the two endpoint vertices.
Thus its ordinary natural-valued diameter has the asserted logarithmic growth. -/
theorem prescribed_edge_diameter :
    ∃ P : ℕ → SimpleRationalPolytope,
      (∀ᶠ n in atTop, (Halfspaces.geometricFacets (P n).body).ncard = n) ∧
      Tendsto (fun n : ℕ => Real.log (P n).dim / Real.log n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => Real.log (edgeGraph (P n).body).diam / Real.log n) atTop atTop := by
  obtain ⟨P, facets, dimension, costs⟩ := prescribed_facet_family (fun _ => 1) (fun _ => zero_lt_one)
    (fun ε he => (eventually_ge_atTop 1).mono fun n hn =>
      by simpa using Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n:ℝ)) he.le)
  have dimPos : ∀ᶠ n in atTop, (1:ℝ) ≤ (P n).dim :=
    Eventually.of_forall fun n => by exact_mod_cast (P n).dimension_pos
  have diameter (c : ℝ) (hc : 0 < c) :
      ∀ᶠ n : ℕ in atTop, (n:ℝ)^c ≤ ((edgeGraph (P n).body).diam:ℝ) := by
    filter_upwards [eventually_ge_atTop 2, costs (1/2) (by norm_num) (by norm_num) c hc]
      with n hn hard
    obtain ⟨u,v,zero,one⟩ := (P n).end_vertices
    let G := edgeGraph (P n).body
    let : Finite ((P n).body.extremePoints ℝ) := (P n).vertices
    let : Nonempty ((P n).body.extremePoints ℝ) := ⟨u⟩
    have conn : G.Connected := G.connected_iff.mpr ⟨(P n).edge_reachable, inferInstance⟩
    have gap : (n:ℝ)^(-(1/2:ℝ)) ≤ (P n).gap u v := by
      rw [SimpleRationalPolytope.gap, zero, one]
      norm_num
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ n by omega))
        (by norm_num)
    have allWalks := hard u v gap
    rw [(P n).moves_one] at allWalks
    obtain ⟨w, length⟩ := (conn u v).exists_walk_length_eq_dist
    have shortest := allWalks w
    rw [length] at shortest
    have distLe : G.dist u v ≤ G.diam :=
      SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp conn)
    exact shortest.trans (by exact_mod_cast distLe)
  have diamPos : ∀ᶠ n in atTop, (0:ℝ) < (edgeGraph (P n).body).diam := by
    filter_upwards [eventually_ge_atTop 1, diameter 1 zero_lt_one] with n hn h
    exact (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) 1).trans_le h
  exact ⟨P, facets, (subpolynomial_iff dimPos).mpr dimension,
    (superpolynomial_iff diamPos).mpr diameter⟩

end HirschJournal.PrescribedSizes
