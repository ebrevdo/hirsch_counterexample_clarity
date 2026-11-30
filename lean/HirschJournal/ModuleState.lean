import HirschJournal.ModuleSignal
import HirschJournal.StateVertex
import HirschJournal.ProbeFaces

/-!
# The selected state from a small-coordinate slice

This is the finite-basis perturbation in §4.3. A vertex with small
coordinates fixed moves to a vertex of the zero slice, along the
same normal basis. The zero-slice vertex is an actual state.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace HirschJournal.Scheduler

private theorem basis_point_extreme {L R : Type} [Fintype L]
    (normal : R → (L → ℝ) →ₗ[ℝ] ℝ) (bounds : R → ℝ)
    (basis : FixedNormals.RowBasis normal)
    (feasible : ∀ r, 0 ≤ basis.slack r bounds) :
    basis.point bounds ∈ ({p : L → ℝ | ∀ r, bounds r ≤ normal r p}).extremePoints ℝ := by
  have hp : ∀ r, bounds r ≤ normal r (basis.point bounds) := by
    intro r
    have h := feasible r
    rw [basis.slack_apply] at h
    exact sub_nonneg.mp h
  refine ⟨hp, ?_⟩
  intro first hf last hl h
  obtain ⟨a,b,ha,hb,hab,hpoint⟩ := h
  apply basis.property.injective
  funext r
  change normal r.val first = normal r.val (basis.point bounds)
  rw [basis.point_eq]
  have hvalue : a * normal r.val first + b * normal r.val last = bounds r.val := by
    have he := congrArg (normal r.val) hpoint
    simpa only [map_add, map_smul, smul_eq_mul, basis.point_eq] using he
  have hF : 0 ≤ a * (normal r.val first - bounds r.val) :=
    mul_nonneg ha.le (sub_nonneg.mpr (hf r.val))
  have hL : 0 ≤ b * (normal r.val last - bounds r.val) :=
    mul_nonneg hb.le (sub_nonneg.mpr (hl r.val))
  have hbal := congrArg (fun t : ℝ => t * bounds r.val) hab
  have hzero : a * (normal r.val first - bounds r.val) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left ha.ne')

namespace SignalSlice

variable {L : Type} [Fintype L]

abbrev Test (states : Set (L → ℝ)) := (Signal.testBody states).extremePoints ℝ

abbrev Row (states : Set (L → ℝ)) (fixed : Set L) := L ⊕ Test states ⊕ (fixed × Bool)

def normal (states : Set (L → ℝ)) (fixed : Set L) :
    Row states fixed → (L → ℝ) →ₗ[ℝ] ℝ
  | .inl i => LinearMap.proj i
  | .inr (.inl c) => Signal.price c.val
  | .inr (.inr (i, false)) => LinearMap.proj i.val
  | .inr (.inr (i, true)) => -LinearMap.proj i.val

def bounds (states : Set (L → ℝ)) (fixed : Set L) (value : fixed → ℝ) :
    Row states fixed → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (i, false)) => value i
  | .inr (.inr (i, true)) => -value i

def system (states : Set (L → ℝ)) (fixed : Set L) (value : fixed → ℝ) :
    HirschNative.Halfspaces (L → ℝ) (Row states fixed) :=
  ⟨normal states fixed, bounds states fixed value⟩

private theorem normalized_nonnegative_eq (q : L → ℝ) (h : 0 ≤ q) :
    ModuleData.normalizedSignal 1 q = q := by
  have hm : Signal.mass 1 q = 1 := by
    simp [Signal.mass, Signal.negativePart, fun i => max_eq_right (neg_nonpos.mpr (h i))]
  funext i
  simpa [ModuleData.normalizedSignal, Signal.positivePart, hm] using h i

/-- The required fixed-coordinate slice is the displayed finite system. -/
theorem body_eq {states : Set (L → ℝ)} (finite : states.Finite) (nonempty : states.Nonempty)
    (entries : ∀ s ∈ states, ∀ i, s i = 0 ∨ 1 ≤ s i)
    (fixed : Set L) (value : fixed → ℝ) :
    (system states fixed value).body =
      {q ∈ Signal.upperHull states | ∀ i : fixed, q i.val = value i} := by
  ext q
  constructor
  · intro h
    have hnonneg : 0 ≤ q := fun i => h (.inl i)
    have htest : ∀ c ∈ (Signal.testBody states).extremePoints ℝ, 1 ≤ Signal.price c q :=
      fun c hc => h (.inr (.inl ⟨c,hc⟩))
    have he := (Signal.signal_vertices_iff finite nonempty entries 1 zero_lt_one q).mp htest
    change ModuleData.normalizedSignal 1 q ∈ Signal.upperHull states at he
    rw [normalized_nonnegative_eq q hnonneg] at he
    refine ⟨he, fun i => le_antisymm ?_ (h (.inr (.inr (i, false))))⟩
    have hr : -value i ≤ -q i.val := h (.inr (.inr (i, true)))
    linarith
  · rintro ⟨hq, hfix⟩ r
    have hnonneg : 0 ≤ q := by
      obtain ⟨s,hs,r,hr,rfl⟩ := Set.mem_add.mp hq
      have hn : states ⊆ Ici 0 := by
        intro s hs i
        rcases entries s hs i with h | h
        · exact h.ge
        · exact zero_le_one.trans h
      exact add_nonneg (convexHull_min hn (convex_Ici _) hs) hr
    have hq' : ModuleData.normalizedSignal 1 q ∈ Signal.upperHull states := by
      rw [normalized_nonnegative_eq q hnonneg]
      exact hq
    have ht := (Signal.signal_vertices_iff finite nonempty entries 1 zero_lt_one q).mpr hq'
    rcases r with i | c | ⟨i, side⟩
    · exact hnonneg i
    · exact ht c.val c.property
    · cases side
      · exact (hfix i).ge
      · change -value i ≤ -q i.val
        rw [hfix i]

/-- §4.3, replacing small fixed values by zero. The radius is uniform
over all bases for this slice family. -/
theorem nearby_vertex_gives_state {states : Set (L → ℝ)}
    (finite : states.Finite) (nonempty : states.Nonempty)
    (entries : ∀ s ∈ states, ∀ i, s i = 0 ∨ 1 ≤ s i)
    (fixed : Set L) {tolerance : ℝ} (htolerance : 0 < tolerance) :
    ∃ radius > 0, ∀ q : L → ℝ,
      (∀ i : fixed, |q i.val| < radius) →
      q ∈ ({p ∈ Signal.upperHull states | ∀ i : fixed, p i.val = q i.val}).extremePoints ℝ →
      ∃ s ∈ states, (∀ i : fixed, s i.val = 0) ∧ ∀ i, |q i - s i| < tolerance := by
  classical
  let : Fintype (Test states) := (Signal.finite_signal_rows finite).fintype
  let : Fintype fixed := Fintype.ofFinite fixed
  let n := normal states fixed
  let b₀ := bounds states fixed 0
  have hstable := FixedNormals.stable_near_all_bases n b₀
  have hclose : ∀ᶠ b' in 𝓝 b₀, ∀ basis : FixedNormals.RowBasis n, ∀ i,
      |basis.point b' i - basis.point b₀ i| < tolerance := by
    apply Filter.eventually_all.mpr
    intro basis
    apply Filter.eventually_all.mpr
    intro i
    have hcont : Continuous (fun b => basis.point b i) :=
      (continuous_apply i).comp basis.point.continuous_of_finiteDimensional
    have he := hcont.continuousAt.eventually (Metric.ball_mem_nhds (basis.point b₀ i) htolerance)
    exact he.mono fun b' h => by simpa [Metric.mem_ball, Real.dist_eq] using h
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp (hstable.and hclose)
  refine ⟨radius, hradius, fun q hqClose hqVertex => ?_⟩
  let value (i : fixed) := q i.val
  let bq := bounds states fixed value
  have hm : bq ∈ Metric.ball b₀ radius := by
    rw [Metric.mem_ball, dist_pi_lt_iff hradius]
    intro row
    rcases row with i | c | ⟨i, side⟩
    · simpa [bq, b₀, bounds] using hradius
    · simpa [bq, b₀, bounds] using hradius
    · cases side <;> simpa [bq, b₀, bounds, Real.dist_eq, value] using hqClose i
  have hq : q ∈ (system states fixed value).body.extremePoints ℝ := by
    rwa [body_eq finite nonempty entries]
  let keep : Set (Row states fixed) := {r | n r q = bq r}
  have hfloors : ∀ i, ∃ (r : Row states fixed) (w : ℝ), 0 < w ∧ n r = w • LinearMap.proj i := by
    intro i
    exact ⟨.inl i, 1, zero_lt_one, by simp [n, normal]⟩
  obtain ⟨basis, hb, hk⟩ := FixedNormals.feasible_basis_of_individual_floors
    n bq keep hq.1 (fun _ hr => hr) hfloors
  have hqe : basis.point bq = q := by
    have h := (system states fixed value).direction_mem_span (isExtreme_singleton.mpr hq)
      (mem_singleton q) (d := basis.point bq - q) (fun r hr => by
        change n r (basis.point bq - q) = 0
        have hrow := hk r hr
        rw [basis.slack_apply] at hrow
        rw [map_sub, sub_eq_zero.mp hrow, show n r q = bq r from hr, sub_self])
    simpa [sub_eq_zero] using h
  obtain ⟨stable, close⟩ := hball hm
  have hb₀ := (stable basis hb).1
  have hvertex₀ : basis.point b₀ ∈ (system states fixed 0).body.extremePoints ℝ :=
    basis_point_extreme n b₀ basis hb₀
  rw [body_eq finite nonempty entries] at hvertex₀
  have hnonnegative : states ⊆ Ici 0 := by
    intro s hs i
    rcases entries s hs i with h | h
    · exact h.ge
    · exact zero_le_one.trans h
  obtain ⟨hs, hz⟩ := Signal.zeroSlice_vertex_is_state hnonnegative (fixed := fixed) (by
    convert hvertex₀ using 3
    simp)
  exact ⟨basis.point b₀, hs, fun i => hz _ i.property, fun i => hqe ▸ close basis i⟩

/-- The radius can be chosen before the small labels are known. -/
theorem uniform_nearby_vertex_gives_state {states : Set (L → ℝ)}
    (finite : states.Finite) (nonempty : states.Nonempty)
    (entries : ∀ s ∈ states, ∀ i, s i = 0 ∨ 1 ≤ s i)
    {tolerance : ℝ} (htolerance : 0 < tolerance) :
    ∃ radius > 0, ∀ (fixed : Set L) (q : L → ℝ),
      (∀ i : fixed, |q i.val| < radius) →
      q ∈ ({p ∈ Signal.upperHull states | ∀ i : fixed, p i.val = q i.val}).extremePoints ℝ →
      ∃ s ∈ states, (∀ i : fixed, s i.val = 0) ∧ ∀ i, |q i - s i| < tolerance := by
  classical
  choose radius hpos hstate using fun fixed : Set L =>
    nearby_vertex_gives_state finite nonempty entries fixed htolerance
  obtain ⟨fixed₀, _, hmin⟩ := Set.exists_min_image Set.univ radius
    (Set.toFinite _) Set.univ_nonempty
  exact ⟨radius fixed₀, hpos _, fun fixed q hq =>
    hstate fixed q (fun i => (hq i).trans_le (hmin fixed (mem_univ _)))⟩

end SignalSlice

namespace ModuleData

variable {L C D K T S B : Type} [Fintype L] (data : ModuleData L C D K T S B)

/-- §4.3, the state selected by the normalized signal vanishes exactly
on the labels where a probed F pair is tight. -/
theorem state_matches_label_gap {states : Set (L → ℝ)}
    (finite : states.Finite) (nonempty : states.Nonempty)
    (entries : ∀ s ∈ states, ∀ i, s i = 0 ∨ 1 ≤ s i)
    (A g : ℝ) (hA : 0 < A) (hg : 0 ≤ g) :
    ∃ radius > 0, ∀ (data : ModuleData L C D K T S B)
      (U : Set (Coord L C D)) (point : Space L C D),
      data.signalLevel = A → data.baseline = g →
      (∀ i, 0 ≤ W i point) → 0 ≤ data.mu → data.mu / A < radius →
      (∀ i, data.Small U point i → data.z point i ≤ data.mu) →
      (∀ i, ¬data.Small U point i → 1 < data.z point i) →
      (let q := normalizedSignal A (data.z point)
       q ∈ ({p ∈ Signal.upperHull states |
         ∀ i, data.Small U point i → p i = q i}).extremePoints ℝ) →
      ∃ s ∈ states, ∀ i, s i = 0 ↔ data.Small U point i := by
  classical
  let upper := A + (Fintype.card L : ℝ) * g
  have hupper : 0 < upper := by unfold upper; positivity
  have htol : 0 < 1 / upper := one_div_pos.mpr hupper
  obtain ⟨radius, hradius, hstate⟩ :=
    SignalSlice.uniform_nearby_vertex_gives_state finite nonempty entries htol
  refine ⟨radius, hradius, fun data U point _ hbase hw hμ hμradius hsmall hlarge hvertex => ?_⟩
  let z := data.z point
  let q := normalizedSignal A z
  let mass := Signal.mass A z
  let fixed : Set L := {i | data.Small U point i}
  have hmass : A ≤ mass := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => le_max_right (-z i) 0)
  have hmass₀ : 0 < mass := hA.trans_le hmass
  have hmassU : mass ≤ upper := by
    unfold mass Signal.mass upper
    apply add_le_add_right
    calc
      ∑ i, Signal.negativePart z i ≤ ∑ _i : L, g := by
        apply Finset.sum_le_sum
        intro i _
        apply max_le _ hg
        change -(W i point - data.baseline) ≤ g
        linarith [hw i]
      _ = _ := by simp
  have hfix (i : fixed) : |q i.val| < radius := by
    have hnonneg : 0 ≤ q i.val := div_nonneg (le_max_right _ _) hmass₀.le
    rw [abs_of_nonneg hnonneg]
    apply lt_of_le_of_lt _ hμradius
    apply div_le_div_of_nonneg_right _ hmass₀.le |>.trans
      (div_le_div_of_nonneg_left hμ hA hmass)
    exact max_le (hsmall _ i.property) hμ
  have hV : q ∈ ({p ∈ Signal.upperHull states |
      ∀ i : fixed, p i.val = q i.val}).extremePoints ℝ := by
    convert hvertex using 3
    simp [fixed, q, z]
  obtain ⟨s, hs, hsfix, hclose⟩ := hstate fixed q hfix hV
  refine ⟨s, hs, fun i => ⟨fun hzero => ?_, fun hi => hsfix ⟨i, hi⟩⟩⟩
  by_contra hnot
  have hz := hlarge i hnot
  have hlo : 1 / upper < q i := by
    calc
      1 / upper ≤ 1 / mass := div_le_div_of_nonneg_left zero_le_one hmass₀ hmassU
      _ < Signal.positivePart z i / mass :=
        div_lt_div_of_pos_right (hz.trans_le (le_max_left _ _)) hmass₀
  have hcl := hclose i
  rw [hzero, sub_zero] at hcl
  exact (not_lt_of_ge (hlo.trans_le (le_abs_self _)).le) hcl

end ModuleData

end HirschJournal.Scheduler
