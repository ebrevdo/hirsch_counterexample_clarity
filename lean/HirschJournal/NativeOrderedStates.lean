module

public import HirschJournal.NativeOrderedGrid

/-!
# Numerical states on the ordered manuscript grid (§5)

The numerical parameters are chosen after the one-scale law. The window
markings are the only combinatorial premises. In particular, no tuple or
avoiding path is required as input.
-/

@[expose] public section
noncomputable section

namespace HirschJournal.NativeStates

/-- The numerical conclusions for one block, with labels and tests retained. -/
structure OrderedStates {n L r b T : ℕ} (Index : Type) [Fintype Index]
    (site : ℕ → Option (Fin L)) (code : SiteCode (Fin L) r (evaluationAlphabet r b)) where
  samples : ℕ → Finset (Label Index r (evaluationAlphabet r b) → ℝ)
  size : ∀ j ≤ n, (samples j).Nonempty ∧
    (samples j).card ≤ (T + 4) ^ Fintype.card (Label Index r (evaluationAlphabet r b))
  separatedValues : ∀ j ≤ n, ∀ state ∈ samples j, ∀ label, state label = 0 ∨ 1 ≤ state label
  localBundle : ∀ j ≤ n, ∀ localSite, site j = some localSite → ∀ state ∈ samples j,
    ∃ own : Index, (∀ p, state (code.label localSite own p) = 0) ∧
      ∀ foreignSite ≠ localSite, ∀ foreign : Index, ∀ test : Star r,
        MeetsBundle code foreignSite localSite foreign own test →
          ∃ p ∈ test.support, 1 ≤ state (code.label foreignSite foreign p)
  nonzeroAtSite : ∀ j ≤ n, ∀ localSite, site j = some localSite → ∀ state ∈ samples j,
    ∃ i, 1 ≤ state i
  convexMinima : ∀ c : Label Index r (evaluationAlphabet r b) → ℝ, (∀ i, 0 ≤ c i) →
    ∃ m : ℕ → ℝ,
      (∀ j ≤ n, (∃ state ∈ samples j, m j = dot c state) ∧
        ∀ state ∈ samples j, m j ≤ dot c state) ∧
      UniformGridConvex n m ∧
      ∀ p ≤ n, 0 < m p → ∃ a : ℝ, ∀ q ≤ n, q ≠ p → m p + a * ((q : ℝ) - p) < m q

/-- The single-grid result only needs a common finite experiment for
the windows on that grid. Its sample space can vary between grids
if the number of outcomes has a uniform bound. -/
theorem ordered_states_at_depth {r C q bits M depth n b : ℕ} {Ω : Type} [Fintype Ω]
    (hr : 2 ≤ r) (hq : 2 ≤ q) (hbits : 0 < bits)
    (fitsAddress : q ^ C ≤ 2 ^ bits) (depthPositive : 0 < depth)
    (cardBound : Fintype.card Ω ≤ depth) (fits : (q ^ C)^depth ≤ b^r)
    (law : FiniteLaw Ω) (grid : OrderedGrid ((q ^ C)^depth) n)
    (markings : ∀ a : Fin depth, ∀ id, WindowMarking
      ((grid.hierarchy (show 0 < q^C from Nat.pow_pos (by omega))).block a id)
      law ((q : ℝ)⁻¹ ^ 5) M) :
    Nonempty (OrderedStates (n := n) (T := depth*(M+1)) (EmittedIndex q depth bits)
      (grid.microSite (Nat.pow_pos (Nat.pow_pos (by omega)))) (digitCode (show 1 ≤ r by omega) fits)) := by
  have hc : 0 < q^C := Nat.pow_pos (by omega)
  obtain ⟨emit, avoiding⟩ :=
    grid.avoiding_indices hc law hq depthPositive cardBound fitsAddress hbits markings
  obtain ⟨samples, size, sep, localEvidence, nonzero, convex⟩ :=
    numerical_states_of_avoiding_indices hr fits avoiding
  exact ⟨⟨samples,size,sep,localEvidence,nonzero,convex⟩⟩

/-- For large enough multiscale depth, every ordered grid admits the numerical
state construction with the label budget `20V ≤ L^(4/r)`, given its one-scale
window markings. The lower bound on depth depends only on the finite law
and the already chosen numerical parameters. -/
theorem ordered_numerical_states {r C q bits M : ℕ} {Ω : Type} [Fintype Ω]
    (hr : 2 ≤ r) (hC : 8 * r ≤ C) (hq : 2 ≤ q) (hbits : 0 < bits)
    (fitsAddress : q ^ C ≤ 2 ^ bits) (shortAddress : 2 * bits ≤ q)
    (law : FiniteLaw Ω) :
    ∃ firstDepth : ℕ, ∀ depth ≥ firstDepth, ∀ {n : ℕ},
      ∀ (grid : OrderedGrid ((q ^ C) ^ depth) n),
      let hc : 0 < q ^ C := pow_pos (by omega) C
      (∀ a : Fin depth, ∀ id,
        WindowMarking ((grid.hierarchy hc).block a id) law ((q : ℝ)⁻¹ ^ 5) M) →
      let L := (q ^ C) ^ depth
      let b := ⌈(L : ℝ) ^ (1 / (r : ℝ))⌉₊
      let Index := EmittedIndex q depth bits
      ∃ fits : L ≤ b ^ r,
        ((20 * Fintype.card (Label Index r (evaluationAlphabet r b)) : ℕ) : ℝ) ≤
          (L : ℝ) ^ (4 / (r : ℝ)) ∧
        Nonempty (OrderedStates (n := n) (T := depth * (M + 1)) Index
          (grid.microSite (pow_pos hc depth)) (digitCode (show 1 ≤ r by omega) fits)) := by
  have hqpos : 0 < q := by omega
  have hCpos : 0 < C := by omega
  have hc : 0 < q ^ C := pow_pos hqpos C
  obtain ⟨threshold, hthreshold⟩ := eventual_label_budget hr hC
  refine ⟨max 1 (max (Fintype.card Ω) threshold), ?_⟩
  intro depth hdepth n grid
  dsimp only
  intro markings
  have hdpos : 0 < depth := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hdepth)
  have hcard : Fintype.card Ω ≤ depth := by omega
  have hlarge : threshold ≤ (q ^ C) ^ depth := by
    have hc2 : 2 ≤ q ^ C := calc
      2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ C := Nat.pow_le_pow_right hqpos hCpos
    have ht : threshold ≤ depth := by omega
    exact ht.trans (Nat.lt_pow_self hc2).le
  obtain ⟨fits, budget⟩ := hthreshold ((q ^ C) ^ depth) hlarge
  have hi := emitted_index_count_real hqpos hCpos (depth := depth) shortAddress
  obtain ⟨emit, avoiding⟩ := grid.avoiding_indices hc law hq hdpos hcard fitsAddress hbits markings
  obtain ⟨samples, size, sep, localEvidence, nonzero, convex⟩ :=
    numerical_states_of_avoiding_indices hr fits avoiding
  exact ⟨fits, budget (EmittedIndex q depth bits) hi, ⟨⟨samples, size, sep, localEvidence, nonzero, convex⟩⟩⟩

end HirschJournal.NativeStates
