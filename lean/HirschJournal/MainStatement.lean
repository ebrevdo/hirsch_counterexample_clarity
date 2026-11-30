import HirschJournal.CapFromStages

/-!
# The statement of Theorem 1.1 and its last implication (§§1, 2, 6)

The public proposition specifies ordinary geometric faces of a compact finite
convex hull. The last implication here uses the hard systems and their numerical
row reserve. The complete construction supplies them in the proof of
Theorem 1.1 in `HirschJournal.Counterexample`.
-/

noncomputable section

open Set

namespace HirschJournal

/-- §1, Theorem 1.1, at a fixed scale. The ambient space is the physical time
coordinate and finitely many transverse real coordinates. -/
def CounterexampleAt (k N : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (body : Set (Point I)),
    IsCompact body ∧ Convex ℝ body ∧ (body.extremePoints ℝ).Finite ∧
    convexHull ℝ (body.extremePoints ℝ) = body ∧
    (HirschNative.Halfspaces.geometricFacets body).Finite ∧
    (HirschNative.Halfspaces.geometricFacets body).ncard ≤ N^2 ∧
    ∃ first last : body.extremePoints ℝ,
      (HirschNative.edgeGraph body).Reachable first last ∧
      N^(k+1) ≤ (HirschNative.edgeGraph body).dist first last

/-- The quantifiers of the main theorem of the cleaned manuscript. -/
def ManuscriptTheorem : Prop := ∀ k : ℕ, 1 ≤ k → ∀ threshold : ℕ, ∃ N ≥ threshold, CounterexampleAt k N

/-- §§2 and 6. An actual system hard at N^k breaks per episode yields the
headline witness at scale N once its rows leave room for the three cap rows. -/
theorem counterexample_of_system {Γ : Type} {h k N : ℕ} (s : System Γ h)
    {ep : Fin N → Episode} (sep : Episode.Separated ep) (hard : s.Hard ep (N^k))
    (rowCount : Fintype.card s.Row + 3 ≤ N^2) : CounterexampleAt k N := by
  obtain ⟨roof,compact,vertices,hull,facets,first,last,_,_,distance⟩ :=
    System.capped_from_hard hard (fun {_ _} ne => (sep ne).imp LT.lt.le LT.lt.le)
  let capped := (slabSystem s.rows s.floors).capped roof
  refine ⟨s.Coord,s.coords,capped.body,compact,?_,vertices,hull,capped.finite_facets,facets.trans rowCount,
    first,last,capped.edge_reachable compact first last,?_⟩
  · rw [← hull]
    exact convex_convexHull ..
  · simpa only [pow_succ'] using distance

/-- §6, the last choice of scale. A common sequence of actual systems with
the recursively charged rows and crossings suffices for Theorem 1.1. -/
theorem manuscript_theorem_of_stages
    (stages : ∀ k : ℕ, 1 ≤ k → ∀ threshold : ℕ, ∃ (Q U : ℕ) (F : ℕ → ℕ),
      threshold ≤ Q^(k+2) ∧ 1 ≤ Q ∧
      F 0 ≤ U * (Q^(k+2)*Q) ∧
      (∀ a, F (a+1) + Q^(k+2)*Q ≤ (1+(k+2)*U*Q)*(F a+Q^(k+2)*Q)) ∧
      (U+1)*(1+(k+2)*U)^k < Q ∧
      ∃ (s : System (Fin 1) 0) (ep : Fin (Q^(k+2)) → Episode),
        Episode.Separated ep ∧ s.Hard ep ((Q^(k+2))^k) ∧ Fintype.card s.Row ≤ F k) :
    ManuscriptTheorem := by
  intro k positive threshold
  obtain ⟨Q,U,F,large,one,base,step,reserve,s,ep,sep,hard,count⟩ := stages k positive threshold
  exact ⟨Q^(k+2),large,counterexample_of_system s sep hard
    ((Nat.add_le_add_right count 3).trans (cappedRows_le_square one F base step reserve))⟩

end HirschJournal
