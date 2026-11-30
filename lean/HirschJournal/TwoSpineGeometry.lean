import HirschJournal.CutTransfers
import HirschJournal.TwoSpines

/-!
# Appendix A.3. Apply the ordered-pair estimate to actual charges

For a cut in one western child and size class, use the witness through
its selected west key. `Necessity.miss_transfer` redirects at that key,
and `Necessity.hit_transfer` redirects at a charge to the other cut.
`Walk.charge_rank` gives the strict topological increase used to delete
the earliest key in the second case.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.Marking.Board

variable {V : Type} [Fintype V] {slots : ℕ} {G : Board V slots}
  {area : Set ℕ} {live : V → Prop}

/-- The charged words of admissible west tests, with an explicit witness
for each charged word. -/
def traces (G : Board V slots) (area : Set ℕ) (live : V → Prop) (e : ℕ) (u : V) : Set (List V) :=
  {l | ∃ path, G.WestTest area e u path ∧ G.charges live path = l}

omit [Fintype V] in
theorem covers_traces {e : ℕ} {u : V} {B : Finset V} :
    G.covers area live e u B ↔ ∀ l ∈ G.traces area live e u, ∃ g ∈ l, g ∈ B := by
  constructor
  · rintro h _ ⟨path,hpath,rfl⟩
    exact h path hpath
  · intro h path hp
    exact h _ ⟨path,hp,rfl⟩

/-- Appendix A.3's bound for a single western child and size class, applied
to the charged words of its tests. -/
theorem western_group {start : V} {lo hi β base j K : ℕ}
    (childInside : Set.Ico lo hi ⊆ area) (family : Finset (Finset V))
    (westKey : Finset V → V) (weight : Finset V → ℝ)
    (nonnegative : ∀ B ∈ family, 0 ≤ weight B)
    (card : ∀ B ∈ family, B.card = j) (size : j ≤ K)
    (min : ∀ B ∈ family, G.minimalCut area live base (β + 3) start B)
    (within : ∀ B ∈ family, ∀ g ∈ B, G.site g ∈ area)
    (west : ∀ B ∈ family, westKey B ∈ B ∧ G.site (westKey B) ∈ Set.Ico lo hi)
    (westmost : ∀ B ∈ family, ∀ g ∈ B, G.shore false g → lo ≤ G.site g)
    (perKey childBound properBound : ℝ) (pnon : 0 ≤ perKey) (cnon : 0 ≤ childBound) (snon : 0 ≤ properBound)
    (key_mass : ∀ g, ∑ B ∈ family.filter (g ∈ ·), weight B ≤ perKey)
    (child_mass : ∀ g, G.site g ∈ Set.Ico lo hi → ∑ D ∈ family.filter (fun D =>
      G.covers (Set.Ico lo hi) live β g (D.filter fun k => G.site k ∈ Set.Ico lo hi)), weight D ≤ childBound)
    (proper_mass : ∀ y, G.site y ∈ area → ∑ B ∈ family.filter (fun B => ∃ z ∈ B,
      G.covers area live (β + 3) y (B.erase z)), weight B ≤ properBound) :
    ∑ B ∈ family, weight B ≤ K * perKey + 2 * childBound + 2 * K * properBound := by
  let witness (B : Finset V) (hB : B ∈ family) :=
    Classical.choice (necessity_exists (min B hB) (west B hB).1)
  let recorded (B : Finset V) : List V :=
    if hB : B ∈ family then (witness B hB).seen else []
  have recorded_eq (B : Finset V) (hB : B ∈ family) : recorded B = (witness B hB).seen :=
    dite_eq_left hB
  refine JournalAppendix.westernGroupWeight family weight G.rank (G.traces area live (β + 3))
      recorded westKey {v | G.site v ∈ area} {v | G.site v ∈ Set.Ico lo hi}
      (G.traces (Set.Ico lo hi) live β) K perKey childBound properBound nonnegative
      (fun B hB => (card B hB).le.trans size) pnon cnon snon west within ?_ ?_ ?_ key_mass ?_ ?_
  · rintro y _ ⟨path,hp,rfl⟩ g hg
    obtain ⟨_,hw,_⟩ := hp.walk
    exact hw.charge_rank hg
  · intro B hb D hd hmiss
    have cover := (witness B hb).miss_transfer (west B hb).1 ((card D hd).trans (card B hb).symm)
      (min D hd).1 (recorded_eq B hb ▸ hmiss)
    intro trace hTrace
    have restrict := child_restriction childInside (west B hb).2 (westmost D hd) cover
    obtain ⟨g, hg, hD⟩ := covers_traces.mp restrict trace hTrace
    exact ⟨g, hg, by simpa only [Finset.mem_filter, Set.mem_ofPred_eq] using hD⟩
  · intro B hb D _ dis y hit hy
    exact covers_traces.mp
      ((witness B hb).hit_transfer (west B hb).1 dis (min B hb).1 (recorded_eq B hb ▸ hit) hy)
  · intro g hg
    have childFilter (B : Finset V) :
        B.filter (fun k => k ∈ {v | G.site v ∈ Set.Ico lo hi}) =
          B.filter (fun k => G.site k ∈ Set.Ico lo hi) := by
      ext k
      simp
    simpa only [← covers_traces, childFilter] using child_mass g hg
  · intro y hy
    simpa only [← covers_traces] using proper_mass y hy

end HirschJournal.Marking.Board
