import HirschJournal.PacketDirections
import HirschJournal.Crossings

/-!
# A complete crossing of the selected resource readout

This is the §3 passage inside the resource window. Pointwise resource
certificates from the probe lift can be used at the outer midpoints.
One chord per affine piece gives a continuous qualifying reading;
trimming to input times `0` and `1` clips those same intervals.
-/

noncomputable section

open Set AffineMap
open scoped BigOperators

namespace HirschJournal.FixedPolygon

variable {allowance : ℕ}

universe u

/-- §3, selected packet. When the endpoint times bracket the input slab,
join the endpoint readings, then trim to a qualifying crossing of `[0,1]`.
Each original parameter interval contributes at most one affine piece. -/
theorem packet_window_crossing (target : Target)
    {I Γ : Type u} {R A : Type*} [Fintype I] [AddCommGroup A] [Module ℝ A] {n H : ℕ}
    {roots : List (Request I Γ H)} {rows : R → BlockingRow I}
    {Q j : ℕ} (hj : 0 < j) (hindex : j ≤ 3 * Q)
    (hn : 0 < n) (knot : Fin (n + 1) → ℝ) (hknot : StrictMono knot)
    (outer : Fin (n + 1) → A) (minima : A → Minima) (targetEntry : A → I → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hnorm : ∀ r, ∑ i, (rows r).coefficients i = 1)
    (hsmall : ∀ r, |4 * ε * (rows r).bound.linear 1| ≤ 1/8)
    {E : R → I ⊕ Fin 3 → Type*} (affineEntry : ∀ r i, E r i → A →ᵃ[ℝ] ℝ)
    (hmin : ∀ (piece : Fin n) r (s : ℝ), s ∈ Icc 0 1 → ∀ i,
      let p := lineMap (outer piece.castSucc) (outer piece.succ) s
      IsLeast (Set.range fun e : E r i => affineEntry r i e p)
        (Sum.elim (targetEntry p) (minima p).component i))
    (houter : ∀ (piece : Fin n) r choice,
      0 ≤ target.packetExpansion Q j ε (rows r) (affineEntry r) choice (outer piece.castSucc) ∧
      0 ≤ target.packetExpansion Q j ε (rows r) (affineEntry r) choice (outer piece.succ))
    (hmid : ∀ piece : Fin n,
      let p := lineMap (outer piece.castSucc) (outer piece.succ) (1/2 : ℝ)
      QualifiesAt allowance roots rows (target.read Q j (minima p) (targetEntry p) ε))
    (hleft : (target.read Q j (minima (outer 0)) (targetEntry (outer 0)) ε).1 ≤ 0)
    (hright : 1 ≤ (target.read Q j (minima (outer (Fin.last n)))
      (targetEntry (outer (Fin.last n))) ε).1) :
    ∃ (path : ℝ → Point I) (part : Passage),
      knot 0 ≤ part.left ∧ part.right ≤ knot (Fin.last n) ∧
      ContinuousOn path (Icc part.left part.right) ∧
      (path part.left).1 = 0 ∧ (path part.right).1 = 1 ∧
      MapsTo (fun s => (path s).1) (Icc part.left part.right) (Icc 0 1) ∧
      (∀ s ∈ Icc part.left part.right, QualifiesAt allowance roots rows (path s)) ∧
      ∀ (piece : Fin n) s, s ∈ Icc part.left part.right ∩ Icc (knot piece.castSucc) (knot piece.succ) →
        path s = lineMap
          (target.read Q j (minima (outer piece.castSucc)) (targetEntry (outer piece.castSucc)) ε)
          (target.read Q j (minima (outer piece.succ)) (targetEntry (outer piece.succ)) ε)
          ((s - knot piece.castSucc) / (knot piece.succ - knot piece.castSucc)) := by
  let read (p : A) := target.read Q j (minima p) (targetEntry p) ε
  let expansion r := Set.range (target.packetExpansion Q j ε (rows r) (affineEntry r))
  have hslack : ∀ (piece : Fin n) r (s : ℝ), s ∈ Icc 0 1 →
      let p := lineMap (outer piece.castSucc) (outer piece.succ) s
      IsLeast ((fun e : A →ᵃ[ℝ] ℝ => e p) '' expansion r) (ε * (rows r).slack (read p)) := by
    intro piece r s hs
    dsimp only [expansion]
    rw [← Set.range_comp']
    exact target.packet_expansion_least hj hindex _ _ _ hε
      (rows r) (hnorm r) (hsmall r) (affineEntry r) (hmin piece r s hs)
  have hexpand : ∀ (piece : Fin n) r e, e ∈ expansion r →
      0 ≤ e (outer piece.castSucc) ∧ 0 ≤ e (outer piece.succ) := by
    rintro piece r _ ⟨choice, rfl⟩
    exact houter piece r choice
  obtain ⟨path, hcontinuous, hvertices, hpieces, hqualified⟩ :=
    exists_qualifying_chord_path hn knot hknot outer read hε expansion hslack hexpand hmid
  let parent : Passage := ⟨knot 0, knot (Fin.last n), hknot (show (0 : Fin (n+1)) < Fin.last n from hn)⟩
  have hfirst : (path parent.left).1 ≤ 0 := by
    change (path (knot 0)).1 ≤ 0
    rwa [hvertices]
  have hlast : 1 ≤ (path parent.right).1 := by
    change 1 ≤ (path (knot (Fin.last n))).1
    rwa [hvertices]
  obtain ⟨part, hwithin, hzero, hone, htime, _⟩ := Passage.trimIncreasing
    (τ := fun s => (path s).1) (parent := parent) (continuous_fst.comp_continuousOn hcontinuous)
    hfirst zero_lt_one hlast
  have hsubset := Icc_subset_Icc hwithin.1 hwithin.2
  exact ⟨path, part, hwithin.1, hwithin.2, hcontinuous.mono hsubset, hzero, hone, htime,
    fun s hs => hqualified s (hsubset hs), fun piece s hs => hpieces piece s hs.2⟩

/-- §3, resource passage. For a traversal of the selected resource window
in increasing orientation, decode a qualifying crossing of `[0,1]`
using at most one clipped affine piece per original piece. A reversed
traversal can first be oriented in increasing order. -/
theorem resource_window_crossing
    {I Γ : Type u} {R A : Type*} [Fintype I] [AddCommGroup A] [Module ℝ A] {n H : ℕ}
    {roots : List (Request I Γ H)} {rows : R → BlockingRow I}
    {Q j : ℕ} (hj : 0 < j) (hindex : j ≤ 3 * Q)
    (hn : 0 < n) (knot : Fin (n + 1) → ℝ) (hknot : StrictMono knot)
    (outer : Fin (n + 1) → A) (minima : A → Minima) (targetEntry : A → I → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hnorm : ∀ r, ∑ i, (rows r).coefficients i = 1)
    (hsmall : ∀ r, |4 * ε * (rows r).bound.linear 1| ≤ 1/8)
    {E : R → I ⊕ Fin 3 → Type*} (affineEntry : ∀ r i, E r i → A →ᵃ[ℝ] ℝ)
    (hmin : ∀ (piece : Fin n) r (s : ℝ), s ∈ Icc 0 1 → ∀ i,
      let p := lineMap (outer piece.castSucc) (outer piece.succ) s
      IsLeast (Set.range fun e : E r i => affineEntry r i e p)
        (Sum.elim (targetEntry p) (minima p).component i))
    (houter : ∀ (piece : Fin n) r choice,
      0 ≤ Target.resource.packetExpansion Q j ε (rows r) (affineEntry r) choice (outer piece.castSucc) ∧
      0 ≤ Target.resource.packetExpansion Q j ε (rows r) (affineEntry r) choice (outer piece.succ))
    (hmid : ∀ piece : Fin n,
      let p := lineMap (outer piece.castSucc) (outer piece.succ) (1/2 : ℝ)
      QualifiesAt allowance roots rows (Target.resource.read Q j (minima p) (targetEntry p) ε))
    (hleft : (minima (outer 0)).horizontal = (j : ℝ) - 1/4)
    (hright : (minima (outer (Fin.last n))).horizontal = (j : ℝ) + 1/4) :
    ∃ (path : ℝ → Point I) (part : Passage),
      knot 0 ≤ part.left ∧ part.right ≤ knot (Fin.last n) ∧
      ContinuousOn path (Icc part.left part.right) ∧
      (path part.left).1 = 0 ∧ (path part.right).1 = 1 ∧
      MapsTo (fun s => (path s).1) (Icc part.left part.right) (Icc 0 1) ∧
      (∀ s ∈ Icc part.left part.right, QualifiesAt allowance roots rows (path s)) ∧
      ∀ (piece : Fin n) s, s ∈ Icc part.left part.right ∩ Icc (knot piece.castSucc) (knot piece.succ) →
        path s = lineMap
          (Target.resource.read Q j (minima (outer piece.castSucc)) (targetEntry (outer piece.castSucc)) ε)
          (Target.resource.read Q j (minima (outer piece.succ)) (targetEntry (outer piece.succ)) ε)
          ((s - knot piece.castSucc) / (knot piece.succ - knot piece.castSucc)) := by
  refine packet_window_crossing Target.resource hj hindex hn knot hknot outer minima targetEntry
    hε hnorm hsmall affineEntry hmin houter hmid ?_ ?_
  · rw [Target.read_time]
    simp only [Target.sign, mul_zero, zero_mul, sub_zero, rawTime, hleft]
    linarith
  · rw [Target.read_time]
    simp only [Target.sign, mul_zero, zero_mul, sub_zero, rawTime, hright]
    linarith

end HirschJournal.FixedPolygon
