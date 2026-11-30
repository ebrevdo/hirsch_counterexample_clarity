import HirschJournal.WindowSites

/-!
# Escape on an actual cropped term (Appendix A.5)

The graph is the finite board of the given term. Its sites are exactly
within the numbered range of the block. Both directional keys of a
marked physical term lie in its own site.
-/

noncomputable section
open Classical

namespace HirschJournal.NativeStates.TermLegs

open HirschJournal.Marking

variable {n L slots : ℕ} {w : Block n L} (B : Boundaries w)

namespace Boundaries

private theorem child_at {j s : ℕ} (hj : w.contains j) (hs : s < L)
    (bounds : B.edge s ≤ j ∧ j < B.edge (s+1)) : (w.child j).val = s := by
  have own := B.owner j hj
  by_contra! ne
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have := B.edge_mono (show (w.child j).val+1 ≤ s by omega) hs.le
    omega
  · have := B.edge_mono (show s+1 ≤ (w.child j).val by omega) (w.child j).isLt.le
    omega

include B in
private theorem neighbors_at {j : ℕ} (hm : micro w (j+1)) :
    (w.contains j ∧ w.child j = w.child (j+1)) ∧
      (w.contains (j+2) ∧ w.child (j+2) = w.child (j+1)) := by
  let s := (w.child (j+1)).val
  have hs : s < L := (w.child (j+1)).isLt
  have own : B.edge s ≤ j+1 ∧ j+1 < B.edge (s+1) := B.owner _ hm.1
  have not_end : ¬(j+1 = B.edge s ∨ j+1+1 = B.edge (s+1)) := fun e => hm.2 ((B.ends _ hm.1).2 e)
  have low := B.edge_mono (Nat.zero_le s) hs.le
  have high := B.edge_mono (show s+1 ≤ L by omega) le_rfl
  rw [B.first] at low
  rw [B.last] at high
  have hl : w.contains j := ⟨by omega,by omega⟩
  have hr : w.contains (j+2) := ⟨by omega,by omega⟩
  exact ⟨⟨hl,Fin.ext (B.child_at (s := s) hl hs ⟨by omega,by omega⟩)⟩,
    ⟨hr,Fin.ext (B.child_at (s := s) hr hs ⟨by omega,by omega⟩)⟩⟩

/-- The layer of a virtual shore is read at its genuine leaf. -/
def physicalLayer : Tip n → ℕ
  | .real a => a.layer
  | .shore j _ => j

theorem site_of_tip (v : Tip n) : B.panel.levelTip v / 3 = (w.child (physicalLayer v)).val := by
  cases v with
  | real a => exact B.level_site _
  | shore j d =>
    by_cases hm : micro w j
    · have mid := (B.level_interior hm.1).1 hm
      have site := B.level_site j
      cases d <;> simp [Panel.levelTip,panel,physicalLayer,hm] <;> omega
    · simpa [Panel.levelTip,panel,physicalLayer,hm] using B.level_site j

include B in
/-- Reading a leg to its first blank preserves the original site. This
also applies to arbitrary terms prior to cropping, because a leg stops at
the two blank ends before it could leave the site's interval. -/
theorem key_address (d : Bool) {j : ℕ} (t : Term n j) :
    w.child (physicalLayer (straight (micro w) d t).key) = w.child j := by
  induction t with
  | leaf j =>
    by_cases hm : micro w j <;> simp [straight,hm,physicalLayer]
  | @fork j inside l r il ir =>
    by_cases hm : micro w (j+1)
    · have neighbors := B.neighbors_at hm
      cases d
      · simpa [straight,hm] using il.trans neighbors.1.2
      · simpa [straight,hm] using ir.trans neighbors.2.2
    · simp [straight,hm,physicalLayer]

/-- Escape on the finite graph installed on the given cropped term, for
every assignment of liveness and old open keys. -/
theorem escape_on_term {j : ℕ} (root : Term n j) (inside : w.contains j) (blank : w.blank j)
    (keep : Bool → Node n → Bool) :
    let t := root.cut w.lower w.upper
    let fit := B.cut_fits root inside
    ∀ (bound : ∀ u : Vertices t, ∀ d, (entries (micro := micro w) keep d u.val).length ≤ slots)
      (live : Vertices t → Prop) (old : Finset (Vertices t)) (d : Bool) (E : ℕ),
      let G := actualBoard B.panel t fit keep slots
      let R := actualRepresentation B.panel t fit keep bound
      let keys := G.finalOpen Set.univ live old d E
      ∃ bad : Option (Fin L), bad ≠ some (w.child j) ∧ ∃ word,
        turns word ≤ L*(E+3)+1 ∧
        Path (fun i p => R.Marked live keys ⟨i,p⟩ → bad = some (w.child i)) t word := by
  dsimp only
  intro bound live old d E
  let t := root.cut w.lower w.upper
  let fit := B.cut_fits root inside
  let G := actualBoard B.panel t fit keep slots
  let R := actualRepresentation B.panel t fit keep bound
  have located : R.KeysAtSite (fun v => (w.child v.layer).val) := by
    intro a _ direction g eq
    change B.panel.levelTip g.val / 3 = (w.child a.layer).val
    change g.val = _ at eq
    rw [B.site_of_tip,eq,B.key_address]
  have enumerated (u : Vertices t) : G.site u ∈ Finset.range L := by
    apply Finset.mem_range.mpr
    change B.panel.levelTip u.val / 3 < L
    rw [B.site_of_tip]; exact (w.child _).isLt
  obtain ⟨dir,foreign⟩ := B.foreign_spine t inside blank
  simpa [R,G,fit] using R.blank_escape (Finset.range L) enumerated located
    (live := live) (old := old) (orientation := d) (E := E) t dir foreign

end Boundaries
end HirschJournal.NativeStates.TermLegs
