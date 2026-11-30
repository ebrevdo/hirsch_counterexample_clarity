import HirschJournal.LocalChoice
import HirschJournal.GateEvaluation

/-!
# Transporting the selected plan and its terminal bits (Appendix A.4–A.5)

The comparisons are made on the fixed table of all names. Equal local
families and weights give the same heavy/light decision. The selected
key set and each of its prescribed terminal bits then agree.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} [Fintype V] {slots : ℕ} (G H : Board V slots) {sites : ℕ}
  (gb : ∀ v, G.site v < sites) (hb : ∀ v, H.site v < sites)

include gb hb in
private theorem selected_eq_of_family {live other : V → Prop} {area : Set ℕ} {b longer K : ℕ} {u : V}
    (same : G.SameThrough H live other (choiceRadius sites b longer) u) {F J : Finset (Finset V)} (eq : F = J)
    (left : ∃ D : G.Chosen area live b longer K u, D.keys ∈ F)
    (right : ∃ D : H.Chosen area other b longer K u, D.keys ∈ J) :
    (lexCutSelector G area live b longer K u F left).val.keys =
      (lexCutSelector H area other b longer K u J right).val.keys := by
  subst J
  exact G.selected_keys_local H gb hb same _ left right

include gb hb in
theorem choosePlan_keys {live other : V → Prop} {area : Set ℕ} {b longer K : ℕ} {u : V}
    {A : G.Pin → Type} [∀ i, Fintype (A i)] {B : H.Pin → Type} [∀ i, Fintype (B i)]
    (left : Pins G.Pin A) (right : Pins H.Pin B) (F J : V → Finset (Finset V)) (t : ℝ)
    (same : G.SameThrough H live other (choiceRadius sites b longer) u) (family : F u = J u)
    (weight : ∀ S ∈ F u, left.weight (cutPins G.siteName S) = right.weight (cutPins H.siteName S)) :
    ((choosePlan (G:=G) (area:=area) (live:=live) (base:=b) (longer:=longer) (K:=K) left F t lexCutSelector u).map Chosen.keys) =
      ((choosePlan (G:=H) (area:=area) (live:=other) (base:=b) (longer:=longer) (K:=K) right J t lexCutSelector u).map Chosen.keys) := by
  have wt : ∑ S ∈ F u, left.weight (cutPins G.siteName S) = ∑ S ∈ J u, right.weight (cutPins H.siteName S) := by
    rw [←family]; exact Finset.sum_congr rfl weight
  have level := same.atRoot.layer
  have heavy : (G.site u ∈ area ∧ G.shore true u ∧ t ≤ ∑ S ∈ F u,left.weight (cutPins G.siteName S)) ↔
      H.site u ∈ area ∧ H.shore true u ∧ t ≤ ∑ S ∈ J u,right.weight (cutPins H.siteName S) := by
    simp only [site,shore,level,wt]
  have choices : (∃ D : G.Chosen area live b longer K u, D.keys ∈ F u) ↔ ∃ D : H.Chosen area other b longer K u, D.keys ∈ J u := by
    constructor
    · rintro ⟨D,h⟩
      obtain ⟨Y,e⟩ := G.transfer_chosen H gb hb same D
      exact ⟨Y,e.symm ▸ family ▸ h⟩
    · rintro ⟨D,h⟩
      obtain ⟨X,e⟩ := H.transfer_chosen G hb gb same.symm D
      exact ⟨X,e.symm ▸ family.symm ▸ h⟩
  unfold choosePlan
  split
  · rename_i h
    rw [ite_eq_left (heavy.1 h)]
    split
    · rename_i can
      rw [dite_eq_left (choices.1 can)]
      simp only [Option.map_some,Option.some.injEq]
      exact selected_eq_of_family G H gb hb same family _ _
    · rename_i none
      rw [dite_eq_right (mt choices.2 none)]
      rfl
  · rename_i no
    rw [ite_eq_right (mt heavy.2 no)]
    rfl

omit [Fintype V] in
include gb hb in
theorem accepts_local {live other : V → Prop} {area : Set ℕ} {b longer K : ℕ} {u : V}
    (same : G.SameThrough H live other (sites*3 + sites*(b+3) + sites*3) u)
    (X : G.Chosen area live b longer K u) (Y : H.Chosen area other b longer K u)
    (keys : X.keys = Y.keys) (bits : Option V → Bool) : X.accepts bits ↔ Y.accepts bits := by
  have short := same.restrict (show sites*3 ≤ sites*3+sites*(b+3)+sites*3 by omega)
  have terminal := G.terminal_local H gb hb (area := area) short
  obtain ⟨x,hx,hit⟩ := X.fromTerminal
  have seen := G.east_near H gb (terminal_some.mp hx).1
  have matchAt (g : V) (hg : g ∈ X.keys) : G.terminal area g = H.terminal area g := by
    obtain ⟨ms,test,ch⟩ := hit g hg
    obtain ⟨_,walk,_⟩ := test.walk
    have near := Near.widen G H (Walk.charge_near G H walk ch) (G.test_length (dir := false) test gb)
    exact G.terminal_local H gb hb (SameThrough.from_near G H same (Near.trans G H seen near) le_rfl)
  have zeros : X.zeros = Y.zeros := by
    unfold Chosen.zeros
    rw [←keys]
    exact Finset.biUnion_congr rfl (fun g hg => congrArg Option.toFinset (matchAt g hg))
  simp only [Chosen.accepts,terminal,zeros]

end HirschJournal.Marking.Board
