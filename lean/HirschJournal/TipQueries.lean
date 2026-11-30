import HirschJournal.IntrinsicReadings
import HirschJournal.KeyReadings

/-!
# Intrinsic observations at a real or temporary key (Appendix A.5)

The query at a real key uses all its own descendants. The query at a shore
uses only that isolated shore. On a good depth the table at the original
root interprets both kinds of query, including those computed before the
original root's witness decisions were available.
-/

noncomputable section
open Classical

namespace HirschJournal.NativeStates.TermLegs

open HirschJournal.Marking
open Board

variable {n L slots cap : ℕ} {w : Block n L} (B : Boundaries w)
  (keep : Bool → Node n → Bool) (d : Fin (4*cap))

theorem Boundaries.tip_layer_bound (v : Tip n) : B.panel.levelTip v < 3*L := by
  have site := B.site_of_tip v
  have bound := (w.child (Boundaries.physicalLayer v)).isLt
  omega

abbrev NameQuery (L slots cap : ℕ) :=
  AtLayer (@tableLayer L slots cap) slots → Table L slots cap → Prop

/-- Evaluate a predicate of the named slots at one actual tip. -/
def Boundaries.readTip (r : ℕ) (Q : NameQuery L slots cap) : Tip n → Prop
  | .real a =>
    if fit : B.panel.Fits a.term then
      let G := actualBoard B.panel a.term fit keep slots
      let layers := actual_layers (slots:=slots) B a.term fit keep
      G.readTable (r:=r) (G.tag cap layers d) ⟨.real a,root_mem_pool _⟩ Q
    else False
  | .shore j dir =>
    let G := Board.singleton slots (B.panel.levelTip (.shore j dir : Tip n))
    let layers := fun _ : Unit => B.tip_layer_bound (.shore j dir)
    G.readTable (r:=r) (G.tag cap layers d) () Q

/-- A larger interpretation can be used for the query as long as the
witness tables agree below this key. For a shore that condition is empty. -/
theorem Boundaries.readTip_agrees {r : ℕ} (Q : NameQuery L slots cap)
    (locality : ∀ A C u, A.board.SameThrough C.board (fun _ => True) (fun _ => True) r u → (Q A u ↔ Q C u))
    {j : ℕ} {top : Term n j} (fit : B.panel.Fits top) (full : Bool → Node n → Bool) (v : Vertices top)
    (agree : ∀ a, v.val = Tip.real a → ∀ dir b, Tip.real b ∈ pool a.term → full dir b = keep dir b)
    (T : AtLayer (@tableLayer L slots cap) slots)
    (observed : (actualBoard B.panel top fit full slots).Realizes
      ((actualBoard B.panel top fit full slots).tag cap (actual_layers B top fit full) d) v r T) :
    B.readTip keep d r Q v.val ↔ Q T ((actualBoard B.panel top fit full slots).tag cap (actual_layers B top fit full) d v) := by
  let H := actualBoard B.panel top fit full slots
  let large := actual_layers (slots:=slots) B top fit full
  cases eq : v.val with
  | real a =>
    have sub := Panel.Fits.sub B.panel fit (eq ▸ v.property)
    let G := actualBoard B.panel a.term sub keep slots
    let small := actual_layers (slots:=slots) B a.term sub keep
    let z : Vertices a.term := ⟨.real a,root_mem_pool _⟩
    let I := includeAgreed (slots:=slots) B.panel sub fit keep full (inside_subtree top (eq ▸ v.property)) (agree a eq)
    have root : I.emb z = v := Subtype.ext eq.symm
    have names := I.tag small large d
    have got : H.Realizes (H.tag cap large d) (I.emb z) r T := root.symm ▸ observed
    have matchTable := I.realizes names got
    rw [readTip,dite_eq_left sub]
    exact (G.readTable_agrees _ Q locality T matchTable).trans (by rw [← names z,root])
  | shore j dir =>
    let G := Board.singleton slots (B.panel.levelTip (.shore j dir : Tip n))
    let small := fun _ : Unit => B.tip_layer_bound (.shore j dir)
    let I := includeShore (slots:=slots) B.panel fit full j dir (eq ▸ v.property)
    have root : I.emb () = v := Subtype.ext eq.symm
    have names := I.tag small large d
    have got : H.Realizes (H.tag cap large d) (I.emb ()) r T := root.symm ▸ observed
    have matchTable := I.realizes names got
    exact (G.readTable_agrees _ Q locality T matchTable).trans (by rw [← names (),root])

end HirschJournal.NativeStates.TermLegs
