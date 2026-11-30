import HirschJournal.CompletedSlots
import HirschJournal.NameInvariance
import HirschJournal.SubtermMark

/-!
# Actual and completed keys use the common finite name table (Appendix A.5)

The layer bound holds even for isolated auxiliary vertices. An inspected
name has a unique finite-table interpretation, and distinct named vertices
take distinct rank and bit coordinates at the chosen depth.
-/

noncomputable section
open Classical

namespace HirschJournal.FiniteNames

variable {A B S : Type}

theorem mapLabel_injective {f : A → B} (inj : Function.Injective f) (d : ℕ) :
    Function.Injective (mapLabel (S := S) f d) := by
  induction d with
  | zero =>
    intro x y h
    exact Prod.ext (inj (congrArg Prod.fst h)) (congrArg (fun z : B × (S → Option Bool) => z.2) h)
  | succ d ih =>
    intro x y h
    refine Prod.ext (inj (congrArg Prod.fst h)) ?_
    funext s
    exact Option.map_injective (Option.map_injective ih) (congrFun (congrArg Prod.snd h) s)

end HirschJournal.FiniteNames

namespace HirschJournal.Marking.Board

open HirschJournal.FiniteNames

variable {V : Type} [Fintype V] {slots : ℕ} (G : Board V slots) (root : V) (radius cap : ℕ)
  {sites : ℕ} (layers : ∀ v, G.layer v < 3*sites)

/-- Interpret the finite layer and residue label at one fixed name depth. -/
def tableName (depth : ℕ) (u : G.NamedVertex root radius cap depth) :
    Name (LocalData sites (TestSlot slots) cap) (TestSlot slots) depth :=
  let occ := (Finset.mem_image.mp u.property).choose
  describe (G.boundedLabel sites cap layers) G.testSlot depth (Occurrence.vertex occ)

theorem tableName_recovers (depth : ℕ) (u : G.NamedVertex root radius cap depth) :
    mapLabel (fun x : LocalData sites (TestSlot slots) cap => (x.1.val,x.2)) depth
      (G.tableName root radius cap layers depth u) = u.val := by
  rw [tableName,boundedLabel_recovers]
  exact (Finset.mem_image.mp u.property).choose_spec.2

theorem tableName_project (depth : ℕ) (p : G.Inspected root radius) :
    G.tableName root radius cap layers depth (G.projectName root radius cap depth p) =
      describe (G.boundedLabel sites cap layers) G.testSlot depth p.vertex := by
  apply mapLabel_injective (f := fun x : LocalData sites (TestSlot slots) cap => (x.1.val,x.2))
    (fun _ _ eq => Prod.ext (Fin.ext (Prod.mk.inj eq).1) (Prod.mk.inj eq).2) depth
  rw [tableName_recovers,boundedLabel_recovers]
  rfl

/-- At fixed depth separate quotient vertices receive separate named keys. -/
def rankName (d : Fin (4*cap)) : G.NamedVertex root radius cap (d.val+1) ↪ KeyName sites (TestSlot slots) cap where
  toFun u := ⟨d,G.tableName root radius cap layers (d.val+1) u⟩
  inj' := by
    intro u v eq
    have same := (Sigma.mk.inj eq).2
    apply Subtype.ext
    rw [← G.tableName_recovers root radius cap layers (d.val+1) u,
      ← G.tableName_recovers root radius cap layers (d.val+1) v]
    rw [eq_of_heq same]

include layers in
theorem complete_layers (depth : ℕ) (good : G.Stable root radius cap depth)
    (count : (inspected G.testSlot root radius).card ≤ cap) (v : G.CompletedVertex root radius cap depth) :
    (G.complete root radius cap depth good count).layer v < 3*sites := by
  have range (u : G.NamedVertex root radius cap depth) : G.namedLayer root radius cap depth u < 3*sites := by
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp u.property
    have eq : G.projectName root radius cap depth p = u := Subtype.ext hp
    rw [← eq,G.projectedLayer]; exact layers p.vertex
  rcases v with u | ⟨u,d⟩
  · exact range u
  · change (if G.namedLayer root radius cap depth u % 3 = 1 then _ else _) < _
    have bound := range u
    cases d <;> split <;> simp <;> omega

end HirschJournal.Marking.Board

namespace HirschJournal.NativeStates.TermLegs

open HirschJournal.Marking

private theorem dummy_ground {n j : ℕ} (t : Term n j) {i : ℕ} {d : Bool}
    (mem : Tip.shore i d ∈ pool t) : Tip.real ⟨i,Term.leaf i⟩ ∈ pool t := by
  induction t with
  | leaf j => simp [pool] at mem ⊢; rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
  | fork h l r il ir =>
    simp only [pool,Finset.mem_insert,reduceCtorEq,false_or,Finset.mem_union] at mem
    rcases mem with hl|hr
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (il hl))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ir hr))

variable {n L j slots : ℕ} {w : Block n L} (B : Boundaries w) (t : Term n j)
  (fit : B.panel.Fits t) (keep : Bool → Node n → Bool)

/-- The finite board of a term has both shore keys at every middle layer. -/
theorem actual_keys : (actualBoard B.panel t fit keep slots).HasShoreKeys := by
  intro u inside d
  change B.panel.levelTip u.val % 3 = 1 at inside
  have basic := actual_basic (slots := slots) B.panel t fit keep u d
  cases src : u.val with
  | shore j dir =>
    have ground := fit _ (dummy_ground t (src ▸ u.property))
    change w.contains j at ground
    rw [src] at inside
    by_cases hm : Boundaries.micro w j
    · have middle := (B.level_interior ground).1 hm
      cases dir <;> simp [Panel.levelTip,Boundaries.panel,hm] at inside <;> omega
    · have outer := (B.level_interior ground).not.mp hm
      simp [Panel.levelTip,Boundaries.panel,hm,outer] at inside
  | real a =>
    have ground := fit _ (src ▸ u.property)
    have mid : Boundaries.micro w a.layer := (B.level_interior ground).2 (by simpa [src,Panel.levelTip,Boundaries.panel] using inside)
    rw [src,basicTip,ite_eq_left mid] at basic
    obtain ⟨g,hg,_⟩ := Option.map_eq_some_iff.mp basic
    exact ⟨g,hg⟩

theorem actual_layers (u : Vertices t) : (actualBoard B.panel t fit keep slots).layer u < 3*L := by
  change B.panel.levelTip u.val < 3*L
  have site := B.site_of_tip u.val
  have bound := (w.child (Boundaries.physicalLayer u.val)).isLt
  omega

end HirschJournal.NativeStates.TermLegs
