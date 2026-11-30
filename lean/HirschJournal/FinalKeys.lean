import HirschJournal.TerminalSwitch
import HirschJournal.FixedSiteLaw

/-!
# Appendix A.4. The final escape test

An old open key remains open only when its actual directional test has a
path missing all old open keys away from its site. Uniform fixed-site
coverage bounds give joint passage for the two shores of an interior.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} [Fintype V] {slots : ℕ} (G : Board V slots)

section Coordinates
attribute [local instance 10000] Classical.propDecidable

/-- Permission and every rank at a given site are the fixed coordinates. -/
def siteCoordinates (site : G.Site) : Finset G.Pin :=
  insert (.inr site) ((Finset.univ.filter (fun g : V => G.siteName g = site)).image Sum.inl)

theorem cutPins_two_site {u v : V} (same : G.siteName u = G.siteName v) :
    cutPins G.siteName {u,v} ⊆ G.siteCoordinates (G.siteName u) := by
  intro pin hp
  rcases pin with g | site
  · have hm := (rankPin_mem G.siteName {u,v} g).mp hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> simp [siteCoordinates,same]
  · rcases Finset.mem_union.mp hp with hm | hm
    · obtain ⟨g,_,he⟩ := Finset.mem_image.mp hm
      cases he
    · obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp hm
      obtain ⟨g,hg,he⟩ := Finset.mem_image.mp hs
      have equal : site = G.siteName g := (Sum.inr.inj eq).symm.trans he.symm
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · rw [equal]; simp [siteCoordinates]
      · rw [equal,← same]; simp [siteCoordinates]

end Coordinates

/-- The final escape omits all old open keys outside the source's site. -/
def finalFailure (area : Set ℕ) (live : V → Prop) (old : Finset V) (d : Bool) (E : ℕ) (g : V) : Prop :=
  G.directionCover area live d E g (old.filter (fun k => G.site k ≠ G.site g))

def finalOpen (area : Set ℕ) (live : V → Prop) (old : Finset V) (d : Bool) (E : ℕ) : Finset V :=
  old.filter (fun g => ¬ G.finalFailure area live old d E g)

omit [Fintype V] in
/-- Appendix A.4. A final open key has an actual bounded escape; when the
test covers the entire board its endpoint is a leaf. -/
theorem final_escape {area : Set ℕ} (whole : ∀ g : V, G.site g ∈ area)
    {live : V → Prop} {old : Finset V} {d : Bool} {E : ℕ} {g : V}
    (opened : g ∈ G.finalOpen area live old d E) :
    ∃ last path, G.Walk area g path last ∧ G.leaf last ∧ (∀ s, G.cost s path ≤ E+3) ∧
      ∀ k ∈ G.charges live path, k ∈ old → G.site k = G.site g := by
  have notCover := (Finset.mem_filter.mp opened).2
  unfold finalFailure directionCover at notCover
  obtain ⟨path,miss⟩ := not_forall.mp notCover
  have test := of_not_not (fun h => miss (fun ht => False.elim (h ht)))
  have misses : ∀ k ∈ G.charges live path, k ∈ old → G.site k = G.site g := by
    intro k hk ho
    by_contra hn
    exact miss (fun _ => ⟨k,hk,Finset.mem_filter.mpr ⟨ho,hn⟩⟩)
  obtain ⟨mid,last,pre,paid,rfl,hpre,hpaid,finish,bound⟩ := test
  refine ⟨last,pre++paid,hpre.walk.append hpaid,?_,?_,misses⟩
  · rcases finish with hl | hx
    · exact hl.2
    · exact False.elim (hx.1 (whole last))
  · intro s
    have free : G.cost s pre ≤ 3 := by
      cases d with
      | false => exact hpre.east_cost s
      | true => exact hpre.west_cost s
    rw [cost_append]
    exact (Nat.add_le_add free (bound s)).trans_eq (Nat.add_comm ..)

variable {State : G.Pin → Type} [∀ i, Fintype (State i)] (law : Pins G.Pin State)

/-- The two actual shore keys have distinct rank pins and one common
permission pin. Their joint weight is the product of those three odds. -/
theorem opposite_shore_weight {node west east : V} (interior : G.interior node)
    (left : G.basic node false = some west) (right : G.basic node true = some east) :
    law.weight (cutPins G.siteName {west,east}) =
      law.odds (.inl west) * law.odds (.inl east) * law.odds (.inr (G.siteName node)) := by
  have wl := G.west left
  have el := G.east right
  have distinct : west ≠ east := by
    intro he
    rw [he] at wl
    omega
  have sameW : G.siteName west = G.siteName node := by
    apply Subtype.ext
    unfold Board.site at *
    change G.layer node % 3 = 1 at interior
    change G.layer west/3 = G.layer node/3
    omega
  have sameE : G.siteName east = G.siteName node := by
    apply Subtype.ext
    change G.layer node % 3 = 1 at interior
    change G.layer east/3 = G.layer node/3
    omega
  have eq : cutPins G.siteName ({west,east} : Finset V) =
      {Sum.inl west, Sum.inl east, Sum.inr (G.siteName node)} := by
    ext g
    rcases g with g | j <;> simp [cutPins,sameW,sameE]
  rw [eq]
  simp [Pins.weight,Finset.prod_insert,distinct,mul_assoc]

/-- Given joint screen passage and the uniform final coverage bound at
one arbitrarily fixed site, both keys at that site pass the final test
with probability at least a quarter of their joint raw-pin weight. -/
theorem both_final_keys {area : Set ℕ} {live : V → Prop} {d : Bool} {E : ℕ} {u v : V}
    (same : G.siteName u = G.siteName v) (old pass : Pins.Draw State → Finset V)
    (subset : ∀ x, pass x ⊆ old x) {U : ℝ} (small : U ≤ 1/8)
    (joint : law.weight (cutPins G.siteName {u,v}) / 2 ≤ law.prob (passes pass {u,v}))
    (raw : ∀ x, passes pass {u,v} x → law.present (cutPins G.siteName {u,v}) x)
    (fixedBound : ∀ g ∈ ({u,v} : Finset V), ∀ fixed,
      (law.fixedLaw (G.siteCoordinates (G.siteName u)) fixed).prob
      (fun x => G.finalFailure area live (old x) d E g) ≤ U) :
    law.weight (cutPins G.siteName {u,v}) / 4 ≤
      law.prob (passes (fun x => G.finalOpen area live (old x) d E) {u,v}) := by
  let P := cutPins G.siteName {u,v}
  let C := G.siteCoordinates (G.siteName u)
  let F := fun x => passes (fun y => G.finalOpen area live (old y) d E) {u,v} x
  let bad := fun g x => G.finalFailure area live (old x) d E g ∧ law.present P x
  have cover (g : V) (hg : g ∈ ({u,v} : Finset V)) : law.prob (bad g) ≤ U * law.weight P := by
    have hu := law.given_le_of_fixed (P:=P) (coords:=C) (G.cutPins_two_site same)
      (fun x => G.finalFailure area live (old x) d E g) U (fixedBound g hg)
    unfold Pins.given at hu
    exact (div_le_iff₀ (law.weight_positive P)).mp hu
  have union := law.prob_or (bad u) (bad v)
  have part : law.prob (passes pass {u,v}) ≤ law.prob F + law.prob (fun x => bad u x ∨ bad v x) := by
    apply le_trans _ (law.prob_or F (fun x => bad u x ∨ bad v x))
    apply law.prob_mono
    intro x hx
    by_cases h : ∃ g ∈ ({u,v} : Finset V), G.finalFailure area live (old x) d E g
    · obtain ⟨g,hg,err⟩ := h
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact Or.inr (Or.inl ⟨err,raw x hx⟩)
      · exact Or.inr (Or.inr ⟨err,raw x hx⟩)
    · exact Or.inl (fun g hg => Finset.mem_filter.mpr ⟨subset x (hx hg),fun err => h ⟨g,hg,err⟩⟩)
  have cu := cover u (Finset.mem_insert_self _ _)
  have cv := cover v (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have mass := (law.weight_positive P).le
  have smallMass := mul_le_mul_of_nonneg_right small mass
  change law.weight P / 4 ≤ law.prob F
  change law.weight P / 2 ≤ _ at joint
  linarith

end HirschJournal.Marking.Board
