import HirschJournal.TermSubtrees

/-!
# Layers on the contracted term (Appendix A.5)

In the ordered interval under consideration, consecutive physical layers
contract to the same layer precisely when both are interiors. All other
adjacent layers remain one unit apart.
-/

noncomputable section
open Classical

namespace HirschJournal.NativeStates.TermLegs

variable {n : ℕ} (micro : ℕ → Prop) [DecidablePred micro]

/-- Three compressed layers per site on an interval of physical layers. -/
structure Panel where
  lower : ℕ
  upper : ℕ
  level : ℕ → ℕ
  interior : ∀ j, lower ≤ j → j ≤ upper → (micro j ↔ level j % 3 = 1)
  next : ∀ j, lower ≤ j → j+1 ≤ upper →
    level (j+1) = level j + (if micro j ∧ micro (j+1) then 0 else 1)

namespace Panel

variable {micro} (P : Panel micro)

def levelTip : Tip n → ℕ
  | .real a => P.level a.layer
  | .shore j d => if micro j then (if d then P.level j + 1 else P.level j - 1) else P.level j

def Fits {j : ℕ} (t : Term n j) : Prop :=
  ∀ a : Node n, Tip.real a ∈ pool t → P.lower ≤ a.layer ∧ a.layer ≤ P.upper

theorem Fits.root {j : ℕ} {t : Term n j} (h : P.Fits t) : P.lower ≤ j ∧ j ≤ P.upper :=
  h ⟨j,t⟩ (root_mem_pool _)

theorem Fits.sub {j : ℕ} {t : Term n j} (h : P.Fits t) {a : Node n} (ha : Tip.real a ∈ pool t) :
    P.Fits a.term := fun u hu => h u (inside_subtree t ha hu)

theorem Fits.children {j : ℕ} {inside : j+2 ≤ n} {l : Term n j} {r : Term n (j+2)}
    (hf : P.Fits (.fork inside l r)) : P.Fits l ∧ P.Fits r :=
  ⟨fun u hu => hf u (Finset.mem_insert_of_mem (Finset.mem_union_left _ hu)),
   fun u hu => hf u (Finset.mem_insert_of_mem (Finset.mem_union_right _ hu))⟩

/-- All the physical interiors visited by one compressed move have the same
contracted layer. Its directional key lies on the adjacent shore. -/
theorem leg_layers (d : Bool) {j : ℕ} (t : Term n j) (fit : P.Fits t) :
    (∀ v ∈ (straight micro d t).visited, P.level v.layer = P.level j) ∧
    P.levelTip (straight micro d t).key =
      if micro j then (if d then P.level j+1 else P.level j-1) else P.level j := by
  induction t with
  | leaf j =>
    by_cases hm : micro j <;> simp [straight,hm,levelTip]
  | @fork j h l r il ir =>
    by_cases hm : micro (j+1)
    · obtain ⟨fl,fr⟩ := fit.children
      cases d with
      | false =>
        obtain ⟨same,key⟩ := il fl
        have adj := P.next j fl.root.1 fit.root.2
        by_cases ml : micro j
        · have eq : P.level (j+1) = P.level j := by simpa [ml,hm] using adj
          simpa [straight,hm,ml,eq] using And.intro same key
        · have empty : (straight micro false l).visited = [] := by cases l <;> simp_all [straight]
          simp [straight,hm,ml] at key adj ⊢
          simp [empty,key,adj]
      | true =>
        obtain ⟨same,key⟩ := ir fr
        have adj := P.next (j+1) fit.root.1 fr.root.2
        by_cases mr : micro (j+2)
        · have eq : P.level (j+2) = P.level (j+1) := by simpa [mr,hm] using adj
          simpa [straight,hm,mr,eq] using And.intro same key
        · have empty : (straight micro true r).visited = [] := by cases r <;> simp_all [straight]
          simp [straight,hm,mr] at key adj ⊢
          simp [empty,key,adj]
    · simp [straight,hm,levelTip]

/-- Direction and site of a basic move, computed from the actual term. -/
theorem basic_layer {a : Node n} (fit : P.Fits a.term) (d : Bool) {v : Tip n}
    (move : basicTip micro (.real a) d = some v) :
    if d then P.levelTip v = P.level a.layer + 1 else P.levelTip v + 1 = P.level a.layer := by
  by_cases hm : micro a.layer
  · have eq : (straight micro d a.term).key = v := by simpa [basicTip,hm] using move
    rw [← eq,(P.leg_layers d a.term fit).2,ite_eq_left hm]
    have positive := (P.interior _ fit.root.1 fit.root.2).1 hm
    cases d
    · simp; omega
    · rfl
  · obtain ⟨i,t⟩ := a
    cases t with
    | leaf _ => simp [basicTip,hm,child] at move
    | @fork j h l r =>
      obtain ⟨fl,fr⟩ := fit.children
      cases d
      · have eq : Tip.real ⟨j,l⟩ = v := by simpa [basicTip,hm,child] using move
        subst v
        have adj := P.next j fl.root.1 fit.root.2
        change ¬micro (j+1) at hm
        simpa [levelTip,hm] using adj.symm
      · have eq : Tip.real ⟨j+2,r⟩ = v := by simpa [basicTip,hm,child] using move
        subst v
        have adj := P.next (j+1) fit.root.1 fr.root.2
        change ¬micro (j+1) at hm
        simpa [levelTip,hm] using adj

end Panel
end HirschJournal.NativeStates.TermLegs
