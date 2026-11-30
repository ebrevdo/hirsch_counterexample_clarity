import HirschJournal.TermMoves

/-!
# The finite descendants used for one actual term (Appendix A.5)

Repeated occurrences of an identical subterm have the same successors.
We may use that subterm once in the finite board. Subtree size strictly
decreases along each genuine move, even after making this identification.
-/

noncomputable section
open Classical

namespace HirschJournal.NativeStates.TermLegs

variable {n : ℕ}

/-- Number of genuine term nodes, counted with multiplicity. -/
def mass : {i : ℕ} → Term n i → ℕ
  | _, .leaf _ => 1
  | _, .fork _ l r => mass l + mass r + 1

def Tip.mass : Tip n → ℕ
  | .real a => TermLegs.mass a.term
  | .shore _ _ => 0

/-- Include both possible temporary shores of a genuine leaf. If the leaf
is blank these unused vertices are isolated and cannot affect its tests. -/
def pool : {j : ℕ} → Term n j → Finset (Tip n)
  | j,.leaf _ => {.real ⟨j,.leaf j⟩,.shore j false,.shore j true}
  | _,.fork h l r => insert (.real ⟨_,.fork h l r⟩) (pool l ∪ pool r)

@[simp] theorem root_mem_pool {i : ℕ} (t : Term n i) : Tip.real ⟨i,t⟩ ∈ pool t := by
  cases t <;> simp [pool]

theorem pool_below {i : ℕ} (t : Term n i) {u : Tip n} (mem : u ∈ pool t) : u.mass ≤ mass t := by
  induction t with
  | leaf j =>
    simp only [pool,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl <;> simp [Tip.mass,mass]
  | fork h l r il ir =>
    simp only [pool,Finset.mem_insert,Finset.mem_union] at mem
    rcases mem with rfl|hl|hr
    · exact le_rfl
    · have := il hl; simp only [mass]; omega
    · have := ir hr; simp only [mass]; omega

theorem inside_subtree {i : ℕ} (t : Term n i) {a : Node n} (mem : Tip.real a ∈ pool t) :
    pool a.term ⊆ pool t := by
  induction t with
  | leaf j =>
    simp only [pool,Finset.mem_insert,Finset.mem_singleton,Tip.real.injEq,
      reduceCtorEq,or_false] at mem
    subst a; rfl
  | fork h l r il ir =>
    simp only [pool,Finset.mem_insert,Finset.mem_union,Tip.real.injEq] at mem
    rcases mem with rfl|hl|hr
    · rfl
    · intro v hv; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (il hl hv))
    · intro v hv; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ir hr hv))

variable (micro : ℕ → Prop) [DecidablePred micro]

theorem key_mem_pool (d : Bool) {i : ℕ} (t : Term n i) : (straight micro d t).key ∈ pool t := by
  induction t with
  | leaf j =>
    cases d <;> by_cases hm : micro j <;> simp [straight,hm,pool]
  | @fork j h l r il ir =>
    by_cases hm : micro (j+1)
    · cases d <;> simp_all [straight,pool]
    · simp [straight,pool,hm]

theorem visited_mem_pool (d : Bool) {i : ℕ} (t : Term n i) {v : Node n}
    (mem : v ∈ (straight micro d t).visited) : Tip.real v ∈ pool t := by
  induction t with
  | leaf j =>
    by_cases hm : micro j
    · simp only [straight,hm,ite_true,List.mem_singleton] at mem
      subst v; exact root_mem_pool _
    · simp [straight,hm] at mem
  | @fork j h l r il ir =>
    by_cases hm : micro (j+1)
    · cases d <;> simp only [straight,hm,ite_true,Bool.false_eq_true,ite_false,List.mem_cons] at mem
      · rcases mem with rfl|hv
        · exact root_mem_pool _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (il hv))
      · rcases mem with rfl|hv
        · exact root_mem_pool _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ir hv))
    · simp [straight,hm] at mem

/-- An ordinary basic move descends strictly. Temporary shores have mass zero. -/
theorem basic_descends (a : Node n) (d : Bool) {v : Tip n}
    (move : basicTip micro (.real a) d = some v) :
    v ∈ pool a.term ∧ v.mass < mass a.term := by
  obtain ⟨i,t⟩ := a
  cases t with
  | leaf _ =>
    by_cases hm : micro i
    · simp [basicTip,hm,straight] at move
      subst v; cases d <;> simp [pool,Tip.mass,mass]
    · simp [basicTip,hm,child] at move
  | @fork j h l r =>
    by_cases hm : micro (j+1)
    · cases d
      · simp [basicTip,hm,straight] at move
        subst v
        have mem := key_mem_pool micro false l
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ mem),
          by have := pool_below l mem; simp only [mass]; omega⟩
      · simp [basicTip,hm,straight] at move
        subst v
        have mem := key_mem_pool micro true r
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ mem),
          by have := pool_below r mem; simp only [mass]; omega⟩
    · cases d
      · simp [basicTip,hm,child] at move
        subst v; exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (root_mem_pool l)),
          by simp [Tip.mass,mass]⟩
      · simp [basicTip,hm,child] at move
        subst v; exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ (root_mem_pool r)),
          by simp [Tip.mass,mass]⟩

/-- Every nonself candidate is a strict descendant, including when equal
term values at distinct occurrences have been merged. -/
theorem visited_descends {a v : Node n} (d : Bool)
    (mem : v ∈ (straight micro d a.term).visited) (hne : v ≠ a) :
    mass v.term < mass a.term := by
  obtain ⟨j,t⟩ := a
  cases t with
  | leaf j =>
    by_cases hm : micro j <;> simp [straight,hm,hne] at mem
  | @fork j h l r =>
    by_cases hm : micro (j+1)
    · cases d
      · simp [straight,hm,hne] at mem
        have := pool_below l (visited_mem_pool micro false l mem)
        change mass v.term ≤ mass l at this
        simp only [mass]; omega
      · simp [straight,hm,hne] at mem
        have := pool_below r (visited_mem_pool micro true r mem)
        change mass v.term ≤ mass r at this
        simp only [mass]; omega
    · simp [straight,hm] at mem

end HirschJournal.NativeStates.TermLegs
