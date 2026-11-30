import HirschJournal.NameLifting

/-!
# Appendix A.5. An acyclic named quotient can be ordered

A shortest repetition in a walk gives a simple cycle. Taking the longest
walk ending at a name then orders every strict quotient edge.
-/

noncomputable section
open Classical

namespace HirschJournal.FiniteNames

section FiniteGraph

variable {X : Type} {edge : X → X → Prop}

/-- A walk of `k` edges, including both endpoints. -/
def WalkOf (edge : X → X → Prop) (k : ℕ) (vertex : Fin (k+1) → X) : Prop :=
  ∀ i : Fin k, edge (vertex i.castSucc) (vertex i.succ)

private def Repetition {k : ℕ} (vertex : Fin (k+1) → X) (d : ℕ) : Prop :=
  0 < d ∧ ∃ i : ℕ, ∃ bound : i+d ≤ k,
    vertex ⟨i,by omega⟩ = vertex ⟨i+d,by omega⟩

private theorem repetition_of_eq {k : ℕ} {vertex : Fin (k+1) → X} {i j : Fin (k+1)}
    (lt : i.val < j.val) (same : vertex i = vertex j) : Repetition vertex (j.val-i.val) := by
  refine ⟨by omega,i.val,by omega,?_⟩
  have he : (⟨i.val + (j.val-i.val),by omega⟩ : Fin (k+1)) = j := Fin.ext (by change i.val + (j.val-i.val) = j.val; omega)
  simpa only [he] using same

private theorem fin_last_next (s : ℕ) : (Fin.last s : Fin (s+1)) + 1 = 0 := by
  refine Fin.ext ?_
  rw [Fin.val_add,Fin.val_last,Fin.val_one']
  simp

/-- In the absence of a simple directed cycle, every directed walk visits
pairwise distinct vertices. -/
theorem walk_injective
    (noCycle : ∀ s (v : Fin (s+1) → X), Function.Injective v → (∀ i, edge (v i) (v (i+1))) → False)
    {k : ℕ} {vertex : Fin (k+1) → X} (run : WalkOf edge k vertex) : Function.Injective vertex := by
  by_contra h
  have existsRepeat : ∃ d, Repetition vertex d := by
    obtain ⟨i,j,same,ne⟩ := Function.not_injective_iff.mp h
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he => ne (Fin.ext he)) with lt | gt
    · exact ⟨_,repetition_of_eq lt same⟩
    · exact ⟨_,repetition_of_eq gt same.symm⟩
  let d := Nat.find existsRepeat
  obtain ⟨pos,i,bound,he⟩ := Nat.find_spec existsRepeat
  change 0 < d at pos
  change i+d ≤ k at bound
  change vertex (⟨i,by omega⟩ : Fin (k+1)) = vertex (⟨i+d,by omega⟩ : Fin (k+1)) at he
  let s := d-1
  have ds : s+1 = d := by dsimp [s]; omega
  let shifted (j : Fin (s+1)) : Fin (k+1) := ⟨i+j.val,by omega⟩
  let v (j : Fin (s+1)) := vertex (shifted j)
  apply noCycle s v
  · intro x y hx
    by_contra neq
    rcases lt_or_gt_of_ne (show x.val ≠ y.val from fun h => neq (Fin.ext h)) with hlt | hgt
    · have rep := repetition_of_eq (show (shifted x).val < (shifted y).val by simp [shifted,hlt]) hx
      have low : d ≤ (shifted y).val - (shifted x).val := Nat.find_min' existsRepeat rep
      change d ≤ i+y.val-(i+x.val) at low
      omega
    · have rep := repetition_of_eq (show (shifted y).val < (shifted x).val by simp [shifted,hgt]) hx.symm
      have low : d ≤ (shifted x).val - (shifted y).val := Nat.find_min' existsRepeat rep
      change d ≤ i+x.val-(i+y.val) at low
      omega
  · intro j
    cases j using Fin.lastCases with
    | last =>
      have next := run ⟨i+s,by omega⟩
      have ends : (⟨i+s+1,by omega⟩ : Fin (k+1)) = ⟨i+d,by omega⟩ := Fin.ext (by change i+s+1 = i+d; omega)
      rw [fin_last_next]
      change edge (vertex ⟨i+s,by omega⟩) (vertex ⟨i,by omega⟩)
      change edge (vertex ⟨i+s,by omega⟩) (vertex ⟨i+s+1,by omega⟩) at next
      rwa [ends,← he] at next
    | cast j =>
      rw [Fin.coeSucc_eq_succ]
      exact run ⟨i+j.val,by omega⟩

variable [Fintype X]

private def walkLengths (edge : X → X → Prop) (u : X) : Finset ℕ :=
  (Finset.range (Fintype.card X)).filter (fun k =>
    ∃ vertex : Fin (k+1) → X, WalkOf edge k vertex ∧ vertex (Fin.last k) = u)

private theorem zero_walk (edge : X → X → Prop) (u : X) : 0 ∈ walkLengths edge u := by
  have pos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨u⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr pos,fun _ => u,fun i => i.elim0,rfl⟩

/-- A natural-number order realized by the longest path ending at each
vertex. The proof of strict increase uses the exclusion of simple cycles. -/
def forwardOrder (edge : X → X → Prop) (u : X) : ℕ :=
  (walkLengths edge u).max' ⟨0,zero_walk edge u⟩

theorem forwardOrder_bound (edge : X → X → Prop) (u : X) :
    forwardOrder edge u < Fintype.card X :=
  Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem (walkLengths edge u) _)).1

/-- Appendix A.5. The finite quotient can use this as its topological order. -/
theorem forwardOrder_lt
    (noCycle : ∀ s (v : Fin (s+1) → X), Function.Injective v → (∀ i, edge (v i) (v (i+1))) → False)
    {u v : X} (he : edge u v) : forwardOrder edge u < forwardOrder edge v := by
  let k := forwardOrder edge u
  have h : k ∈ walkLengths edge u := Finset.max'_mem (walkLengths edge u) ⟨0,zero_walk edge u⟩
  obtain ⟨_,xs,run,ends⟩ := Finset.mem_filter.mp h
  let ys : Fin (k+2) → X := Fin.snoc (α:=fun _ => X) xs v
  have more : WalkOf edge (k+1) ys := by
    intro i
    cases i using Fin.lastCases with
    | last =>
      change edge (Fin.snoc (α:=fun _ => X) xs v (Fin.castSucc (Fin.last k)))
        (Fin.snoc (α:=fun _ => X) xs v (Fin.succ (Fin.last k)))
      rw [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last,ends]
      exact he
    | cast i =>
      change edge (Fin.snoc (α:=fun _ => X) xs v i.castSucc.castSucc) (Fin.snoc (α:=fun _ => X) xs v i.castSucc.succ)
      rw [← Fin.castSucc_succ,Fin.snoc_castSucc,Fin.snoc_castSucc]
      exact run i
  have injective := walk_injective noCycle more
  have bounded := Fintype.card_le_of_injective ys injective
  rw [Fintype.card_fin] at bounded
  have mem : k+1 ∈ walkLengths edge v := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),ys,more,Fin.snoc_last (α:=fun _ => X) _ _⟩
  exact Finset.le_max' _ _ mem

end FiniteGraph
end HirschJournal.FiniteNames
