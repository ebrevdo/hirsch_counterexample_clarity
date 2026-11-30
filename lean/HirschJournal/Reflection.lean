import HirschJournal.TerminalSwitch

/-!
# Appendix A.1 and A.4. Reflection of the previous direction

Changing geographical orientation reflects sites and shore types. It
preserves the graph of moves, the charged keys, and the per-site budget.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking.Board

variable {V : Type} {slots : ℕ} (G : Board V slots) {count : ℕ}

/-- Reflect a board whose layer labels lie between zero and `3*count−1`. -/
def reflect (bound : ∀ u, G.layer u < 3 * count) : Board V slots where
  layer u := 3*count-1-G.layer u
  rank := G.rank
  basic u d := G.basic u (!d)
  candidate u d k := G.candidate u (!d) k
  east := by
    intro u v h
    change G.basic u false = some v at h
    have move := G.west h
    have h₁ := bound u
    have h₂ := bound v
    omega
  west := by
    intro u v h
    change G.basic u true = some v at h
    have move := G.east h
    have h₁ := bound u
    have h₂ := bound v
    omega
  basic_rank := fun h => G.basic_rank h
  candidate_shape := by
    intro u d k v h
    have old := G.candidate_shape h
    refine ⟨?_,congrArg (fun z => 3*count-1-z) old.2.1,old.2.2⟩
    have middle := old.1
    have h₁ := bound u
    omega
  candidate_rank := fun h hn => G.candidate_rank h hn
  both_or_neither := fun u => (G.both_or_neither u).symm

theorem reflect_site (bound : ∀ u, G.layer u < 3 * count) (u : V) :
    (G.reflect bound).site u = count-1-G.site u := by
  have h := bound u
  change (3*count-1-G.layer u)/3 = count-1-G.layer u/3
  omega

def mirrorArea (count : ℕ) (area : Set ℕ) : Set ℕ := {s | s < count ∧ count-1-s ∈ area}

theorem reflect_inside (bound : ∀ u, G.layer u < 3 * count) (area : Set ℕ) (u : V) :
    (G.reflect bound).site u ∈ mirrorArea count area ↔ G.site u ∈ area := by
  change (G.reflect bound).site u < count ∧ count-1-(G.reflect bound).site u ∈ area ↔ G.site u ∈ area
  rw [G.reflect_site bound]
  have lt : G.site u < count := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3)).mpr
    (by simpa [mul_comm] using bound u)
  have eq : count-1-(count-1-G.site u) = G.site u := by omega
  have valid : count-1-G.site u < count := by omega
  rw [eq]
  exact and_iff_right valid

/-- Reflecting a block inside the board gives the interval with reflected
endpoints. The reflected block has no sites outside the board. -/
theorem mirrorArea_Ico {lo hi count : ℕ} (ordered : lo ≤ hi) (fits : hi ≤ count) :
    mirrorArea count (Set.Ico lo hi) = Set.Ico (count-hi) (count-lo) := by
  ext s
  change (s < count ∧ lo ≤ count-1-s ∧ count-1-s < hi) ↔ count-hi ≤ s ∧ s < count-lo
  omega

def flipStep (move : Step V) : Step V := {move with direction := !move.direction}

@[simp] theorem flip_direction (m : Step V) : (flipStep m).direction = !m.direction := rfl

theorem reflect_valid (bound : ∀ u, G.layer u < 3 * count) (m : Step V) :
    (G.reflect bound).valid (flipStep m) ↔ G.valid m := by
  simp only [valid,reflect,flipStep,Bool.not_not]

theorem reflect_charge (bound : ∀ u, G.layer u < 3 * count) (live : V → Prop) (m : Step V) :
    (G.reflect bound).charge live (flipStep m) = G.charge live m := by
  have he : (G.reflect bound).flagged live (flipStep m).source (flipStep m).direction ↔
      G.flagged live m.source m.direction := by simp only [flagged,reflect,flipStep,Bool.not_not]
  by_cases h : G.flagged live m.source m.direction
  · unfold charge
    rw [ite_eq_left (he.mpr h), ite_eq_left h]
    change G.basic m.source (!(!m.direction)) = G.basic m.source m.direction
    rw [Bool.not_not]
  · unfold charge
    rw [ite_eq_right (mt he.mp h), ite_eq_right h]

theorem reflect_charges (bound : ∀ u, G.layer u < 3 * count) (live : V → Prop) (path : List (Step V)) :
    (G.reflect bound).charges live (path.map flipStep) = G.charges live path := by
  simp only [charges,List.filterMap_map,Function.comp_def,G.reflect_charge bound]

variable {G} {u v : V} {area : Set ℕ} {path : List (Step V)} {d : Bool}

theorem Walk.reflect (h : G.Walk area u path v) (bound : ∀ x, G.layer x < 3*count) :
    (G.reflect bound).Walk (mirrorArea count area) u (path.map flipStep) v := by
  induction h with
  | stop => exact .stop _
  | @next m steps last hi valid ht ih =>
    exact .next (m := flipStep m) ((G.reflect_inside bound area m.source).mpr hi) ((G.reflect_valid bound m).mpr valid) ih

theorem Spine.reflect (h : G.Spine area d u path v) (bound : ∀ x, G.layer x < 3*count) :
    (G.reflect bound).Spine (mirrorArea count area) (!d) u (path.map flipStep) v := by
  induction h with
  | stop => exact .stop _
  | @next m steps last hin hd hb ht ih =>
    exact .next (m := flipStep m) ((G.reflect_inside bound area m.source).mpr hin) (congrArg Bool.not hd)
      (by change G.basic m.source (!(!d)) = some m.destination; rwa [Bool.not_not]) ih

private theorem reflect_leaf (bound : ∀ x, G.layer x < 3*count) (leaf : G.leaf u) : (G.reflect bound).leaf u := by
  change G.basic u false = none
  cases he : G.basic u false with
  | none => rfl
  | some v =>
    have present := (G.both_or_neither u).mpr (by simp [he])
    unfold Board.leaf at leaf
    simp [leaf] at present

private theorem reflect_shore (bound : ∀ x, G.layer x < 3*count) (hs : G.shore d u) : (G.reflect bound).shore (!d) u := by
  have hab := bound u
  cases d with
  | false =>
    change G.layer u % 3 = 0 at hs
    change (3*count-1-G.layer u)%3 = 2
    omega
  | true =>
    change G.layer u % 3 = 2 at hs
    change (3*count-1-G.layer u)%3 = 0
    omega

theorem Ends.reflect (h : G.Ends area d u) (bound : ∀ x, G.layer x < 3*count) :
    (G.reflect bound).Ends (mirrorArea count area) (!d) u := by
  rcases h with leaf | exit
  · exact Or.inl ⟨(G.reflect_inside bound area u).mpr leaf.1,reflect_leaf bound leaf.2⟩
  · exact Or.inr ⟨mt (G.reflect_inside bound area u).mp exit.1, reflect_shore bound exit.2⟩

/-- A bound that holds at all original sites also holds after reflection. -/
theorem reflect_cost_le (bound : ∀ x, G.layer x < 3*count) {b : ℕ}
    (cost : ∀ s, G.cost s path ≤ b) : ∀ s, (G.reflect bound).cost s (path.map flipStep) ≤ b := by
  intro s
  by_cases hs : s < count
  · have eq (m : Step V) : (G.reflect bound).site ((flipStep m).source) = s ↔ G.site m.source = count-1-s := by
      change (G.reflect bound).site m.source = s ↔ _
      rw [G.reflect_site bound]
      have hh : G.site m.source < count :=
        (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3)).mpr (by simpa [mul_comm] using bound m.source)
      omega
    unfold Board.cost
    rw [List.filter_map, List.length_map]
    simp_rw [Function.comp_def, eq]
    exact cost _
  · have h (m : Step V) : (G.reflect bound).site m.source ≠ s := by
      have lt : (G.reflect bound).site m.source < count := by
        rw [G.reflect_site bound]
        have pos : 0 < count := by have h := bound m.source; omega
        omega
      intro eq
      exact hs (eq ▸ lt)
    unfold Board.cost
    rw [List.filter_map]
    have empty : path.filter ((fun m => decide ((G.reflect bound).site m.source = s)) ∘ flipStep) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro m hm
      have same := of_decide_eq_true (List.mem_filter.mp hm).2
      exact h m same
    rw [empty]
    exact Nat.zero_le _

/-- Directional tests are transported through the exact layer reflection. -/
theorem DirectionalTest.reflect {e : ℕ} (h : G.DirectionalTest area d e u path)
    (bound : ∀ x, G.layer x < 3*count) :
    (G.reflect bound).DirectionalTest (mirrorArea count area) (!d) e u (path.map flipStep) := by
  obtain ⟨mid,last,pre,paid,rfl,start,rest,stop,hcost⟩ := h
  exact ⟨mid,last,pre.map flipStep,paid.map flipStep,List.map_append,start.reflect bound,rest.reflect bound,
    stop.reflect bound,reflect_cost_le bound hcost⟩

@[simp] theorem flipStep_twice (move : Step V) : flipStep (flipStep move) = move := by
  cases move
  simp [flipStep]

theorem Walk.unreflect (bound : ∀ x, G.layer x < 3*count)
    (h : (G.reflect bound).Walk (mirrorArea count area) u path v) : G.Walk area u (path.map flipStep) v := by
  induction h with
  | stop => exact .stop _
  | @next m steps last inside valid ht ih =>
    exact .next (m:=flipStep m) ((G.reflect_inside bound area m.source).mp inside)
      ((G.reflect_valid bound (flipStep m)).mp (by simpa only [flipStep_twice] using valid)) ih

theorem Spine.unreflect (bound : ∀ x, G.layer x < 3*count)
    (h : (G.reflect bound).Spine (mirrorArea count area) (!d) u path v) : G.Spine area d u (path.map flipStep) v := by
  induction h with
  | stop => exact .stop _
  | @next m steps last inside dir basic ht ih =>
    exact .next (m:=flipStep m) ((G.reflect_inside bound area m.source).mp inside)
      (by simpa only [flip_direction,Bool.not_not] using congrArg Bool.not dir)
      (by change G.basic m.source (!(!d)) = some m.destination at basic; rwa [Bool.not_not] at basic) ih

theorem Ends.unreflect (bound : ∀ x, G.layer x < 3*count)
    (h : (G.reflect bound).Ends (mirrorArea count area) (!d) u) : G.Ends area d u := by
  rcases h with ⟨inside,leaf⟩ | ⟨out,shore⟩
  · refine Or.inl ⟨(G.reflect_inside bound area u).mp inside,?_⟩
    change G.basic u false = none at leaf
    change G.basic u true = none
    cases he : G.basic u true with
    | none => rfl
    | some v =>
      have hh := (G.both_or_neither u).mp (by simp [he])
      simp [leaf] at hh
  · refine Or.inr ⟨mt (G.reflect_inside bound area u).mpr out,?_⟩
    have here := bound u
    cases d with
    | false =>
      change (3*count-1-G.layer u)%3 = 0 at shore
      change G.layer u%3 = 2
      omega
    | true =>
      change (3*count-1-G.layer u)%3 = 2 at shore
      change G.layer u%3 = 0
      omega

theorem unreflect_cost_le (bound : ∀ x, G.layer x < 3*count) {b : ℕ}
    (cost : ∀ s, (G.reflect bound).cost s path ≤ b) : ∀ s, G.cost s (path.map flipStep) ≤ b := by
  intro s
  have within (u : V) : G.site u < count :=
    (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3)).mpr (by simpa [mul_comm] using bound u)
  by_cases hs : s < count
  · have eq (m : Step V) : G.site (flipStep m).source = s ↔ (G.reflect bound).site m.source = count-1-s := by
      change G.site m.source = s ↔ _
      rw [G.reflect_site bound]
      have hw := within m.source
      omega
    unfold Board.cost
    rw [List.filter_map,List.length_map]
    simp_rw [Function.comp_def,eq]
    exact cost _
  · unfold Board.cost
    rw [List.filter_map,List.length_map]
    have empty : path.filter ((fun m => decide (G.site m.source = s)) ∘ flipStep) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro m hm
      have same := of_decide_eq_true (List.mem_filter.mp hm).2
      exact hs (same ▸ within m.source)
    rw [empty]
    exact Nat.zero_le _

theorem DirectionalTest.unreflect (bound : ∀ x, G.layer x < 3*count) {e : ℕ}
    (h : (G.reflect bound).DirectionalTest (mirrorArea count area) (!d) e u path) :
    G.DirectionalTest area d e u (path.map flipStep) := by
  obtain ⟨mid,last,pre,paid,rfl,start,rest,stop,hcost⟩ := h
  have hstart : (G.reflect bound).Spine (mirrorArea count area) (!(!d)) u pre mid := start
  exact ⟨mid,last,pre.map flipStep,paid.map flipStep,List.map_append,start.unreflect bound,rest.unreflect bound,
    stop.unreflect bound,unreflect_cost_le bound hcost⟩

/-- Reflection preserves whether a set of keys covers a test in the
opposite direction, with the same actual charged keys. -/
theorem directionCover_reflect (bound : ∀ x, G.layer x < 3*count) (live : V → Prop) (e : ℕ) (keys : Finset V) :
    G.directionCover area live d e u keys ↔ (G.reflect bound).directionCover (mirrorArea count area) live (!d) e u keys := by
  constructor
  · intro h p hp
    have same := G.reflect_charges bound live (p.map flipStep)
    have twice : (p.map flipStep).map flipStep = p := by
      rw [List.map_map,show (flipStep ∘ flipStep : Step V → Step V) = id from funext flipStep_twice,List.map_id]
    rw [twice] at same
    obtain ⟨g,hg,openKey⟩ := h _ (hp.unreflect bound)
    exact ⟨g,same.symm ▸ hg,openKey⟩
  · intro h p hp
    obtain ⟨g,hg,openKey⟩ := h _ (hp.reflect bound)
    exact ⟨g,G.reflect_charges bound live p ▸ hg,openKey⟩

end HirschJournal.Marking.Board
