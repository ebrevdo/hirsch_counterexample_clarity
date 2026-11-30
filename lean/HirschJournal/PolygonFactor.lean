import HirschJournal.PaddingFacets
import Mathlib.Data.Fin.VecNotation

/-!
# The rational polygon for product padding (Appendix B)

There are n lower edges between consecutive points on the parabola and one
upper chord. Within each vertical strip the polygon lies between the lower
edge of that strip and the upper chord. This also proves its vertex list complete.
-/

noncomputable section

open Set AffineMap HirschNative

namespace HirschJournal.PolygonFactor

abbrev Plane := Fin 2 → ℝ

/-- The last row is the upper chord; each other row is a lower edge. -/
def rows (n : ℕ) : Halfspaces Plane (Option (Fin n)) where
  normal
    | none => (n:ℝ) • LinearMap.proj 0 - LinearMap.proj 1
    | some i => LinearMap.proj 1 - (2*(i.val:ℝ)+1) • LinearMap.proj 0
  bound
    | none => 0
    | some i => -(i.val:ℝ)*(i.val+1)

def node {n : ℕ} (j : Fin (n+1)) : Plane := ![(j.val:ℝ),(j.val:ℝ)^2]

private theorem upper_eval {n : ℕ} (p : Plane) : (rows n).normal none p = (n:ℝ)*p 0-p 1 := rfl

private theorem lower_eval {n : ℕ} (i : Fin n) (p : Plane) :
    (rows n).normal (some i) p = p 1-(2*(i.val:ℝ)+1)*p 0 := rfl

theorem mem_body {n : ℕ} {p : Plane} : p ∈ (rows n).body ↔
    p 1 ≤ (n:ℝ)*p 0 ∧ ∀ i : Fin n, (2*(i.val:ℝ)+1)*p 0-(i.val:ℝ)*(i.val+1) ≤ p 1 := by
  constructor
  · intro h
    exact ⟨sub_nonneg.mp (h none),fun i => by have l := h (some i); rw [lower_eval] at l; change -_ * _ ≤ _ at l; linarith⟩
  · rintro ⟨upper,lower⟩ (_|i)
    · exact sub_nonneg.mpr upper
    · change -(i.val:ℝ)*(i.val+1) ≤ p 1-(2*(i.val:ℝ)+1)*p 0
      linarith [lower i]

theorem node_mem {n : ℕ} (j : Fin (n+1)) : node j ∈ (rows n).body := by
  rw [mem_body]
  change (j.val:ℝ)^2 ≤ n*(j.val:ℝ) ∧ _
  have high : (j.val:ℝ) ≤ n := by exact_mod_cast (show j.val ≤ n by omega)
  constructor
  · nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.val) (sub_nonneg.mpr high)]
  · intro i
    change (2*(i.val:ℝ)+1)*(j.val:ℝ)-(i.val:ℝ)*(i.val+1) ≤ (j.val:ℝ)^2
    rcases le_or_gt j.val i.val with le|gt
    · have h₁ : (j.val:ℝ) ≤ i.val := by exact_mod_cast le
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ (i.val:ℝ)+1-j.val by linarith)]
    · have h₁ : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast gt
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ (j.val:ℝ)-i.val by linarith)]

/-- The two endpoints of a lower edge and the two endpoints of the upper
chord, in the integer indexing of the vertices. -/
def incident {n : ℕ} (j : Fin (n+1)) : Option (Fin n) → Prop
  | none => j.val=0 ∨ j.val=n
  | some i => j.val=i.val ∨ j.val=i.val+1

theorem node_tight {n : ℕ} (j : Fin (n+1)) (r : Option (Fin n)) :
    (rows n).normal r (node j) = (rows n).bound r ↔ incident j r := by
  cases r with
  | none =>
    change (n:ℝ)*j.val-(j.val:ℝ)^2=0 ↔ j.val=0 ∨ j.val=n
    rw [show (n:ℝ)*j.val-(j.val:ℝ)^2 = (j.val:ℝ)*(n-j.val) by ring,mul_eq_zero,sub_eq_zero]
    norm_cast
    tauto
  | some i =>
    change (j.val:ℝ)^2-(2*(i.val:ℝ)+1)*j.val = -(i.val:ℝ)*(i.val+1) ↔ _
    rw [← sub_eq_zero,show (j.val:ℝ)^2-(2*(i.val:ℝ)+1)*j.val - (-(i.val:ℝ)*(i.val+1)) =
      ((j.val:ℝ)-i.val)*((j.val:ℝ)-((i.val:ℝ)+1)) by ring,mul_eq_zero,sub_eq_zero,sub_eq_zero]
    exact_mod_cast (Iff.rfl : (j.val=i.val ∨ j.val=i.val+1) ↔ incident j (some i))

theorem witnesses (n : ℕ) (hn : 2 ≤ n) : PaddingFacets.Witnesses (rows n) := by
  let atIndex (i : ℕ) (hi : i ≤ n) : Fin (n+1) := ⟨i,by omega⟩
  have provide (r : Option (Fin n)) (j : Fin (n+1)) (hit : incident j r) :
      node j ∈ PaddingFacets.wall (rows n) r := ⟨node_mem j,(node_tight j r).mpr hit⟩
  apply PaddingFacets.witnesses_of_separation
  · exact ⟨node (atIndex 0 (Nat.zero_le _)),node_mem _⟩
  · intro r
    suffices h : ∃ j, ¬incident j r by
      obtain ⟨j,miss⟩ := h
      exact ⟨node j,node_mem j,fun hit => miss ((node_tight j r).mp hit)⟩
    cases r with
    | none => exact ⟨atIndex 1 (by omega),by change ¬(1=0 ∨ 1=n); omega⟩
    | some i =>
      by_cases z : i.val=0
      · exact ⟨atIndex n le_rfl,by change ¬(n=i.val ∨ n=i.val+1); omega⟩
      · exact ⟨atIndex 0 (Nat.zero_le _),by change ¬(0=i.val ∨ 0=i.val+1); omega⟩
  · intro r
    rcases r with _|i
    · exact ⟨_,provide _ (atIndex 0 (Nat.zero_le _)) (Or.inl rfl)⟩
    · exact ⟨_,provide _ i.castSucc (Or.inl rfl)⟩
  · intro r t ne
    suffices h : ∃ j, incident j r ∧ ¬incident j t by
      obtain ⟨j,hit,miss⟩ := h
      exact ⟨node j,provide _ _ hit,fun eq => miss ((node_tight j t).mp eq)⟩
    cases r with
    | none =>
      cases t with
      | none => contradiction
      | some i =>
        by_cases z : i.val=0
        · exact ⟨atIndex n le_rfl,Or.inr rfl,by change ¬(n=i.val ∨ n=i.val+1); omega⟩
        · exact ⟨atIndex 0 (Nat.zero_le _),Or.inl rfl,by change ¬(0=i.val ∨ 0=i.val+1); omega⟩
    | some i =>
      cases t with
      | none =>
        by_cases z : i.val=0
        · exact ⟨i.succ,Or.inr rfl,by change ¬(i.val+1=0 ∨ i.val+1=n); omega⟩
        · exact ⟨i.castSucc,Or.inl rfl,by change ¬(i.val=0 ∨ i.val=n); omega⟩
      | some j =>
        have idx : i.val ≠ j.val := fun e => ne (congrArg some (Fin.ext e.symm))
        by_cases old : i.val=j.val+1
        · exact ⟨i.succ,Or.inr rfl,by change ¬(i.val+1=j.val ∨ i.val+1=j.val+1); omega⟩
        · exact ⟨i.castSucc,Or.inl rfl,by change ¬(i.val=j.val ∨ i.val=j.val+1); omega⟩


/-- Comparing the first and last lower edges to the upper chord confines
the horizontal coordinate to [0,n]. -/
private theorem horizontal {n : ℕ} (hn : 2 ≤ n) {p : Plane} (feasible : p ∈ (rows n).body) :
    0 ≤ p 0 ∧ p 0 ≤ n := by
  obtain ⟨upper,lower⟩ := mem_body.mp feasible
  let first : Fin n := ⟨0,by omega⟩
  let last : Fin n := ⟨n-1,by omega⟩
  have lf := lower first
  have lr := lower last
  have hi : (last.val:ℝ) = (n:ℝ)-1 := by
    change ((n-1:ℕ):ℝ) = _
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  rw [hi] at lr
  have start : p 0 ≤ p 1 := by simpa [first] using lf
  have positive : 0 < (n:ℝ)-1 := sub_pos.mpr (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (by exact_mod_cast hn))
  refine ⟨nonneg_of_mul_nonneg_left (b:=((n:ℝ)-1)) ?_ positive,
    sub_nonneg.mp (nonneg_of_mul_nonneg_left (b:=((n:ℝ)-1)) ?_ positive)⟩
  · nlinarith
  · nlinarith

/-- A point vertically between two points of a convex set also belongs. -/
private theorem vertical {S : Set Plane} (cv : Convex ℝ S) {x lo y hi : ℝ}
    (a : ![x,lo] ∈ S) (b : ![x,hi] ∈ S) (ly : lo ≤ y) (yh : y ≤ hi) : ![x,y] ∈ S := by
  rcases (ly.trans yh).eq_or_lt with equal|less
  · have eq := le_antisymm ly (equal ▸ yh)
    simpa only [eq] using a
  let t := (y-lo)/(hi-lo)
  have den : 0 < hi-lo := sub_pos.mpr less
  have t01 : t ∈ Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr ly) den.le,
    (div_le_one den).mpr (by linarith)⟩
  have inS := cv.segment_subset a b (lineMap_mem_segment ℝ _ _ t01)
  have eq : lineMap ![x,lo] ![x,hi] t = ![x,y] := by
    funext i
    fin_cases i <;> simp [lineMap_apply_module,Pi.add_apply,smul_eq_mul,t]
    · ring
    · field_simp; ring
  exact eq ▸ inS

/-- In the strip between i and i+1 the lower edge is their chord. The
upper chord joins the two ends of the entire list. -/
theorem hull_nodes (n : ℕ) (hn : 2 ≤ n) : convexHull ℝ (range (@node n)) = (rows n).body := by
  apply Subset.antisymm (convexHull_min (by rintro _ ⟨i,rfl⟩; exact node_mem i) (rows n).convex_body)
  intro p hp
  let x := p 0
  let y := p 1
  obtain ⟨lo,hi⟩ := horizontal hn hp
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨i,low,high⟩ : ∃ i : Fin n, (i.val:ℝ) ≤ x ∧ x ≤ (i.val:ℝ)+1 := by
    rcases lt_or_eq_of_le hi with lt|eq
    · refine ⟨⟨⌊x⌋₊,(Nat.floor_lt (by exact lo)).mpr lt⟩,Nat.floor_le lo,(Nat.lt_floor_add_one x).le⟩
    · refine ⟨⟨n-1,by omega⟩,?_,?_⟩ <;>
        dsimp [x] <;> rw [eq,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] <;> linarith
  let S := convexHull ℝ (range (@node n))
  have cv : Convex ℝ S := convex_convexHull _ _
  have member (j : Fin (n+1)) : node j ∈ S := subset_convexHull _ _ (mem_range_self j)
  let L := (2*(i.val:ℝ)+1)*x-(i.val:ℝ)*(i.val+1)
  have lowerPt : ![x,L] ∈ S := by
    have t01 : x-(i.val:ℝ) ∈ Icc 0 1 := ⟨sub_nonneg.mpr low,by linarith⟩
    have seg := cv.segment_subset (member i.castSucc) (member i.succ) (lineMap_mem_segment ℝ _ _ t01)
    have eq : lineMap (node i.castSucc) (node i.succ) (x-i.val) = ![x,L] := by
      funext j
      fin_cases j <;> simp [node,L,lineMap_apply_module,Pi.add_apply,smul_eq_mul] <;> ring
    exact eq ▸ seg
  have upperPt : ![x,(n:ℝ)*x] ∈ S := by
    have t01 : x/(n:ℝ) ∈ Icc 0 1 := ⟨div_nonneg lo pos.le,(div_le_one pos).mpr hi⟩
    have seg := cv.segment_subset (member 0) (member (Fin.last n)) (lineMap_mem_segment ℝ _ _ t01)
    have eq : lineMap (node (0:Fin (n+1))) (node (Fin.last n)) (x/n) = ![x,(n:ℝ)*x] := by
      funext j
      fin_cases j <;> simp [node,lineMap_apply_module,Pi.add_apply,smul_eq_mul] <;> field_simp
    exact eq ▸ seg
  have result := vertical cv lowerPt upperPt ((mem_body.mp hp).2 i) (mem_body.mp hp).1
  have same : ![x,y] = p := by funext j; fin_cases j <;> rfl
  exact same ▸ result

theorem vertex_is_node {n : ℕ} (hn : 2 ≤ n) {x : Plane} (vertex : x ∈ (rows n).body.extremePoints ℝ) :
    ∃ i : Fin (n+1), node i = x := by
  rw [← hull_nodes n hn] at vertex
  exact (extremePoints_convexHull_subset (𝕜 := ℝ) (A := range (@node n)) vertex : x ∈ range (@node n))

theorem compact (n : ℕ) (hn : 2 ≤ n) : IsCompact (rows n).body := by
  rw [← hull_nodes n hn]
  exact (finite_range (@node n)).isCompact_convexHull ℝ

theorem dimension (n : ℕ) (hn : 2 ≤ n) : Module.finrank ℝ (vectorSpan ℝ (rows n).body) = 2 := by
  rw [PaddingFacets.full_span _ (witnesses n hn),finrank_top]
  simp

theorem facet_count (n : ℕ) (hn : 2 ≤ n) :
    (Halfspaces.geometricFacets (rows n).body).ncard = n+1 := by
  rw [PaddingFacets.facet_count _ (witnesses n hn)]
  simp

theorem rational {n : ℕ} (hn : 2 ≤ n) {x : Plane} (vertex : x ∈ (rows n).body.extremePoints ℝ)
    (i : Fin 2) : ∃ q : ℚ, (q:ℝ) = x i := by
  obtain ⟨j,rfl⟩ := vertex_is_node hn vertex
  fin_cases i
  · exact ⟨j.val,by simp [node]⟩
  · exact ⟨(j.val:ℚ)^2,by simp [node]⟩

theorem simple {n : ℕ} (hn : 2 ≤ n) {x : Plane} (vertex : x ∈ (rows n).body.extremePoints ℝ) :
    {F ∈ Halfspaces.geometricFacets (rows n).body | x ∈ F}.ncard = 2 := by
  obtain ⟨j,rfl⟩ := vertex_is_node hn vertex
  rw [PaddingFacets.incident_count _ (witnesses n hn) _ vertex.1]
  have tight : {r | (rows n).normal r (node j) = (rows n).bound r} = {r | incident j r} :=
    Set.ext fun r => node_tight j r
  rw [tight]
  by_cases first : j.val=0
  · let i : Fin n := ⟨0,by omega⟩
    have eq : {r | incident j r} = {none,some i} := by
      ext r
      cases r with
      | none => simp [incident,first]
      | some r =>
        simp only [Set.mem_ofPred_eq,incident,Set.mem_insert_iff,Set.mem_singleton_iff,Option.some.injEq]
        simp [Fin.ext_iff,i,first,eq_comm]
    rw [eq,Set.ncard_pair (by simp)]
  · let left : Fin n := ⟨j.val-1,by omega⟩
    by_cases last : j.val=n
    · have eq : {r | incident j r} = {none,some left} := by
        ext r
        cases r with
        | none => simp [incident,last]
        | some r =>
          have lt := r.isLt
          simp only [Set.mem_ofPred_eq,incident,Set.mem_insert_iff,Set.mem_singleton_iff,Option.some.injEq]
          simp [Fin.ext_iff,left]
          omega
      rw [eq,Set.ncard_pair (by simp)]
    · let right : Fin n := ⟨j.val,by omega⟩
      have eq : {r | incident j r} = {some left,some right} := by
        ext r
        cases r with
        | none => simp [incident,first,last]
        | some r =>
          simp only [Set.mem_ofPred_eq,incident,Set.mem_insert_iff,Set.mem_singleton_iff,Option.some.injEq,Fin.ext_iff]
          change (j.val=r.val ∨ j.val=r.val+1) ↔ (r.val=j.val-1 ∨ r.val=j.val)
          omega
      have ne : some left ≠ some right := by
        intro h
        have l := congrArg Fin.val (Option.some.inj h)
        change j.val-1=j.val at l
        omega
      rw [eq,Set.ncard_pair ne]

end HirschJournal.PolygonFactor

