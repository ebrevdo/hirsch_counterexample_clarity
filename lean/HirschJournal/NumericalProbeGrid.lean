import HirschJournal.NativeOrderedStates
import Mathlib.Data.Rat.Lemmas

/-!
# Uniform layers for the rational probes (§5)

The ordered sites are separated by rational boundaries. Clearing the
finitely many denominators and leaving three integer layers per unit
puts every original probe in the interior of its assigned site.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.NativeStates

variable {P : Type} [Fintype P] {L : ℕ}

/-- A physical probe placement on a finite uniform grid, with the
site assigned to every probe verified. -/
structure ProbeGrid (probe : P → ℚ) (site : P → Fin L) (positive : 0 < L) where
  n : ℕ
  grid : OrderedGrid L n
  layer : P → Fin (n+1)
  assign : ∀ p, grid.microSite positive (layer p) = some (site p)
  start : ℚ
  step : ℚ
  stepPos : 0 < step
  time : ∀ p, probe p = start + step * (layer p).val

private theorem clear_denominators {I : Type} [Fintype I] (x : I → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ z : I → ℤ, ∀ i, (d : ℚ) * x i = z i := by
  classical
  let d := ∏ i, (x i).den
  have pos : 0 < d := Finset.prod_pos (fun i _ => Rat.pos (x i))
  have one (i) : ∃ z : ℤ, (d : ℚ) * x i = z := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    change d = (x i).den * k at hk
    use (k : ℤ) * (x i).num
    calc
      (d : ℚ) * x i = (d : ℚ) * ((x i).num / ((x i).den : ℚ)) :=
        congrArg (fun a : ℚ => (d : ℚ) * a) (x i).num_div_den.symm
      _ = ↑((k : ℤ) * (x i).num) := by
        rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        have hn : ((x i).den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_ne_zero (x i))
        field_simp
  choose z hz using one
  exact ⟨d,pos,z,hz⟩

/-- Build the actual manuscript grid for arbitrary finite rational probe
sets placed strictly between ordered rational boundaries. -/
theorem exists_probe_grid (positive : 0 < L) (probe : P → ℚ) (site : P → Fin L)
    (border : Fin (L+1) → ℚ) (ordered : StrictMono border)
    (inside : ∀ p, border (site p).castSucc < probe p ∧ probe p < border (site p).succ) :
    Nonempty (ProbeGrid probe site positive) := by
  classical
  let x : Fin (L+1) ⊕ P → ℚ := Sum.elim border probe
  obtain ⟨d,hd,z,hz⟩ := clear_denominators x
  have dpos : (0 : ℚ) < d := by exact_mod_cast hd
  have reflect {i j} (h : x i < x j) : z i < z j := by
    have mult := mul_lt_mul_of_pos_left h dpos
    rw [hz i,hz j] at mult
    exact_mod_cast mult
  let start : Fin (L+1) ⊕ P := .inl 0
  have nonneg (i : Fin (L+1) ⊕ P) : 0 ≤ z i-z start := by
    have base : x start ≤ x i := by
      cases i with
      | inl j => exact ordered.monotone (Fin.zero_le j)
      | inr p => exact (ordered.monotone (Fin.zero_le (site p).castSucc)).trans (inside p).1.le
    have mult := mul_le_mul_of_nonneg_left base dpos.le
    rw [hz start,hz i] at mult
    exact sub_nonneg.mpr (by exact_mod_cast mult)
  let number (i : Fin (L+1) ⊕ P) := 3*(z i-z start).toNat
  have castNumber (i) : (number i : ℤ) = 3*(z i-z start) := by
    simp only [number,Nat.cast_mul,Nat.cast_ofNat,Int.toNat_of_nonneg (nonneg i)]
  have spaced {i j} (lt : x i < x j) : number i+3 ≤ number j := by
    have zlt := reflect lt
    have left := castNumber i
    have right := castNumber j
    omega
  let boundary (i : ℕ) := if hi : i < L+1 then number (.inl ⟨i,hi⟩) else 0
  have atIndex (i : Fin (L+1)) : boundary i.val = number (.inl i) := by
    exact dite_eq_left i.isLt
  let N := number (.inl (Fin.last L))
  have length : 0 < N := by
    have ht : x start < x (.inl (Fin.last L)) := ordered (by change 0 < L; exact positive)
    have dist := spaced ht
    omega
  have atStart : boundary 0 = number start := atIndex (0 : Fin (L+1))
  have atLast : boundary L = N := atIndex (Fin.last L)
  let grid : OrderedGrid L (N-1) := {
    boundary := boundary
    first := by rw [atStart]; simp [number,start]
    last := by rw [atLast]; omega
    widths := by
      intro i hi
      let s : Fin L := ⟨i,hi⟩
      change boundary s.castSucc.val + 3 ≤ boundary s.succ.val
      rw [atIndex,atIndex]
      exact spaced (ordered (by change i < i+1; omega)) }
  have startPad (p) : boundary (site p).val + 3 ≤ number (.inr p) := by
    have equal : boundary (site p).val = number (.inl (site p).castSucc) :=
      atIndex (site p).castSucc
    rw [equal]
    exact spaced (inside p).1
  have endPad (p) : number (.inr p)+3 ≤ boundary ((site p).val+1) := by
    have equal : boundary ((site p).val+1) = number (.inl (site p).succ) :=
      atIndex (site p).succ
    rw [equal]
    exact spaced (inside p).2
  have valid (p) : number (.inr p) ≤ N-1 := by
    have b := grid.boundary_le (a := (site p).val+1) (b := L) (site p).isLt (le_refl L)
    change boundary ((site p).val+1) ≤ boundary L at b
    rw [atLast] at b
    have he := endPad p
    change boundary ((site p).val+1) ≤ N at b
    omega
  let layer (p) : Fin ((N-1)+1) := ⟨number (.inr p),by have h := valid p; omega⟩
  have assign (p) : grid.microSite positive (layer p) = some (site p) := by
    have ht : grid.owner positive (layer p) = site p := by
      have own := grid.owner_bounds positive (valid p)
      have head := startPad p
      have tail := endPad p
      let a := grid.owner positive (number (.inr p))
      apply Fin.ext
      change a.val = (site p).val
      by_contra ne
      rcases lt_or_gt_of_ne ne with west | east
      · have b := grid.boundary_le (a := a.val+1) (b := (site p).val) (by omega) (site p).isLt.le
        change boundary (a.val+1) ≤ boundary (site p).val at b
        change boundary a.val ≤ number (.inr p) ∧ number (.inr p) < boundary (a.val+1) at own
        omega
      · have b := grid.boundary_le (a := (site p).val+1) (b := a.val) (by omega) a.isLt.le
        change boundary ((site p).val+1) ≤ boundary a.val at b
        change boundary a.val ≤ number (.inr p) ∧ number (.inr p) < boundary (a.val+1) at own
        omega
    unfold OrderedGrid.microSite
    rw [ht]
    have interior : (layer p).val ≤ N-1 ∧
        grid.boundary (site p).val < (layer p).val ∧
        (layer p).val+1 < grid.boundary ((site p).val+1) := by
      change number (.inr p) ≤ N-1 ∧ boundary (site p).val < number (.inr p) ∧
        number (.inr p)+1 < boundary ((site p).val+1)
      have first := startPad p
      have last := endPad p
      exact ⟨valid p,by omega,by omega⟩
    exact ite_eq_left interior
  refine ⟨⟨N-1,grid,layer,assign,border 0,1/(3*d),by positivity,fun p => ?_⟩⟩
  have hNat : (number (.inr p) : ℚ) = 3 * ((z (.inr p) : ℚ) - z start) := by
    exact_mod_cast castNumber (.inr p)
  change probe p = border 0 + (1/(3*(d : ℚ)))*(number (.inr p) : ℚ)
  have hA := hz (.inr p)
  have hB := hz start
  change (d : ℚ) * probe p = z (.inr p) at hA
  change (d : ℚ) * border 0 = z start at hB
  rw [hNat,← hA,← hB]
  field_simp
  ring

/-- Finite, nonempty rational probe sets in strictly ordered sites give
their own rational separators and hence have a uniform grid. -/
theorem exists_grid_of_ordered_sites (positive : 0 < L) (probe : P → ℚ) (site : P → Fin L)
    (allSites : Function.Surjective site) (ordered : ∀ p q, site p < site q → probe p < probe q) :
    Nonempty (ProbeGrid probe site positive) := by
  classical
  let points (i : Fin L) := Finset.univ.filter (fun p => site p = i)
  have has (i : Fin L) : (points i).Nonempty := by
    obtain ⟨p,hp⟩ := allSites i
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  let left (i : Fin L) := (points i).inf' (has i) probe
  let right (i : Fin L) := (points i).sup' (has i) probe
  have member (p : P) : p ∈ points (site p) := by simp [points]
  have low (p : P) : left (site p) ≤ probe p := Finset.inf'_le probe (member p)
  have high (p : P) : probe p ≤ right (site p) := Finset.le_sup' probe (member p)
  have memSite (p : P) (i : Fin L) (hp : p ∈ points i) : site p = i :=
    (Finset.mem_filter.mp hp).2
  have own (i : Fin L) : left i ≤ right i := by
    obtain ⟨p,rfl⟩ := allSites i
    exact (low p).trans (high p)
  have across {i j : Fin L} (h : i < j) : right i < left j := by
    apply (Finset.lt_inf'_iff _).mpr
    intro q hq
    apply (Finset.sup'_lt_iff _).mpr
    intro p hp
    apply ordered
    rw [memSite p i hp,memSite q j hq]
    exact h
  let border (u : Fin (L+1)) : ℚ :=
    if _zero : u.val = 0 then left ⟨0,positive⟩ - 1
    else if _last : u.val = L then right ⟨L-1,by omega⟩ + 1
    else (right ⟨u.val-1,by omega⟩ + left ⟨u.val,by omega⟩)/2
  have lowBorder (i : Fin L) : border i.castSucc < left i := by
    by_cases zero : i.val = 0
    · have hi : i = ⟨0,positive⟩ := Fin.ext zero
      have b : border i.castSucc = left ⟨0,positive⟩-1 := by
        dsimp only [border, Fin.val_castSucc]
        rw [dite_eq_left zero]
      rw [b,hi]
      linarith
    · have neg : i.val ≠ L := by have h := i.isLt; omega
      have borderVal : border i.castSucc = (right ⟨i.val-1,by have h := i.isLt; omega⟩ + left i)/2 := by
        dsimp only [border, Fin.val_castSucc]
        rw [dite_eq_right zero, dite_eq_right neg]
      have rel : (⟨i.val-1,by have h := i.isLt; omega⟩ : Fin L) < i := by
        change i.val-1 < i.val
        omega
      rw [borderVal]
      linarith [across rel]
  have highBorder (i : Fin L) : right i < border i.succ := by
    have nzero : i.val+1 ≠ 0 := Nat.succ_ne_zero _
    by_cases last : i.val+1 = L
    · have hi : i = ⟨L-1,by omega⟩ := Fin.ext (by
        change i.val = L-1
        omega)
      have borderVal : border i.succ = right i + 1 := by
        dsimp only [border, Fin.val_succ]
        rw [dite_eq_right nzero,dite_eq_left last]
        exact congrArg (fun j : Fin L => right j+1) hi.symm
      rw [borderVal]
      linarith
    · have below : i.val+1 < L := by have h := i.isLt; omega
      have borderVal : border i.succ = (right i + left ⟨i.val+1,below⟩)/2 := by
        dsimp only [border, Fin.val_succ]
        rw [dite_eq_right nzero,dite_eq_right last]
        exact congrArg (fun j : Fin L => (right j + left ⟨i.val+1,below⟩)/2)
          (Fin.ext (Nat.add_sub_cancel i.val 1))
      have rel : i < (⟨i.val+1,below⟩ : Fin L) := Nat.lt_succ_self _
      rw [borderVal]
      linarith [across rel]
  have increasing : StrictMono border := Fin.strictMono_iff_lt_succ.mpr fun i =>
    (lowBorder i).trans_le ((own i).trans (highBorder i).le)
  exact exists_probe_grid positive probe site border increasing fun p =>
    ⟨(lowBorder (site p)).trans_le (low p),(high p).trans_lt (highBorder (site p))⟩

end HirschJournal.NativeStates
