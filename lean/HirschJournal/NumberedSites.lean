import HirschJournal.PhysicalEscape

/-!
# Physical site boundaries in the ordered hierarchy (§5.1, Appendix A.5)

At scale `a` each child comprises `children^a` successive fine sites.
The boundaries of these groups give the intervals used to construct and
expand the actual term board.
-/

noncomputable section
open Classical

namespace HirschJournal.NativeStates.TermLegs

variable {n children depth : ℕ} (hc : 0 < children) (grid : OrderedGrid (children^depth) n)

/-- The physical boundaries of the children in a numbered block. -/
def numberedBoundaries (a : Fin depth) (id : ℕ)
    (fits : (id+1)*children^(a.val+1) ≤ children^depth) :
    Boundaries (numberedBlock hc grid a id) := by
  let sub := children^a.val
  let len := children^(a.val+1)
  let base := id*children
  let w := numberedBlock hc grid a id
  let fine := grid.owner (pow_pos hc depth)
  let edge := fun s => grid.boundary ((base+s)*sub)
  have subpos : 0 < sub := pow_pos hc _
  have lenpos : 0 < len := pow_pos hc _
  have len_eq : len = children*sub := by simp [len,sub,pow_succ,Nat.mul_comm]
  have start_eq : base*sub = id*len := by simp [base,len_eq,Nat.mul_assoc]
  have end_eq : (base+children)*sub = (id+1)*len := by
    rw [Nat.add_mul,start_eq,← len_eq,Nat.add_mul,one_mul]
  have fields :
      w.lower = grid.boundary (id*len) ∧ w.upper = grid.boundary ((id+1)*len) - 1 ∧
      (∀ j, (w.child j).val = (fine j).val / sub % children) ∧
      (∀ j, w.blank j ↔ j = grid.boundary (((fine j).val / sub)*sub) ∨
        j = grid.boundary (((fine j).val / sub+1)*sub) - 1) := by
    simp [w,numberedBlock,fits,blockAddress,fine,sub,len]
  have far : id*len < (id+1)*len := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) lenpos
  have endpointPositive := (Nat.zero_le _).trans_lt (grid.boundary_lt far fits)
  have group {j : ℕ} (inside : w.contains j) :
      base + (w.child j).val = (fine j).val / sub := by
    have bnd := inside.2.trans w.bounded
    have span : grid.boundary (id*len) ≤ j ∧ j < grid.boundary ((id+1)*len) := by
      rw [Block.contains,fields.1,fields.2.1] at inside; omega
    have owned := (grid.owner_band (pow_pos hc depth) bnd far.le fits).1 span
    change id*len ≤ (fine j).val ∧ (fine j).val < (id+1)*len at owned
    have hdiv : (fine j).val / len = id := by
      have low := (Nat.le_div_iff_mul_le lenpos).2 owned.1
      have high := (Nat.div_lt_iff_lt_mul lenpos).2 owned.2
      omega
    have fractions : ((fine j).val/sub)/children = id := by
      rw [Nat.div_div_eq_div_mul,Nat.mul_comm sub,← len_eq,hdiv]
    have reassemble := Nat.div_add_mod ((fine j).val/sub) children
    rw [fractions, Nat.mul_comm children] at reassemble
    rw [fields.2.2.1]; exact reassemble
  have edge_width {s : ℕ} (hs : s < children) : edge s + 3 ≤ edge (s+1) := by
    have near : (base+s)*sub+1 ≤ (base+(s+1))*sub := by
      rw [← Nat.add_assoc,Nat.succ_mul]; omega
    have lim : (base+(s+1))*sub ≤ children^depth :=
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (by omega : s+1 ≤ children) _)).trans
        (end_eq ▸ fits)
    exact (grid.widths _ (by omega)).trans (grid.boundary_le near lim)
  refine ⟨edge,?_,?_,fun s hs => edge_width hs,?_,?_⟩
  · simpa [edge,start_eq] using fields.1.symm
  · change grid.boundary ((base+children)*sub) = w.upper+1
    rw [end_eq,fields.2.1]; omega
  · intro j inside
    have eq := group inside
    let s := (fine j).val/sub
    have stop : (base+((w.child j).val+1))*sub ≤ children^depth :=
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (w.child j).isLt _)).trans (end_eq ▸ fits)
    have last : (s+1)*sub ≤ children^depth := by
      rw [← Nat.add_assoc,eq] at stop; exact stop
    change grid.boundary ((base+(w.child j).val)*sub) ≤ j ∧ j < grid.boundary ((base+((w.child j).val+1))*sub)
    rw [← Nat.add_assoc,eq]
    apply (grid.owner_band (pow_pos hc depth) (inside.2.trans w.bounded)
      (Nat.mul_le_mul_right _ (Nat.le_succ s)) last).2
    change s*sub ≤ (fine j).val ∧ (fine j).val < (s+1)*sub
    exact ⟨Nat.div_mul_le_self ..,(Nat.div_lt_iff_lt_mul subpos).1 (Nat.lt_succ_self _)⟩
  · intro j inside
    have eq := group inside
    have width := edge_width (w.child j).isLt
    change edge (w.child j).val + 3 ≤ edge ((w.child j).val+1) at width
    rw [fields.2.2.2]
    change _ ↔ j = edge (w.child j).val ∨ j+1 = edge ((w.child j).val+1)
    dsimp only [edge] at width ⊢
    rw [← Nat.add_assoc,eq] at width ⊢
    omega

end HirschJournal.NativeStates.TermLegs
