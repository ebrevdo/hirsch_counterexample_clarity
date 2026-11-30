import HirschJournal.ClockCrossing

/-!
# Both clock minima attain their floors at a common color (§3)

If an entire color has no tight packet row and a clock minimum is above its
floor, every retained coordinate of that clock is free. Viability supplies
more such directions than the allowance permits. The two-endpoint count uses the actual
client-class labels of the scheduler.
-/

noncomputable section

open Set

namespace HirschJournal.Driver.Data

variable {allowance : ℕ}

open FixedPolygon

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {Color Client Jump : Type} [Fintype Color] [Fintype Client] [Nonempty Client] [Fintype Jump]
variable (driver : Data scheduler clock resource Color Client Jump)

def Active (p : Point (Coord scheduler clock Color)) (color : Color) : Prop :=
  ∃ w : driver.WindowLabel color, (driver.row (.inr (.inr ⟨color,w⟩))).slack p = 0

/-- At a color with no tight polygon equation, either clock attains its
floor. The proof uses every actual row of the driver. -/
theorem floor_at_inactive {p : Point (Coord scheduler clock Color)} (outer : driver.system.qualifiesAt allowance p)
    (many : clock.MoreThan allowance) (color : Color) (b : Bool) (inactive : ¬driver.Active p color)
    (floorCap : (driver.floor color b).value p.1 ≤ driver.cap) :
    (if b then ((driver.lists color).observed p).c else ((driver.lists color).observed p).a) =
      (driver.floor color b).value p.1 := by
  classical
  obtain ⟨U,finite,feas,viable,dim⟩ := outer
  let _ := finite
  let e := clockIn scheduler clock color b
  let V := e ⁻¹' U
  let μ := if b then ((driver.lists color).observed p).c else ((driver.lists color).observed p).a
  have lb : (driver.floor color b).value p.1 ≤ μ :=
    ((driver.lists color).clock_bounds b p _ floorCap ((driver.feasible_components feas).2.1 color b)).1
  apply le_antisymm _ lb
  by_contra! high
  have above (i) : (driver.floor color b).value p.1 < p.2 (e i) :=
    high.trans_le (((driver.lists color).clock_least b p).2 (Or.inl (mem_range_self i)))
  have zero (s : driver.Label) (hs : s ∈ tightSupported driver.row U p) :
      ∀ i, (driver.row s).coefficients (e i) = 0 := by
    obtain ⟨_,tight⟩ := hs
    rcases s with r | ⟨c,b',i,k⟩ | ⟨c,w⟩
    · exact fun _ => Coordinate.extend_outside _ _ (by rintro ⟨_,eq⟩; cases eq)
    · by_cases eq : (c,b') = (color,b)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        change ((driver.floor c b').row _ k).slack p = 0 at tight
        rw [ClockFloors.Jumps.row_slack] at tight
        exact ((lt_of_le_of_lt ((driver.floor c b').arm_le k p.1) (above i)).ne (sub_eq_zero.mp tight).symm).elim
      · exact fun j => driver.floor_off i j eq k
    · by_cases eq : c = color
      · subst c; exact (inactive ⟨w,tight⟩).elim
      · exact driver.other_color_coeff_zero eq b w
  let emptyRows : Empty → BlockingRow clock.Coord := Empty.elim
  have lift := kernel_embeds_on_copy e emptyRows driver.row p ((0 : ℝ),0) U (fun s hs => Or.inl (zero s hs))
  have empty : restrictedKernel emptyRows V ((0 : ℝ),0) = ⊤ := by
    ext v
    simp only [restrictedKernel,Submodule.mem_iInf,Submodule.mem_top,iff_true]
    rintro ⟨r,_⟩; exact r.elim
  change Module.finrank ℝ (restrictedKernel emptyRows V ((0 : ℝ),0)) ≤ _ at lift
  rw [empty,finrank_top,Module.finrank_fintype_fun_eq_card] at lift
  have card := many V ((driver.viable_components U viable).2 color b)
  change Module.finrank ℝ (restrictedKernel driver.row U p) ≤ allowance at dim
  omega

abbrev classSlack (color : Color) (p : Point (Coord scheduler clock Color)) (key : Σ i, driver.Class i) :=
  (driver.red key.1 key.2 color).slack (p.1,p.2 ∘ schedIn scheduler clock Color)

/-- §3. The two active-color sets together contain at most twice as many
colors as there are client classes. The resulting single color works at both
endpoints, even when the endpoints have different certifying sets. -/
theorem common_inactive (p q : Point (Coord scheduler clock Color)) {η : ℝ}
    (at_p : ∀ c, driver.Active p c → ∃ k, driver.classSlack c p k ≤ η)
    (at_q : ∀ c, driver.Active q c → ∃ k, driver.classSlack c q k ≤ η)
    (pair_p : ∀ k a b, a ≠ b → 2*η < driver.classSlack a p k + driver.classSlack b p k)
    (pair_q : ∀ k a b, a ≠ b → 2*η < driver.classSlack a q k + driver.classSlack b q k)
    (enough : 2 * Fintype.card (Σ i, driver.Class i) < Fintype.card Color) :
    ∃ c, ¬driver.Active p c ∧ ¬driver.Active q c := by
  classical
  let left := Finset.univ.filter (driver.Active p)
  let right := Finset.univ.filter (driver.Active q)
  have unique {x : Point (Coord scheduler clock Color)}
      (pair : ∀ k a b, a ≠ b → 2*η < driver.classSlack a x k + driver.classSlack b x k)
      (k) (a b : Color) (ha : driver.classSlack a x k ≤ η) (hb : driver.classSlack b x k ≤ η) : a = b := by
    by_contra ne
    linarith [pair k a b ne]
  obtain ⟨c,hl,hr⟩ := common_inactive_color left right
    (fun k c => driver.classSlack c p k ≤ η) (fun k c => driver.classSlack c q k ≤ η)
    (fun c hc => at_p c (Finset.mem_filter.mp hc).2) (fun c hc => at_q c (Finset.mem_filter.mp hc).2)
    (unique pair_p) (unique pair_q) enough
  simpa [left,right] using (show ∃ c, c ∉ left ∧ c ∉ right from ⟨c,hl,hr⟩)

end HirschJournal.Driver.Data
