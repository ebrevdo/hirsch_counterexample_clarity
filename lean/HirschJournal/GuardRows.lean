import HirschJournal.PacketLists
import HirschJournal.ClockPacket

/-!
# The clock cap and the full family of polygon inequalities (§3)

The cap entry has no independent coordinate floor. Each of its inequalities
chooses one entry of the idle clock and one resource representative. All other
inequalities are indexed by the actual rows of the two inputs, by their
positive-weight choices, and by one of the three windows in a triple.
-/

noncomputable section

open Set AffineMap
open scoped BigOperators

namespace HirschJournal.FixedPolygon

private theorem cap_coefficients {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q) (late : Bool) :
    0 < capDenominator late Q j ∧ 0 < idleClockCoefficient late Q j := by
  obtain ⟨lo,hi⟩ := slope_bounds start stop
  cases late <;> simp only [capDenominator,idleClockCoefficient,Bool.false_eq_true,ite_false,ite_true]
  all_goals constructor <;> linarith

variable {Y : Type} [Fintype Y]

theorem cap_normal (late : Bool) (Q j : ℕ) (cap : ℝ)
    (clock red : Point Y →ᵃ[ℝ] ℝ) (i : Y) :
    ExpansionRows.coefficient (clockCapExpansion late Q j cap clock red) i =
      (idleClockCoefficient late Q j / capDenominator late Q j) * ExpansionRows.coefficient clock i +
      (capDenominator late Q j)⁻¹ * ExpansionRows.coefficient red i := by
  simp [ExpansionRows.coefficient,clockCapExpansion]

/-- §3. An actual installed cap row. Even a constant entry of the idle clock
leaves a positive transverse coefficient from the idle red representative. -/
def capRow (late : Bool) {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q) (cap : ℝ)
    (clock red : EntryList Y) (redUses : red.uses) (c : clock.Index) (r : red.Index) : BlockingRow Y := by
  obtain ⟨dpos,ipos⟩ := cap_coefficients start stop late
  apply ExpansionRows.install (clockCapExpansion late Q j cap (clock.value c) (red.value r))
  · intro i
    rw [cap_normal]
    exact add_nonneg (mul_nonneg (div_pos ipos dpos).le (clock.positive c i))
      (mul_nonneg (inv_pos.mpr dpos).le (red.positive r i))
  · obtain ⟨i,hi⟩ := redUses r
    refine ⟨i,?_⟩
    rw [cap_normal]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (div_pos ipos dpos).le (clock.positive c i))
      (mul_pos (inv_pos.mpr dpos) hi)

theorem capRow_slack (late : Bool) {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q) (cap : ℝ)
    (clock red : EntryList Y) (uses : red.uses) (c : clock.Index) (r : red.Index) (p : Point Y) :
    (capRow late start stop cap clock red uses c r).slack p =
      clockCapExpansion late Q j cap (clock.value c) (red.value r) p := ExpansionRows.install_slack ..

/-- §3. The least installed cap slack is the cap minus the target height d. -/
theorem capRows_least (late : Bool) {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q) (cap : ℝ)
    (clock red : EntryList Y) (uses : red.uses) (p : Point Y) (minima : Minima)
    (clockLeast : IsLeast (range fun c => clock.value c p) (if late then minima.a else minima.c))
    (redLeast : IsLeast (range fun r => red.value r p) minima.resource) :
    IsLeast (range fun choice : clock.Index × red.Index =>
      (capRow late start stop cap clock red uses choice.1 choice.2).slack p)
      (cap - (clockTarget late).idleTarget Q j minima) := by
  obtain ⟨⟨c,hc⟩,cl⟩ := clockLeast
  obtain ⟨⟨r,hr⟩,rl⟩ := redLeast
  have equal := clockCapExpansion_eq_slack late Q j cap (clock.value c) (red.value r) p minima hc hr
  refine ⟨⟨⟨c,r⟩,(capRow_slack ..).trans equal⟩,?_⟩
  rintro v ⟨⟨c',r'⟩,rfl⟩
  rw [← equal]
  change _ ≤ (capRow late start stop cap clock red uses c' r').slack p
  rw [capRow_slack]
  obtain ⟨dpos,ipos⟩ := cap_coefficients start stop late
  have lowerC := hc.le.trans (cl (mem_range_self c'))
  have lowerR := hr.le.trans (rl (mem_range_self r'))
  change _ + _ * clock.value c p + _ * red.value r p ≤ _ + _ * clock.value c' p + _ * red.value r' p
  exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left lowerC (div_pos ipos dpos).le) _)
    (mul_le_mul_of_nonneg_left lowerR (inv_pos.mpr dpos).le)

namespace ColorLists

variable {C I : Type} [Fintype C] [Fintype I] [Nonempty I]
variable (lists : ColorLists C I Y)

def allRed : EntryList Y := by
  let i : I := Classical.choice inferInstance
  let _ : Nonempty (Σ i, lists.Class i) := ⟨⟨i,Classical.choice (lists.represented i)⟩⟩
  exact EntryList.resource (K := Σ i, lists.Class i) (fun k => lists.red k.1 k.2) lists.ε lists.positive

omit [Fintype C] in
theorem allRed_uses : lists.allRed.uses := by
  let i : I := Classical.choice inferInstance
  let _ : Nonempty (Σ i, lists.Class i) := ⟨⟨i,Classical.choice (lists.represented i)⟩⟩
  exact EntryList.resource_uses (K := Σ i, lists.Class i) (fun k => lists.red k.1 k.2) lists.ε lists.positive

/-- §3. The cap rows in a clock window have one choice in the opposite clock
and one class of one represented client. -/
def installedCap (late : Bool) {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q)
    (choices : Option C × (Σ i, lists.Class i)) : BlockingRow Y :=
  capRow late start stop lists.cap (EntryList.capped (lists.clock (!late)) lists.cap)
    lists.allRed lists.allRed_uses choices.1 choices.2

omit [Nonempty I] in
/-- §6. The number of cap rows in one clock window. -/
theorem installedCap_count :
    Fintype.card (Option C × (Σ i, lists.Class i)) =
      (Fintype.card C + 1) * ∑ i, Fintype.card (lists.Class i) := by
  rw [Fintype.card_prod,Fintype.card_option,Fintype.card_sigma]

end ColorLists
end HirschJournal.FixedPolygon
