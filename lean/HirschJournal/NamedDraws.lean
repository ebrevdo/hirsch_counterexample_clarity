import HirschJournal.NameLifting
import HirschJournal.GateRankGrid
import HirschJournal.NativeTupleSampling

/-!
# Appendix A.5. One finite law for names, ranks and structural draws

The coordinates use the compressed layer labels, slot bound, occurrence
bound, and number of merger rounds. Their types contain no widths, terms,
chosen witness lists, or original board vertices.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace HirschJournal.FiniteNames

open HirschJournal.AppendixA2 HirschJournal.NativeStates

abbrev LocalData (sites : ℕ) (Slot : Type) [Fintype Slot] (cap : ℕ) :=
  Fin (3*sites) × (↥(roomWords (Slot:=Slot) cap) → ZMod (cap+1))

/-- The chosen depth is part of an index into the finite table of potential
key names. -/
abbrev KeyName (sites : ℕ) (Slot : Type) [Fintype Slot] (cap : ℕ) :=
  (d : Fin (4*cap)) × Name (LocalData sites Slot cap) Slot (d.val+1)

abbrev DrawIndex (sites rounds : ℕ) (Slot : Type) [Fintype Slot] (cap : ℕ) :=
  Unit ⊕ ((Fin rounds ⊕ (Fin rounds × KeyName sites Slot cap)) ⊕ (KeyName sites Slot cap ⊕ Fin sites))

/-- Coordinates are the depth, the common direction coins, the keyed
terminal bits, the key rank bins, and the site permissions. -/
def DrawState (sites rounds : ℕ) (Slot : Type) [Fintype Slot] (cap : ℕ) :
    DrawIndex sites rounds Slot cap → Type
  | .inl _ => Fin (4*cap)
  | .inr (.inl _) => Bool
  | .inr (.inr (.inl _)) => Fin (rounds+1)
  | .inr (.inr (.inr _)) => Bool

instance {sites rounds cap : ℕ} {Slot : Type} [Fintype Slot] (i : DrawIndex sites rounds Slot cap) :
    Fintype (DrawState sites rounds Slot cap i) := by
  rcases i with _ | ((_ | _) | (_ | _)) <;> unfold DrawState <;> infer_instance

abbrev NamedOutcome (sites rounds : ℕ) (Slot : Type) [Fintype Slot] (cap : ℕ) :=
  Pins.Draw (DrawState sites rounds Slot cap)

variable {sites rounds cap : ℕ} {Slot : Type} [Fintype Slot]

private def drawAtom (grid : RankGrid rounds) (permit : ℝ) :
    (i : DrawIndex sites rounds Slot cap) → DrawState sites rounds Slot cap i → ℝ
  | .inl _ => fun _ => ((4*cap : ℕ) : ℝ)⁻¹
  | .inr (.inl _) => fun _ => 1/2
  | .inr (.inr (.inl _)) => grid.rankMass
  | .inr (.inr (.inr _)) => fun b => bif b then permit else 1-permit

private theorem drawAtom_total (positive : 0 < cap) (grid : RankGrid rounds) (permit : ℝ)
    (i : DrawIndex sites rounds Slot cap) : ∑ b, drawAtom grid permit i b = 1 := by
  rcases i with i | ((i | i) | (i | i))
  · have nonzero : ((4*cap : ℕ) : ℝ) ≠ 0 := by positivity
    change (∑ _ : Fin (4*cap), ((4*cap : ℕ) : ℝ)⁻¹) = 1
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ nonzero]
  · change (∑ _ : Bool, (1:ℝ)/2) = 1
    norm_num [Fintype.univ_bool]
  · change (∑ _ : Bool, (1:ℝ)/2) = 1
    norm_num [Fintype.univ_bool]
  · exact grid.rankMass_total
  · change (∑ b : Bool, bif b then permit else 1-permit) = 1
    simp [Fintype.univ_bool]

/-- The fixed product experiment for all widths. All five kinds of
coordinates are independent. -/
def namedProduct (positive : 0 < cap) (grid : RankGrid rounds) (permit : ℝ)
    (p0 : 0 ≤ permit) (p1 : permit ≤ 1) : Pins (DrawIndex sites rounds Slot cap) (DrawState sites rounds Slot cap) where
  atom := drawAtom grid permit
  nonnegative := by
    rintro (i | ((i | i) | (i | i))) b
    · change 0 ≤ ((4*cap : ℕ) : ℝ)⁻¹
      positivity
    · change 0 ≤ (1:ℝ)/2
      norm_num
    · change 0 ≤ (1:ℝ)/2
      norm_num
    · exact grid.rankMass_nonnegative b
    · cases b
      · exact sub_nonneg.mpr p1
      · exact p0
  unit := drawAtom_total positive grid permit
  succeeds _ _ := True
  positive i := by simp only [ite_true,drawAtom_total positive grid permit i,zero_lt_one]

/-- The probability space has precisely the interface consumed by
`NativeOrderedGrid.WindowMarking`. -/
def namedLaw (positive : 0 < cap) (grid : RankGrid rounds) (permit : ℝ)
    (p0 : 0 ≤ permit) (p1 : permit ≤ 1) : FiniteLaw (NamedOutcome sites rounds Slot cap) where
  weight := (namedProduct positive grid permit p0 p1).mass
  nonnegative := (namedProduct positive grid permit p0 p1).mass_nonnegative
  normalized := (namedProduct positive grid permit p0 p1).mass_unit

/-- Identify a depth-specific name using the same depth drawn by all
terms in a sample. -/
def drawnName (x : NamedOutcome sites rounds Slot cap)
    (name : (j : ℕ) → Name (LocalData sites Slot cap) Slot j) : KeyName sites Slot cap :=
  ⟨x (.inl ()),name ((x (.inl ()) : Fin (4*cap)).val+1)⟩

abbrev directionCoin (x : NamedOutcome sites rounds Slot cap) (r : Fin rounds) : Bool :=
  x (.inr (.inl (.inl r)))

abbrev terminalBit (x : NamedOutcome sites rounds Slot cap) (r : Fin rounds)
    (key : KeyName sites Slot cap) : Bool := x (.inr (.inl (.inr (r,key))))

abbrev keyRank (x : NamedOutcome sites rounds Slot cap) (key : KeyName sites Slot cap) : Fin (rounds+1) :=
  x (.inr (.inr (.inl key)))

abbrev sitePermission (x : NamedOutcome sites rounds Slot cap) (j : Fin sites) : Bool :=
  x (.inr (.inr (.inr j)))

theorem named_mass (positive : 0 < cap) (grid : RankGrid rounds) (permit : ℝ)
    (p0 : 0 ≤ permit) (p1 : permit ≤ 1) (E : NamedOutcome sites rounds Slot cap → Prop) :
    (namedLaw positive grid permit p0 p1).mass (Finset.univ.filter E) =
      (namedProduct positive grid permit p0 p1).prob E := by
  unfold FiniteLaw.mass Pins.prob Pins.mean
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : E x <;> simp [hx,namedLaw,Pins.ind]

private theorem cap_positive (radius : ℕ) : 0 < (roomWords (Slot:=Slot) radius).card :=
  Finset.card_pos.mpr ⟨[],mem_roomWords.mpr (Nat.zero_le _)⟩

open HirschJournal.GateParameters in
/-- The numerical law for `q^C` sites at the prescribed power of two. It
is fixed once the inspection radius and slot type are given. -/
def manuscriptLaw (C B : ℕ) (large : 2 ≤ B) (Slot : Type) [Fintype Slot] (radius : ℕ) :
    FiniteLaw (NamedOutcome (q C B ^ C) (GateParameters.rounds C) Slot ((roomWords (Slot:=Slot) radius).card)) := by
  have pos : 0 < (B : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (Nat.zero_lt_two.trans_le large))
  have le : (B : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (inv_pos.mp pos)).mpr (by exact_mod_cast ((by norm_num : 1 ≤ 2).trans large))
  exact namedLaw (cap_positive radius) (rankGrid C (B:ℝ)⁻¹ pos.le le) (target (C:=C) (B:ℝ)⁻¹ 0)
    (pow_nonneg pos.le _) (pow_le_one₀ pos.le le)

end HirschJournal.FiniteNames
