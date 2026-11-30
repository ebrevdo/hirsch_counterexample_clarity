import HirschJournal.ModuleRows
import HirschJournal.LayoutCounts
import HirschJournal.NativeStates

/-!
# Ordinary rows of a scheduler block (§6)

The local row type counts links, floors, and ordered pairs separately.
The previously installed child family is charged only once.
-/

noncomputable section

namespace HirschJournal.Scheduler

/-- Count every local row label, including those whose affine arms can
coincide at a particular probe. -/
theorem row_index_count {L C K T S B : Type} [Fintype L] [Fintype C] [Fintype K]
    [Fintype T] [Fintype S] [Fintype B] :
    Fintype.card (Row L C K T S B) =
      3 * Fintype.card L +
      (4 * Fintype.card L + Fintype.card K) * Fintype.card C +
      (2 * Fintype.card L + Fintype.card K) * Fintype.card (ColorPair C) +
      Fintype.card T + Fintype.card S + Fintype.card B := by
  rw [← Fintype.card_congr (Row.proxyTypeEquiv L C K T S B)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  ring

/-- Separate from the signal tests and the inherited child rows, all
positive-height module rows at one probe have this quadratic upper bound
in the number of colors times the number of mounted modules. -/
theorem ordinary_rows_at_probe {V B m K T : ℕ} (hm : 1 ≤ m) (hK : K ≤ 2 * V * m) :
    3 * V + (4 * V + K) * B + (2 * V + K) * B ^ 2 + T ≤
      (13 * V + T) * (B * m + 2) ^ 2 := by
  have hb : 1 ≤ B * m + 2 := by omega
  have hB' : B ≤ B * m + 2 := calc
    B = B * 1 := (Nat.mul_one _).symm
    _ ≤ B * m := Nat.mul_le_mul_left _ hm
    _ ≤ B * m + 2 := Nat.le_add_right ..
  have hbase : B * m ≤ (B * m + 2)^2 := calc
    _ ≤ B * m + 2 := Nat.le_add_right ..
    _ ≤ _ := by
      rw [pow_two]
      have ge := Nat.mul_le_mul_left (B * m + 2) hb
      rwa [Nat.mul_one] at ge
  have hpair : m * B ^ 2 ≤ (B * m + 2)^2 := calc
    _ = B * (B * m) := by ring
    _ ≤ (B * m + 2) * (B * m + 2) := Nat.mul_le_mul hB' (Nat.le_add_right ..)
    _ = _ := (pow_two _).symm
  have hfloor : 4 * V + K ≤ (6 * V) * m := calc
    _ ≤ 4 * V + 2 * V * m := Nat.add_le_add_left hK _
    _ ≤ 4 * V * m + 2 * V * m := Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left (4 * V) hm) _
    _ = _ := by ring
  have hpairK : 2 * V + K ≤ (4 * V) * m := calc
    _ ≤ 2 * V + 2 * V * m := Nat.add_le_add_left hK _
    _ ≤ 2 * V * m + 2 * V * m := Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left (2 * V) hm) _
    _ = _ := by ring
  have hone := Nat.one_le_pow 2 _ (by omega : 0 < B * m + 2)
  calc
    _ ≤ 3 * V + ((6 * V) * m) * B + ((4 * V) * m) * B ^ 2 + T := by
      exact Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_right B hfloor) _)
        (Nat.mul_le_mul_right _ hpairK)) _
    _ = (3 * V) * 1 + (6 * V) * (B * m) + (4 * V) * (m * B ^ 2) + T * 1 := by ring
    _ ≤ (3 * V) * (B * m + 2)^2 + (6 * V) * (B * m + 2)^2 +
        (4 * V) * (B * m + 2)^2 + T * (B * m + 2)^2 :=
      Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ hone) (Nat.mul_le_mul_left _ hbase))
        (Nat.mul_le_mul_left _ hpair)) (Nat.mul_le_mul_left _ hone)
    _ = _ := by ring

/-- One arm per probe and ordinary local row. Signal and child rows have
separate index types. -/
abbrev OrdinaryArm (Probe L C K T : Type) := Probe × Row L C K T PEmpty PEmpty

theorem ordinary_arm_count {Probe L C K T : Type} [Fintype Probe] [Fintype L] [Fintype C]
    [Fintype K] [Fintype T] {m : ℕ} (hm : 1 ≤ m)
    (hK : Fintype.card K ≤ 2 * Fintype.card L * m) :
    Fintype.card (OrdinaryArm Probe L C K T) ≤
      Fintype.card Probe * (13 * Fintype.card L + Fintype.card T) * (Fintype.card C * m + 2)^2 := by
  have pairs : Fintype.card (ColorPair C) ≤ (Fintype.card C)^2 := by
    simpa only [Fintype.card_prod, pow_two] using
      (Fintype.card_subtype_le (fun p : C × C => p.1 ≠ p.2))
  rw [mul_assoc, Fintype.card_prod]
  apply Nat.mul_le_mul_left
  rw [row_index_count]
  simp only [Fintype.card_pempty, add_zero]
  refine le_trans ?_ (ordinary_rows_at_probe hm hK)
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ pairs) _) _

end HirschJournal.Scheduler

namespace HirschJournal.NativeStates

/-- Test labels for the price inequalities of every site in a block. -/
abbrev PriceTests (Sites Index : Type) (r : ℕ) := Sites × Index × Star r

/-- The number of price tests is bounded by sites times labels times the
constant number of stars per bundle. -/
theorem price_test_count {Sites Index : Type} [Fintype Sites] [Fintype Index]
    {r alphabet : ℕ} (code : SiteCode Sites r alphabet) (root : Sites)
    (position : Position r) :
    Fintype.card (PriceTests Sites Index r) ≤
      Fintype.card Sites * Fintype.card (Label Index r alphabet) * Fintype.card (Star r) := by
  have injective : Function.Injective (fun index : Index => code.label root index position) :=
    fun _ _ eq => congrArg Prod.fst eq
  have hbound := Fintype.card_le_of_injective _ injective
  simp only [PriceTests, Fintype.card_prod]
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  exact Nat.mul_le_mul_left _ (by simpa only [Fintype.card_prod] using hbound)

end HirschJournal.NativeStates
