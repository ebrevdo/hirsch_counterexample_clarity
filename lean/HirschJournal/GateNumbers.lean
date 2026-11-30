import HirschJournal.WestRound

/-!
# Appendix A.2–A.4. Quantitative choice of the gate constants

For a given `C`, all combinatorial constants depend on the finitely many
round indices. One additional reciprocal power of the common base absorbs
these constants in every error term. The coefficient below makes that
choice explicit.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace HirschJournal.GateParameters

open HirschJournal.Marking.Board

def roundBase (C i : ℕ) := budget C (i-1)+3
def roundLonger (C i : ℕ) := cutBudget (roundBase C i) (roundBase C i) (cutSize C)
def roundSearchCount (C i f : ℕ) : ℝ := searchCount f (roundBase C i) (cutSize C)
private def charges (C i f : ℕ) : ℝ := ((2*cutSize C*(cutBudget f (roundBase C i) (cutSize C)+3) : ℕ) : ℝ)
def cutWeightConstant (K : ℕ) : ℝ := 16*((2:ℝ)^(2*K)-1)
private def screenConstant (K : ℕ) : ℝ := 1+4*((2:ℝ)^(2*K)-1)*(2:ℝ)^(2*K)
private def rarityConstant (K : ℕ) : ℝ := 2*cutWeightConstant K+(K:ℝ)*(2*K+2*cutWeightConstant K+2*K*cutWeightConstant K)

private theorem c_nonnegative (K : ℕ) : 0 ≤ cutWeightConstant K :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))

private theorem screenConstant_nonnegative (K : ℕ) : 0 ≤ screenConstant K := by
  unfold screenConstant
  have h : 0 ≤ (2:ℝ)^(2*K)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  positivity

private theorem rarityConstant_nonnegative (K : ℕ) : 0 ≤ rarityConstant K := by
  unfold rarityConstant
  have h := c_nonnegative K
  positivity

/-- A coefficient depending on the parameter and the round, with no
dependence on site widths, the graph, or a draw. -/
def roundCoefficient (C i : ℕ) : ℝ :=
  let K := cutSize C
  let n₀ := roundSearchCount C i (roundBase C i)
  let n₁ := roundSearchCount C i (roundLonger C i)
  1 + 2*n₀*(charges C i (roundBase C i)+2) + 2*n₁*(charges C i (roundLonger C i)+2) +
    rarityConstant K + cutWeightConstant K + n₀ + n₁ + 2*K*n₀ + (rounds C:ℝ)*K*screenConstant K

private theorem nodes_nonnegative (C i f : ℕ) : 0 ≤ roundSearchCount C i f := by unfold roundSearchCount; positivity

private theorem charges_nonnegative (C i f : ℕ) : 0 ≤ charges C i f := by unfold charges; positivity

theorem roundCoefficient_pos (C i : ℕ) : 0 < roundCoefficient C i := by
  unfold roundCoefficient
  have h0 := nodes_nonnegative C i (roundBase C i)
  have h1 := nodes_nonnegative C i (roundLonger C i)
  have f0 := charges_nonnegative C i (roundBase C i)
  have f1 := charges_nonnegative C i (roundLonger C i)
  have s := screenConstant_nonnegative (cutSize C)
  have r := rarityConstant_nonnegative (cutSize C)
  have c0 := c_nonnegative (cutSize C)
  positivity

structure MergerNumbers (C B i : ℕ) : Prop where
  prevSmall : target (C:=C) (B:ℝ)⁻¹ (i-1) ≤ 1/4
  mergedSmall : merged (C:=C) (B:ℝ)⁻¹ i ≤ 1/4
  extShort : extensionCap (roundBase C i) (roundBase C i) (cutSize C) (current (C:=C) (B:ℝ)⁻¹ i)
    (target (C:=C) (B:ℝ)⁻¹ 0) (alpha (C:=C) (B:ℝ)⁻¹ i (2*cutSize C)) ≤ ((width C B : ℕ) : ℝ)⁻¹ ^ 2
  extLong : extensionCap (roundLonger C i) (roundBase C i) (cutSize C) (current (C:=C) (B:ℝ)⁻¹ i)
    (target (C:=C) (B:ℝ)⁻¹ 0) (alpha (C:=C) (B:ℝ)⁻¹ i (2*cutSize C)) ≤ ((width C B : ℕ) : ℝ)⁻¹ ^ 2
  jointThreshold : ∀ j ≤ i, alpha (C:=C) (B:ℝ)⁻¹ j (2*cutSize C) ≤ 1/2
  jointTotal : ∀ (Key : Type) (S : Finset Key), S.card ≤ cutSize C →
    (∑ rg ∈ (Finset.univ : Finset (Fin (i+1))).product S, screenConstant (cutSize C) *
      alpha (C:=C) (B:ℝ)⁻¹ rg.1.val (2*cutSize C)) ≤ 1/2
  discard :
    rarityCap (width C B) (cutSize C) (((width C B : ℕ) : ℝ)⁻¹ ^ 2)
      (current (C:=C) (B:ℝ)⁻¹ i) (target (C:=C) (B:ℝ)⁻¹ (i-1)) (merged (C:=C) (B:ℝ)⁻¹ i) +
    cutWeightConstant (cutSize C) * ((width C B : ℕ) : ℝ)⁻¹ ^ 2 * merged (C:=C) (B:ℝ)⁻¹ i < target (C:=C) (B:ℝ)⁻¹ i /4
  coverage :
    let z := (B:ℝ)⁻¹
    let K := cutSize C
    let now := target (C:=C) z i
    let old := target (C:=C) z (i-1)
    let U := merged (C:=C) z i
    let p := current (C:=C) z i
    let ζ := thinning (C:=C) z
    let ε := ((width C B : ℕ) : ℝ)⁻¹ ^ 2
    let rare := rarityCap (width C B) K ε p old U
    let M := 2 * roundSearchCount C i (roundBase C i) * U
    2*p + max (now/4+roundSearchCount C i (roundLonger C i)*ζ^K*U) (roundSearchCount C i (roundBase C i)*ζ^K*U+rare+K*p*M) ≤ now

/-- The inequalities used in the actual west merger follow from one bound
on the reciprocal of the chosen base. -/
theorem enough_for_merger {C B i : ℕ} (positive : 0 < C) (large : 2 ≤ B) (iPos : 0 < i)
    (before : i < rounds C) (scale : (B:ℝ)⁻¹ * roundCoefficient C i ≤ 1/32) : MergerNumbers C B i := by
  let z := (B:ℝ)⁻¹
  let K := cutSize C
  let kk : ℝ := K
  let inverse := z^widthExponent C
  let ε := inverse^2
  let a : ℝ := width C B
  let now := target (C:=C) z i
  let old := target (C:=C) z (i-1)
  let U := merged (C:=C) z i
  let p := current (C:=C) z i
  let ζ := thinning (C:=C) z
  let t0 := target (C:=C) z 0
  let cc := cutWeightConstant K
  let rs := rarityConstant K
  let sc := screenConstant K
  let n₀ := roundSearchCount C i (roundBase C i)
  let n₁ := roundSearchCount C i (roundLonger C i)
  let f₀ := charges C i (roundBase C i)
  let f₁ := charges C i (roundLonger C i)
  let P := roundCoefficient C i
  have zpos : 0 < z := inv_pos.mpr (by exact_mod_cast (Nat.zero_lt_two.trans_le large))
  have zl : z ≤ 1 := (inv_le_one₀ (inv_pos.mp zpos)).mpr (by exact_mod_cast ((by norm_num : 1≤2).trans large))
  have ap : 0 < a := by unfold a width; positivity
  have xi : inverse = a⁻¹ := by simp [inverse,z,a,width,inv_pow]
  have invPos : 0 < inverse := pow_pos zpos _
  have invLe : inverse ≤ 1 := pow_le_one₀ zpos.le zl
  have ep : 0 ≤ ε := by positivity
  have epsLe : ε ≤ 1 := pow_le_one₀ invPos.le invLe
  have unit : a*inverse = 1 := by rw [xi,mul_inv_cancel₀ ap.ne']
  have nowPos : 0 < now := pow_pos zpos _
  have oldPos : 0 < old := pow_pos zpos _
  have UPos : 0 < U := pow_pos zpos _
  have pPos : 0 < p := pow_pos zpos _
  have ζpos : 0 < ζ := pow_pos zpos _
  have oldUnit : old ≤ 1 := pow_le_one₀ zpos.le zl
  have nowUnit : now ≤ 1 := pow_le_one₀ zpos.le zl
  have fact : U*inverse = old := merged_factor C positive z before.le
  have tStep : old ≤ z*now := old_target_slack C positive zpos.le zl iPos before.le
  have thinStep : U*ζ^K ≤ z*now := thinned_small_rate C positive zpos.le zl iPos before.le
  have rankStep : p ≤ z*now*inverse := rank_small_rate C positive zpos.le zl i
  have widthStep : now ≤ inverse := target_below_width C positive zpos.le zl before.le
  have pRaw : p ≤ z*ε := rankStep.trans (by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left widthStep zpos.le) invPos.le
    exact h.trans_eq (by unfold ε; ring))
  have permitRaw : t0 ≤ z*ε := permission_small_rate C positive zpos.le zl
  have alphaRaw (j : ℕ) (hj : j ≤ i) : alpha (C:=C) z j (2*K) ≤ z*ε :=
    alpha_small_rate C positive zpos.le zl (hj.trans before.le)
  have cs : 0 ≤ cc := c_nonnegative _
  have rS : 0 ≤ rs := rarityConstant_nonnegative _
  have sC : 0 ≤ sc := screenConstant_nonnegative _
  have n0 : 0 ≤ n₀ := nodes_nonnegative ..
  have n1 : 0 ≤ n₁ := nodes_nonnegative ..
  have f0 : 0 ≤ f₀ := charges_nonnegative ..
  have f1 : 0 ≤ f₁ := charges_nonnegative ..
  have non0 : 0 ≤ 2*n₀*(f₀+2) := by positivity
  have non1 : 0 ≤ 2*n₁*(f₁+2) := by positivity
  have non2 : 0 ≤ 2*kk*n₀ := by positivity
  have non3 : 0 ≤ (rounds C:ℝ)*kk*sc := by positivity
  have eqP : P = 1+2*n₀*(f₀+2)+2*n₁*(f₁+2)+rs+cc+n₀+n₁+2*kk*n₀+(rounds C:ℝ)*kk*sc := rfl
  have scaled (m : ℝ) (le : m ≤ P) : m*z ≤ 1/32 := (mul_le_mul_of_nonneg_right le zpos.le).trans (by rwa [mul_comm])
  have zSmall : z ≤ 1/32 := by have h := scaled 1 (by linarith); rwa [one_mul] at h
  have error (m : ℝ) (le : m ≤ P) : m*(z*now) ≤ now/32 := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (scaled m le) nowPos.le).trans_eq (by ring)
  have alphaZ (j : ℕ) (hj : j ≤ i) : alpha (C:=C) z j (2*K) ≤ z :=
    (alphaRaw j hj).trans ((mul_le_mul_of_nonneg_left epsLe zpos.le).trans_eq (mul_one _))
  have aRank : a*p ≤ z*now := by
    have h := mul_le_mul_of_nonneg_left rankStep ap.le
    calc a*p ≤ a*(z*now*inverse) := h
         _ = z*now := by rw [show a*(z*now*inverse)=z*now*(a*inverse) by ring,unit,mul_one]
  have invOld : inverse*old ≤ z*now :=
    ((mul_le_mul_of_nonneg_right invLe oldPos.le).trans_eq (one_mul _)).trans tStep
  have aEps : a*ε = inverse := by unfold ε; rw [pow_two,← mul_assoc,unit,one_mul]
  have rar : rarityCap (width C B) K ε p old U ≤ rs*(z*now) := by
    have E₁ : (1+ε)*old ≤ 2*(z*now) := mul_le_mul (by linarith) tStep oldPos.le (by norm_num)
    have E₂ : a*((1+ε)*p) ≤ 2*(z*now) := by
      rw [show a*((1+ε)*p)=(1+ε)*(a*p) by ring]
      exact mul_le_mul (by linarith) aRank (mul_nonneg ap.le pPos.le) (by norm_num)
    have E₃ : a*(ε*old) ≤ z*now := by rw [← mul_assoc,aEps]; exact invOld
    have E₄ : a*(ε*U) ≤ z*now := by rw [← mul_assoc,aEps,mul_comm inverse U,fact]; exact tStep
    have c0 := mul_le_mul_of_nonneg_left E₁ cs
    have c1 := mul_le_mul_of_nonneg_left E₂ (show 0 ≤ kk*kk by positivity)
    have c2 := mul_le_mul_of_nonneg_left E₃ (show 0 ≤ 2*kk*cc by positivity)
    have c3 := mul_le_mul_of_nonneg_left E₄ (show 0 ≤ 2*kk*kk*cc by positivity)
    have comb := add_le_add (add_le_add c0 c1) (add_le_add c2 c3)
    convert comb using 1 <;> simp only [rarityCap,rs,rarityConstant,cc,cutWeightConstant,kk,a] <;> ring
  have termDiscard : cc*ε*U ≤ cc*(z*now) := by
    have hw : ε*U ≤ old := by
      rw [show ε*U=inverse*(U*inverse) by unfold ε; ring,fact]
      exact (mul_le_mul_of_nonneg_right invLe oldPos.le).trans_eq (one_mul _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw.trans tStep) cs
  have rankCost : kk*p*(2*n₀*U) ≤ (2*kk*n₀)*(z*now) := by
    have h : p*U ≤ z*now := by
      calc
        p*U ≤ (z*now*inverse)*U := mul_le_mul_of_nonneg_right rankStep UPos.le
        _ = z*now*old := by rw [show (z*now*inverse)*U=(z*now)*(U*inverse) by ring,fact]
        _ ≤ z*now := (mul_le_mul_of_nonneg_left oldUnit (by positivity)).trans_eq (mul_one _)
    convert mul_le_mul_of_nonneg_left h non2 using 1
    ring
  have Ext (f : ℕ) (coef : 2*(roundSearchCount C i f)*(charges C i f+2) ≤ P) :
      extensionCap f (roundBase C i) K p t0 (alpha (C:=C) z i (2*K)) ≤ ε := by
    have head := (mul_le_mul_of_nonneg_left pRaw (charges_nonnegative C i f))
    have tails := add_le_add (add_le_add head permitRaw) (alphaRaw i le_rfl)
    have hsum : charges C i f*p+t0+alpha (C:=C) z i (2*K) ≤ (charges C i f+2)*(z*ε) :=
      tails.trans_eq (by ring)
    have hcount := mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) (nodes_nonnegative C i f))
    have hcoef : 2*roundSearchCount C i f*((charges C i f+2)*(z*ε)) ≤ ε := by
      rw [show 2*roundSearchCount C i f*((charges C i f+2)*(z*ε))=(2*roundSearchCount C i f*(charges C i f+2)*z)*ε by ring]
      exact (mul_le_mul_of_nonneg_right (scaled _ coef) ep).trans ((mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/32 ≤ 1) ep).trans_eq (one_mul _))
    exact max_le (permitRaw.trans ((mul_le_mul_of_nonneg_right zl ep).trans_eq (one_mul _))) (hcount.trans hcoef)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := tStep.trans (mul_le_mul_of_nonneg_left nowUnit zpos.le)
    rw [mul_one] at h
    exact h.trans (zSmall.trans (by norm_num))
  · exact (merged_small C positive zpos.le zl before.le).trans (zSmall.trans (by norm_num))
  · have h := Ext (roundBase C i) (by linarith)
    simpa only [ε,xi] using h
  · have h := Ext (roundLonger C i) (by linarith)
    simpa only [ε,xi] using h
  · intro j hj
    exact (alphaZ j hj).trans (zSmall.trans (by norm_num))
  · intro Key S card
    have factors := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin (i+1))).product S)
      (fun rg _ => mul_le_mul_of_nonneg_left (alphaZ rg.1.val (Nat.lt_succ_iff.mp rg.1.isLt)) sC)
    rw [Finset.sum_const] at factors
    have count : ((Finset.univ : Finset (Fin (i+1))).product S).card = (i+1)*S.card := by
      change ((Finset.univ : Finset (Fin (i+1))) ×ˢ S).card = _
      rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
    rw [count,nsmul_eq_mul,Nat.cast_mul] at factors
    have card' : (S.card : ℝ) ≤ kk := by
      change (S.card : ℝ) ≤ (cutSize C : ℝ)
      exact_mod_cast card
    have hcard : (↑(i+1):ℝ) * (S.card : ℝ) ≤ (rounds C:ℝ)*kk :=
      mul_le_mul (by exact_mod_cast Nat.succ_le_of_lt before) card' (by positivity) (by positivity)
    have measure := mul_le_mul_of_nonneg_right hcard (mul_nonneg sC zpos.le)
    apply factors.trans measure |>.trans ?_
    rw [← mul_assoc]
    exact (scaled _ (by linarith)).trans (by norm_num)
  · have rm := rar.trans (error _ (by linarith))
    have term := termDiscard.trans (error _ (by linarith))
    have h : rarityCap (width C B) K ε p old U+cc*ε*U < now/4 := by linarith
    simpa only [ε,xi] using h
  · have psmall : p ≤ now/32 := by
      have h := (mul_le_mul_of_nonneg_left invLe (by positivity : 0 ≤ z*now)).trans_eq (mul_one _)
      exact rankStep.trans (h.trans ((mul_le_mul_of_nonneg_right zSmall nowPos.le).trans_eq (by ring)))
    have ex0 := (mul_le_mul_of_nonneg_left thinStep n0).trans (error _ (by linarith))
    have ex1 := (mul_le_mul_of_nonneg_left thinStep n1).trans (error _ (by linarith))
    have rm := rar.trans (error _ (by linarith))
    have rp := rankCost.trans (error _ (by linarith))
    have h : 2*p + max (now/4+n₁*ζ^K*U) (n₀*ζ^K*U+rarityCap (width C B) K ε p old U+kk*p*(2*n₀*U)) ≤ now := by
      have h0 : n₀*ζ^K*U = n₀*(U*ζ^K) := by ring
      have h1 : n₁*ζ^K*U = n₁*(U*ζ^K) := by ring
      rw [h0,h1,add_max]
      exact max_le (by linarith) (by linarith)
    simpa only [ε,xi] using h

theorem merged_as_product {C B i : ℕ} (positive : 0 < C) (large : 2 ≤ B) (before : i ≤ rounds C) :
    merged (C:=C) (B:ℝ)⁻¹ i = (width C B : ℝ)*target (C:=C) (B:ℝ)⁻¹ (i-1) := by
  let z := (B:ℝ)⁻¹
  let a : ℝ := (width C B : ℕ)
  have positiveA : 0 < a := by unfold a width; positivity
  have h := merged_factor C positive z before
  have eq : z^widthExponent C = a⁻¹ := by simp [z,a,width,inv_pow]
  rw [eq] at h
  calc
    merged (C:=C) z i = merged (C:=C) z i*(a⁻¹*a) := by rw [inv_mul_cancel₀ positiveA.ne',mul_one]
    _ = _ := by rw [← mul_assoc,h,mul_comm]

/-- A single arbitrarily large power-of-two base satisfies the bounds
in every actual merger. -/
theorem choose_merger_base (C : ℕ) (lower : ℝ) :
    ∃ B : ℕ, 2 ≤ B ∧ (∃ exponent : ℕ, B = 2^exponent) ∧ lower < (B:ℝ) ∧
      ∀ i < rounds C, (B:ℝ)⁻¹*roundCoefficient C i ≤ 1/32 := by
  let bound := ∑ i ∈ Finset.range (rounds C), roundCoefficient C i
  obtain ⟨e,he⟩ := exists_nat_gt (max lower (max 2 (32*bound)))
  have growing : (e:ℝ) < (2^e : ℕ) := by exact_mod_cast (show e < 2^e from Nat.lt_two_pow_self)
  have passes := he.trans growing
  have atLeast : (2:ℝ) < (2^e : ℕ) := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt passes)
  refine ⟨2^e,by exact_mod_cast atLeast.le,⟨e,rfl⟩,(le_max_left ..).trans_lt passes,fun i hi => ?_⟩
  have piece : roundCoefficient C i ≤ bound := by
    exact Finset.single_le_sum (fun j _ => (roundCoefficient_pos C j).le) (Finset.mem_range.mpr hi)
  have hbig : 32*bound < ((2^e : ℕ) : ℝ) := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt passes)
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ (by positivity : 0 < ((2^e : ℕ) : ℝ))).mpr
  linarith

/-- The same choice of base bounds the union of historical screens when
the latest cutoff is used for the final merge. -/
theorem final_screen_numbers {C B : ℕ} (positive : 0 < C) (large : 2 ≤ B)
    (scale : (B:ℝ)⁻¹ * roundCoefficient C 0 ≤ 1/32) :
    (B:ℝ)⁻¹ ≤ 1/32 ∧ (∀ j ≤ rounds C, alpha (C:=C) (B:ℝ)⁻¹ j (2*cutSize C) ≤ 1/2) ∧
    ∀ (Key : Type) (S : Finset Key), S.card ≤ cutSize C →
      (∑ rg ∈ (Finset.univ : Finset (Fin (rounds C+1))).product S,
        (1+4*((2:ℝ)^(2*cutSize C)-1)*(2:ℝ)^(2*cutSize C))*
          alpha (C:=C) (B:ℝ)⁻¹ rg.1.val (2*cutSize C)) ≤ 1/2 := by
  let z := (B:ℝ)⁻¹
  let H := rounds C
  let K := cutSize C
  let sc := screenConstant K
  let P := roundCoefficient C 0
  have zp : 0 < z := inv_pos.mpr (by exact_mod_cast (Nat.zero_lt_two.trans_le large))
  have zle : z ≤ 1 := (inv_le_one₀ (inv_pos.mp zp)).mpr (by exact_mod_cast ((by norm_num : 1≤2).trans large))
  have hp : 0 < H := by unfold H rounds; positivity
  have sC : 0 ≤ sc := screenConstant_nonnegative _
  have part0 := nodes_nonnegative C 0 (roundBase C 0)
  have part1 := nodes_nonnegative C 0 (roundLonger C 0)
  have c0 := charges_nonnegative C 0 (roundBase C 0)
  have c1 := charges_nonnegative C 0 (roundLonger C 0)
  have r0 := rarityConstant_nonnegative K
  have cc := c_nonnegative K
  have hcoeff : 1+(H:ℝ)*K*sc ≤ P := by
    unfold P roundCoefficient
    dsimp only
    have hs0 : 0 ≤ 2*roundSearchCount C 0 (roundBase C 0)*(charges C 0 (roundBase C 0)+2) := by positivity
    have hs1 : 0 ≤ 2*roundSearchCount C 0 (roundLonger C 0)*(charges C 0 (roundLonger C 0)+2) := by positivity
    have hs2 : 0 ≤ 2*(K:ℝ)*roundSearchCount C 0 (roundBase C 0) := by positivity
    linarith
  have largePart : (H:ℝ)*K*sc ≥ 0 := by positivity
  have zP := (mul_le_mul_of_nonneg_left hcoeff zp.le).trans scale
  have two : z ≤ 1/32 := by nlinarith [mul_nonneg zp.le largePart]
  have alphaZ (i : ℕ) (hi : i ≤ H) : alpha (C:=C) z i (2*K) ≤ z :=
    (alpha_small_rate C positive zp.le zle hi).trans ((mul_le_mul_of_nonneg_left
      (pow_le_one₀ (pow_nonneg zp.le _) (pow_le_one₀ zp.le zle)) zp.le).trans_eq (mul_one _))
  refine ⟨two,fun j hj => (alphaZ j hj).trans (two.trans (by norm_num)),?_⟩
  intro Key S card
  have factors := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin (H+1))).product S)
    (fun rg _ => mul_le_mul_of_nonneg_left (alphaZ rg.1.val (Nat.lt_succ_iff.mp rg.1.isLt)) sC)
  rw [Finset.sum_const] at factors
  have count : ((Finset.univ : Finset (Fin (H+1))).product S).card = (H+1)*S.card := by
    change ((Finset.univ : Finset (Fin (H+1))) ×ˢ S).card = _
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
  rw [count,nsmul_eq_mul,Nat.cast_mul] at factors
  have countS : (S.card:ℝ) ≤ K := by exact_mod_cast card
  have countH : (((H+1):ℕ):ℝ) ≤ 2*(H:ℝ) := by
    have h : (1:ℝ) ≤ (H:ℝ) := by exact_mod_cast hp
    push_cast
    linarith
  have measure := mul_le_mul_of_nonneg_right (mul_le_mul countH countS (by positivity) (by positivity)) (mul_nonneg sC zp.le)
  apply (factors.trans measure).trans
  have eq : 2*(H:ℝ)*K*(sc*z) = 2*(z*((H:ℝ)*K*sc)) := by ring
  rw [eq]
  have h := (mul_le_mul_of_nonneg_left (show (H:ℝ)*K*sc ≤ P by linarith) zp.le).trans scale
  linarith

end HirschJournal.GateParameters
