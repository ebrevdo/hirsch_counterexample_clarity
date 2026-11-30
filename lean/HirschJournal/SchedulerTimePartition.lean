import HirschJournal.SchedulerTimes
import HirschJournal.ModuleLocalization

/-!
# Consecutive episode blocks and sites (§4.1)

A height-t block contains exactly L^t consecutive episodes. Its L
sites are the consecutive blocks of the preceding height. The bounds
are original rational episode endpoints read in physical time.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Localization

variable {L h : ℕ} (positive : 0 < L)

/-- The block containing an episode index, using the manuscript's time
partition of the padded list. -/
def episodeBlock (t : ℕ) (ht : t ≤ h) (i : Fin (L^h)) : Fin (L^(h-t)) :=
  ⟨i.val / L^t, (Nat.div_lt_iff_lt_mul (Nat.pow_pos positive)).mpr (by
    rw [← pow_add, Nat.sub_add_cancel ht]
    exact i.isLt)⟩

/-- The first episode in a block. -/
def firstEpisode (t : ℕ) (ht : t ≤ h) (a : Fin (L^(h-t))) : Fin (L^h) :=
  ⟨a.val*L^t,by
    have less := Nat.mul_lt_mul_of_pos_right a.isLt (Nat.pow_pos (n := t) positive)
    rwa [← pow_add,Nat.sub_add_cancel ht] at less⟩

/-- The last episode in a block. -/
def lastEpisode (t : ℕ) (ht : t ≤ h) (a : Fin (L^(h-t))) : Fin (L^h) :=
  ⟨(a.val+1)*L^t-1,by
    have le := Nat.mul_le_mul_right (L^t) (Nat.succ_le_of_lt a.isLt)
    rw [← pow_add,Nat.sub_add_cancel ht] at le
    change (a.val+1)*L^t ≤ L^h at le
    have pos : 0 < (a.val+1)*L^t := Nat.mul_pos (by omega) (Nat.pow_pos positive)
    omega⟩

variable (ep : Fin (L^h) → Episode)
variable (sorted : ∀ i j, i < j → (ep i).right < (ep j).left)

private theorem first_le_last {t : ℕ} (ht : t ≤ h) (a : Fin (L^(h-t))) :
    firstEpisode positive t ht a ≤ lastEpisode positive t ht a := by
  change a.val*L^t ≤ (a.val+1)*L^t-1
  have p : 0 < L^t := Nat.pow_pos positive
  rw [Nat.add_mul,Nat.one_mul]
  omega

private theorem last_before_first {t : ℕ} (ht : t ≤ h) {a b : Fin (L^(h-t))} (he : a < b) :
    lastEpisode positive t ht a < firstEpisode positive t ht b := by
  change (a.val+1)*L^t-1 < b.val*L^t
  have he' : (a.val+1)*L^t ≤ b.val*L^t := Nat.mul_le_mul_right (L^t) (Nat.succ_le_of_lt he)
  have p : 0 < (a.val+1)*L^t := Nat.mul_pos (by omega) (Nat.pow_pos positive)
  omega

include sorted in
private theorem left_weak {i j : Fin (L^h)} (le : i ≤ j) : (ep i).left ≤ (ep j).left := by
  rcases lt_or_eq_of_le le with less | rfl
  · exact ((ep i).width.trans (sorted i j less)).le
  · exact le_rfl

include sorted in
private theorem right_weak {i j : Fin (L^h)} (le : i ≤ j) : (ep i).right ≤ (ep j).right := by
  rcases lt_or_eq_of_le le with less | rfl
  · exact ((sorted i j less).trans (ep j).width).le
  · exact le_rfl

/-- Actual closed block intervals and all their separation gaps. -/
def consecutiveBlocks (t : ℕ) (ht : t ≤ h) : Blocks (L^(h-t)) where
  lower a := (ep (firstEpisode positive t ht a)).left
  upper a := (ep (lastEpisode positive t ht a)).right
  valid a := by
    have left := left_weak ep sorted (first_le_last positive ht a)
    exact_mod_cast left.trans (ep (lastEpisode positive t ht a)).width.le
  separated he := by
    exact_mod_cast sorted _ _ (last_before_first positive ht he)

private theorem episode_inside_block {t : ℕ} (ht : t ≤ h) (i : Fin (L^h)) :
    firstEpisode positive t ht (episodeBlock positive t ht i) ≤ i ∧
    i ≤ lastEpisode positive t ht (episodeBlock positive t ht i) := by
  change i.val/L^t*L^t ≤ i.val ∧ i.val ≤ (i.val/L^t+1)*L^t-1
  have low := Nat.div_mul_le_self i.val (L^t)
  have high : i.val < (i.val/L^t+1)*L^t := (Nat.div_lt_iff_lt_mul (Nat.pow_pos positive)).mp
    (Nat.lt_succ_self (i.val/L^t))
  exact ⟨low,by omega⟩

variable {C : Type} {probe : Fin (L^h) × C → ℚ}

/-- Every probe remains inside its actual height block. -/
theorem probe_mem_consecutiveBlocks {t : ℕ} (ht : t ≤ h)
    (inside : ∀ i c, (ep i).left < probe (i,c) ∧ probe (i,c) < (ep i).right)
    (p : Fin (L^h) × C) :
    (probe p : ℝ) ∈ Icc ((consecutiveBlocks positive ep sorted t ht).lower (episodeBlock positive t ht p.1))
      ((consecutiveBlocks positive ep sorted t ht).upper (episodeBlock positive t ht p.1)) := by
  obtain ⟨i,c⟩ := p
  obtain ⟨lo,hi⟩ := episode_inside_block positive ht i
  constructor
  · change ((ep (firstEpisode positive t ht _)).left : ℝ) ≤ (probe (i,c) : ℝ)
    exact_mod_cast (left_weak ep sorted lo).trans (inside i c).1.le
  · change (probe (i,c) : ℝ) ≤ ((ep (lastEpisode positive t ht _)).right : ℝ)
    exact_mod_cast (inside i c).2.le.trans (right_weak ep sorted hi)

/-- The place of a height-t child in its height-(t+1) parent. -/
def episodeSite (t : ℕ) (i : Fin (L^h)) : Fin L :=
  ⟨(i.val / L^t) % L,Nat.mod_lt _ positive⟩

/-- The actual index of a parent block's site at the preceding height. -/
def siteBlock (t : ℕ) (ht : t+1 ≤ h) (a : Fin (L^(h-(t+1)))) (s : Fin L) : Fin (L^(h-t)) :=
  ⟨a.val*L+s.val,by
    have top := Nat.mul_le_mul_right L (Nat.succ_le_of_lt a.isLt)
    change (a.val+1)*L ≤ L^(h-(t+1))*L at top
    rw [← pow_succ] at top
    have ex : h-(t+1)+1 = h-t := by omega
    rw [ex,Nat.add_mul,Nat.one_mul] at top
    omega⟩

theorem episode_block_site {t : ℕ} (ht : t+1 ≤ h) (i : Fin (L^h)) :
    episodeBlock positive t (by omega) i =
      siteBlock t ht (episodeBlock positive (t+1) ht i) (episodeSite positive t i) := by
  apply Fin.ext
  change i.val/L^t = i.val/L^(t+1)*L + i.val/L^t%L
  rw [pow_succ,← Nat.div_div_eq_div_mul]
  rw [Nat.mul_comm (i.val/L^t/L) L, Nat.add_comm, Nat.mod_add_div]

theorem episode_block_at_first {t : ℕ} (ht : t ≤ h) (a : Fin (L^(h-t))) :
    episodeBlock positive t ht (firstEpisode positive t ht a) = a := by
  apply Fin.ext
  change a.val*L^t/L^t = a.val
  exact Nat.mul_div_cancel _ (Nat.pow_pos positive)

theorem first_at_site {t : ℕ} (ht : t+1 ≤ h)
    (a : Fin (L^(h-(t+1)))) (s : Fin L) :
    let i := firstEpisode positive t (by omega) (siteBlock t ht a s)
    episodeBlock positive (t+1) ht i = a ∧ episodeSite positive t i = s := by
  dsimp only
  have first := episode_block_at_first positive (by omega : t ≤ h) (siteBlock t ht a s)
  have val := congrArg Fin.val first
  change (a.val*L+s.val)*L^t/L^t = a.val*L+s.val at val
  constructor
  · apply Fin.ext
    change (a.val*L+s.val)*L^t/L^(t+1) = a.val
    rw [pow_succ,← Nat.div_div_eq_div_mul,val,Nat.mul_comm a.val L,Nat.mul_add_div positive,
      Nat.div_eq_of_lt s.isLt,Nat.add_zero]
  · apply Fin.ext
    change ((a.val*L+s.val)*L^t/L^t)%L = s.val
    rw [val,Nat.mul_comm a.val L,Nat.mul_add_mod,Nat.mod_eq_of_lt s.isLt]

include sorted in
/-- Every site is populated, and the site order agrees with the probes'
physical order within the parent time block. -/
theorem probe_time_sites [Nonempty C] {t : ℕ} (ht : t+1 ≤ h)
    (inside : ∀ i c, (ep i).left < probe (i,c) ∧ probe (i,c) < (ep i).right)
    (a : Fin (L^(h-(t+1)))) :
    let site := fun p : {p : Fin (L^h) × C // episodeBlock positive (t+1) ht p.1 = a} =>
      episodeSite positive t p.val.1
    Function.Surjective site ∧ ∀ p q, site p < site q → probe p.val < probe q.val := by
  dsimp only
  constructor
  · intro s
    let i := firstEpisode positive t (by omega) (siteBlock t ht a s)
    have atSite := first_at_site positive ht a s
    exact ⟨⟨(i,Classical.choice inferInstance),atSite.1⟩,atSite.2⟩
  · intro p q less
    have hp := episode_block_site positive ht p.val.1
    have hq := episode_block_site positive ht q.val.1
    rw [p.property] at hp
    rw [q.property] at hq
    have idx : episodeBlock positive t (by omega) p.val.1 <
        episodeBlock positive t (by omega) q.val.1 := by
      rw [hp,hq]
      change a.val*L + (episodeSite positive t p.val.1).val <
        a.val*L + (episodeSite positive t q.val.1).val
      exact Nat.add_lt_add_left less _
    have timeLt : p.val.1 < q.val.1 := by
      by_contra! ge
      exact (not_le_of_gt idx) (Nat.div_le_div_right ge)
    exact (inside _ _).2.trans ((sorted _ _ timeLt).trans (inside _ _).1)

end HirschJournal.Scheduler.Localization
