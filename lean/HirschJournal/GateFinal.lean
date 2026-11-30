import HirschJournal.GateCoverage
import HirschJournal.FinalKeys

/-!
# Appendix A.4. Final key probabilities for the evaluated board

The last merger uses the fresh-child coverage bound. At the two shores
of one interior, every subset of the required pins has the same site's
uniform bound at each historical screen. This gives the joint event
without assuming it is possible in advance.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2 HirschJournal.GateParameters

variable {V : Type} [Fintype V] {slots : ℕ} (G : Board V slots)
  (C B : ℕ) (large : 2 ≤ B) (Cpos : 0 < C)
  (scale : ∀ j < rounds C, (B:ℝ)⁻¹ * roundCoefficient C j ≤ 1/32)
  (bounded : ∀ g, G.layer g < 3*(width C B)^rounds C)
  (select : CutSelector V slots) (bits : Fin (rounds C) → Option V → Bool)

private theorem base_pos (large : 2 ≤ B) : 0 < (B:ℝ)⁻¹ :=
  inv_pos.mpr (by exact_mod_cast (Nat.zero_lt_two.trans_le large))

private theorem base_le (large : 2 ≤ B) : (B:ℝ)⁻¹ ≤ 1 :=
  (inv_le_one₀ (inv_pos.mp (base_pos B large))).mpr (by exact_mod_cast ((by norm_num : 1≤2).trans large))

omit [Fintype V] in
private theorem site_of_shore_move {u g : V} (mid : G.interior u) (d : Bool) (move : G.basic u d = some g) :
    G.site g = G.site u := by
  change G.layer u % 3 = 1 at mid
  change G.layer g / 3 = G.layer u / 3
  cases d with
  | false => have h := G.west move; omega
  | true => have h := G.east move; omega

attribute [local instance 10000] Classical.propDecidable

include Cpos scale in
/-- The actual old keys give the `a*t` bound in the next larger block of
sites, even for the last, unthinned escape merger. -/
theorem manuscript_merged_coverage (i : ℕ) (ok : i < rounds C)
    (except : Option G.Site) (fixed : G.RankDraw (rounds C)) (u : V) :
    let frame := G.manuscriptFrame C B large bounded select bits i ok
    let law := G.manuscriptRankLaw C B large (i+1) (Nat.succ_le_iff.mpr ok)
    (law.fixedLaw (G.ignoredPins except) fixed).prob (fun x =>
      G.directionCover (mergerArea (width C B) (i+1) (G.site u)) frame.live frame.direction (budget C i+3) u
        ((frame.opened x).filter (G.allowedKey except))) ≤ (width C B : ℝ)*target (C:=C) (B:ℝ)⁻¹ i := by
  intro frame law
  let z := (B:ℝ)⁻¹
  let a := width C B
  let t := target (C:=C) z i
  let H := rounds C
  let grid := manuscriptGrid C B large
  let r := i+1
  have cutLe : r ≤ H := Nat.succ_le_iff.mpr ok
  have rPos := manuscriptGrid_pos C B large r cutLe
  have suc := cutLe.trans (Nat.le_succ _)
  have pp : 0 < target (C:=C) z 0 := pow_pos (base_pos B large) _
  have pl : target (C:=C) z 0 ≤ 1 := pow_le_one₀ (base_pos B large).le (base_le B large)
  let cp := manuscriptGrid_pos C B large
  let p := base_pos B large
  let one := base_le B large
  have aPos : 0 < a := pow_pos (Nat.zero_lt_two.trans_le large) _
  have prior := G.manuscript_coverage C B large Cpos scale bounded select bits i ok
  have reads := G.evaluate_local bounded grid pp pl cp aPos (cutSize C) (budget C) (alpha (C:=C) z)
    (fun j => alpha_monotone C p.le one j) (target (C:=C) z) select bits i ok
  by_cases west : frame.direction = false
  · have q := prior except fixed
    change ∀ g, (law.fixedLaw (G.ignoredPins except) fixed).prob (fun x =>
      G.directionCover (mergerArea a i (G.site g)) frame.live frame.direction (budget C i) g
        ((frame.opened x).filter (G.allowedKey except))) ≤ t at q
    rw [west] at q ⊢
    exact G.actual_merged_block law (G.ignoredPins except) fixed aPos i (budget C i) frame reads
      (G.allowedKey except) (pow_nonneg p.le _) q u
  · let board := G.reflect bounded
    let m := G.mirrorDraw (h:=H) bounded
    let old : GateFrame (h:=H) board := ⟨false,frame.live,frame.opened ∘ m.symm⟩
    let q := board.manuscriptRankLaw C B large r cutLe
    let ignored := except.map (G.mirrorSites bounded)
    have east : frame.direction = true := Bool.eq_true_of_not_eq_false west
    have readMirror : board.KeyLocal (fun g => mergerArea a i (board.site g)) old.opened := by
      intro g x y h
      change ∀ j ∈ (G.reflect bounded).pinsIn (mergerArea a i ((G.reflect bounded).site g)), x j = y j at h
      rw [← G.mirror_merger_area aPos bounded i (pow_dvd_pow a ok.le) g] at h
      exact reads g _ _ (G.originalAgreement bounded (mergerArea a i (G.site g)) h)
    have mirrorChild (g : V) : (q.fixedLaw (board.ignoredPins ignored) (m fixed)).prob (fun x =>
        board.covers (mergerArea a i (board.site g)) old.live (budget C i) g ((old.opened x).filter (board.allowedKey ignored))) ≤ t := by
      have equiv := G.mirrored_coverage_probability bounded grid pp pl suc rPos (area:=mergerArea a i (G.site g))
        frame.live frame.direction (budget C i) g frame.opened except fixed
      have e : (G.rateLaw grid pp pl suc rPos) = law := rfl
      have h := prior except fixed g
      change (law.fixedLaw (G.ignoredPins except) fixed).prob (fun x =>
        G.directionCover (mergerArea a i (G.site g)) frame.live frame.direction (budget C i) g
          ((frame.opened x).filter (G.allowedKey except))) ≤ t at h
      rw [e,east,G.mirror_merger_area aPos bounded i (pow_dvd_pow a ok.le) g] at equiv
      rw [east] at h
      exact equiv.symm.le.trans h
    have h := board.actual_merged_block q (board.ignoredPins ignored) (m fixed) aPos i (budget C i) old readMirror
      (board.allowedKey ignored) (pow_nonneg p.le _) mirrorChild u
    have equiv := G.mirrored_coverage_probability bounded grid pp pl suc rPos (area:=mergerArea a (i+1) (G.site u))
      frame.live frame.direction (budget C i+3) u frame.opened except fixed
    rw [show G.rateLaw grid pp pl suc rPos = law from rfl,east,
      G.mirror_merger_area aPos bounded (i+1) (pow_dvd_pow a cutLe) u] at equiv
    rw [east]
    exact equiv.le.trans h

private theorem key_outside_own (g k : V) : G.allowedKey (some (G.siteName g)) k ↔ G.site k ≠ G.site g := by
  constructor
  · intro keep same
    exact keep (congrArg some (Subtype.ext same.symm))
  · intro different equal
    exact different (congrArg Subtype.val (Option.some.inj equal).symm)

private theorem site_coordinates_ignored (g : V) :
    G.siteCoordinates (G.siteName g) = G.ignoredPins (some (G.siteName g)) := by
  ext pin
  cases pin with
  | inl k =>
    have eq : G.siteName k = G.siteName g ↔ G.site k = G.site g := Subtype.ext_iff
    simp [siteCoordinates,ignoredPins,mem_pinsIn,pinSite,Finset.mem_image,eq]
    rfl
  | inr j =>
    change Sum.inr j ∈ insert (.inr (G.siteName g)) ((Finset.univ.filter (fun k : V => G.siteName k = G.siteName g)).image Sum.inl) ↔
      Sum.inr j ∈ G.pinsIn {(G.siteName g).val}
    rw [G.mem_pinsIn,Finset.mem_insert]
    constructor
    · rintro (equal | rank)
      · exact congrArg Subtype.val (Sum.inr.inj equal)
      · obtain ⟨k,_,impossible⟩ := Finset.mem_image.mp rank
        cases impossible
    · intro same
      exact Or.inl (congrArg Sum.inr (Subtype.ext same))

private theorem oriented_bad_coverage {count : ℕ} (bound : ∀ g, G.layer g < 3*count)
    {h : ℕ} (old : GateFrame (h:=h) G) (area : Set ℕ) (b : ℕ) (g : V) (x : G.RankDraw h) :
    G.orientedBad bound old area b g x ↔ G.directionCover area old.live old.direction b g
      ((old.opened x).filter (G.allowedKey (some (G.siteName g)))) := by
  by_cases dir : old.direction = false
  · unfold orientedBad
    rw [ite_eq_left dir,dir]
    unfold blocked
    apply G.cover_same
    intro k _
    simp only [Finset.mem_filter,G.key_outside_own]
  · have cfg := G.directionCover_reflect (area:=area) (d:=old.direction) (u:=g) bound old.live b
        ((old.opened x).filter (G.allowedKey (some (G.siteName g))))
    have east : old.direction = true := Bool.eq_true_of_not_eq_false dir
    let board := G.reflect bound
    unfold orientedBad
    rw [ite_eq_right dir]
    unfold blocked
    have cancel : (old.opened ∘ (G.mirrorDraw bound).symm) (G.mirrorDraw bound x) = old.opened x := by
      simp only [Function.comp_apply,Equiv.symm_apply_apply]
    rw [cancel]
    rw [east,Bool.not_true] at cfg
    rw [east]
    refine Iff.trans ?_ cfg.symm
    apply board.cover_same
    intro z _
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => ((board.key_outside_own g z).symm.trans (by
      have he := G.allowedKey_mirror bound (some (G.siteName g)) z
      simpa only [Option.map_some,G.mirrorSiteName bound] using he)))

include Cpos scale in
/-- Every subset of the prescribed pins at one key's site satisfies the
historical screen threshold. The bound comes from the complete evaluated
coverage invariant applied under arbitrary fixed values at that site. -/
theorem historical_compatibility (r : ℕ) (before : r < rounds C) (g : V) (S : Finset G.Pin)
    (localPins : S ⊆ G.ignoredPins (some (G.siteName g))) :
    let grid := manuscriptGrid C B large
    let z := (B:ℝ)⁻¹
    let permit := target (C:=C) z 0
    let pp : 0 < permit := pow_pos (base_pos B large) _
    let pl : permit ≤ 1 := pow_le_one₀ (base_pos B large).le (base_le B large)
    let law := G.manuscriptRankLaw C B large r before.le
    law.given (G.historicalBad grid pp pl (manuscriptGrid_pos C B large) bounded (width C B) (cutSize C) (budget C)
      (alpha (C:=C) z) (target (C:=C) z) select bits r before g) S ≤ alpha (C:=C) z r S.card := by
  intro grid z permit pp pl law
  let bad := G.historicalBad grid pp pl (manuscriptGrid_pos C B large) bounded (width C B) (cutSize C) (budget C)
    (alpha (C:=C) z) (target (C:=C) z) select bits r before g
  by_cases zero : r = 0
  · have eq : bad = (fun _ => False) := by
      funext x
      exact ite_eq_left zero
    change law.given bad S ≤ _
    rw [eq,G.given_false]
    exact pow_nonneg (base_pos B large).le _
  · let i := r-1
    have pos := Nat.pos_of_ne_zero zero
    have ib := (Nat.sub_le r 1).trans_lt before
    let old := G.manuscriptFrame C B large bounded select bits i ib
    have nr : i+1 = r := Nat.sub_add_cancel pos
    let U := (width C B : ℝ)*target (C:=C) z i
    have localCover (fixed : G.RankDraw (rounds C)) :
        (law.fixedLaw (G.ignoredPins (some (G.siteName g))) fixed).prob bad ≤ U := by
      have cap := G.manuscript_merged_coverage C B large Cpos scale bounded select bits i ib
        (some (G.siteName g)) fixed g
      have eraLaw : G.manuscriptRankLaw C B large (i+1) (Nat.succ_le_iff.mpr ib) = law := by
        simp only [i,Nat.sub_add_cancel pos,law]
      have event : bad = fun x => G.directionCover (mergerArea (width C B) (i+1) (G.site g)) old.live old.direction
          (budget C i+3) g ((old.opened x).filter (G.allowedKey (some (G.siteName g)))) := by
        funext x
        change (if r=0 then False else G.orientedBad bounded old (mergerArea (width C B) r (G.site g)) (budget C i+3) g x) = _
        rw [ite_eq_right zero,nr]
        exact propext (G.oriented_bad_coverage bounded old _ _ g x)
      dsimp only at cap
      rw [eraLaw] at cap
      rw [event]
      exact cap
    have bound := law.given_le_of_fixed localPins bad U localCover
    have uEq : U = alpha (C:=C) z r 0 := by
      have h := merged_as_product Cpos large (i:=r) before.le
      unfold alpha
      rw [screen_zero]
      exact h.symm
    change law.given bad S ≤ _
    rw [uEq] at bound
    exact bound.trans (alpha_monotone C (base_pos B large).le (base_le B large) r (Nat.zero_le _))

include scale in
/-- Appendix A.4. For every fixed structural outcome the two shore keys
of an interior both pass the actual final escape test with probability
at least `q⁻⁴t₀/4` over the common finite rank and permission law. -/
theorem manuscript_two_keys {u west east : V} (mid : G.interior u)
    (left : G.basic u false = some west) (right : G.basic u true = some east) :
    let H := rounds C
    let hp : 0 < H := by unfold H rounds; positivity
    let last := H-1
    let old := G.manuscriptFrame C B large bounded select bits last (Nat.sub_lt hp (Nat.succ_pos _))
    let law := G.manuscriptRankLaw C B large H le_rfl
    let area := Set.Ico 0 ((width C B)^H)
    (((q C B : ℕ):ℝ)⁻¹)^4 * target (C:=C) (B:ℝ)⁻¹ 0/4 ≤ law.prob
      (passes (fun x => G.finalOpen area old.live (old.opened x) old.direction (budget C last+3)) {west,east}) := by
  intro H hp last old law area
  let z := (B:ℝ)⁻¹
  let a := width C B
  let K := cutSize C
  let permit := target (C:=C) z 0
  let grid := manuscriptGrid C B large
  let zp := base_pos B large
  let zl := base_le B large
  let pp : 0 < permit := pow_pos zp _
  let pl : permit ≤ 1 := pow_le_one₀ zp.le zl
  let cp := manuscriptGrid_pos C B large
  let α := alpha (C:=C) z
  let t := target (C:=C) z
  let keys : Finset V := {west,east}
  let U := (a:ℝ)*t last
  have hlast : last < H := Nat.sub_lt hp (Nat.succ_pos _)
  have lastEq : last+1 = H := Nat.sub_add_cancel hp
  have sameSite : G.siteName west = G.siteName east :=
    Subtype.ext ((G.site_of_shore_move mid false left).trans (G.site_of_shore_move mid true right).symm)
  have two : keys.card ≤ K := by
    have h₂ : keys.card ≤ 2 := Finset.card_insert_le _ _ |>.trans_eq (by simp)
    exact h₂.trans ((Nat.le_add_right 2 2).trans (Nat.mul_le_mul_left 4 (Nat.succ_le_iff.mpr Cpos)))
  have basicCoords (g : V) (hg : g ∈ keys) : G.siteName g = G.siteName west := by
    simp only [keys,Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · rfl
    · exact sameSite.symm
  have pins (g : V) (hg : g ∈ keys) : cutPins G.siteName keys ⊆ G.ignoredPins (some (G.siteName g)) := by
    rw [basicCoords g hg,← G.site_coordinates_ignored west]
    exact G.cutPins_two_site sameSite
  have numerics := final_screen_numbers Cpos large (scale 0 hp)
  have oldJoint : law.weight (cutPins G.siteName keys)/2 ≤ law.prob (passes old.opened keys) := by
    apply G.actual_open_joint_passage grid pp pl cp bounded a K (budget C) α t select bits H hp le_rfl
      (fun j _ => alpha_monotone C zp.le zl j) (fun _ _ _ => pow_pos zp _)
      (fun _ _ _ hj => (screening_cube C z hj).le) numerics.2.1 keys two (numerics.2.2 V keys two)
    apply Or.inr
    intro j hj g hg S sub
    exact G.historical_compatibility C B large Cpos scale bounded select bits j hj g S (sub.trans (pins g hg))
  have raw (x : G.RankDraw H) (g : V) (ho : g ∈ old.opened x) :
      law.succeeds (.inl g) (x (.inl g)) ∧ law.succeeds (.inr (G.siteName g)) (x (.inr (G.siteName g))) := by
    have h := G.evaluate_raw grid pp pl cp bounded a K (budget C) α t select bits last hlast x g ho
    rw [lastEq] at h
    exact h
  have full (g : V) : mergerArea a H (G.site g) = area := by
    have hl : G.site g < a^H := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3)).mpr (by simpa [mul_comm] using bounded g)
    have zero : G.site g/(a^H) = 0 := Nat.div_eq_of_lt hl
    simp only [mergerArea,zero,zero_mul,zero_add,one_mul,area,a]
  have fixedBound (g : V) (hg : g ∈ keys) (fixed : G.RankDraw H) :
      (law.fixedLaw (G.siteCoordinates (G.siteName west)) fixed).prob
        (fun x => G.finalFailure area old.live (old.opened x) old.direction (budget C last+3) g) ≤ U := by
    have h := G.manuscript_merged_coverage C B large Cpos scale bounded select bits last hlast (some (G.siteName g)) fixed g
    dsimp only at h
    have lawEq : G.manuscriptRankLaw C B large (last+1) (Nat.succ_le_iff.mpr hlast) = law := by
      simp only [lastEq,law]
    rw [lawEq,lastEq,full g,basicCoords g hg,← G.site_coordinates_ignored west] at h
    apply (law.fixedLaw (G.siteCoordinates (G.siteName west)) fixed).prob_mono ?_ |>.trans h
    intro x cover
    unfold finalFailure at cover
    apply (G.directionCover_congr (fun _ _ => Iff.rfl) ?_).mp cover
    intro k _
    have same : G.allowedKey (some (G.siteName west)) k ↔ G.site k ≠ G.site g := by
      rw [← basicCoords g hg]
      exact G.key_outside_own g k
    simp only [Finset.mem_filter,same,old]
  have Ubound : U ≤ 1/8 := by
    have changeU : merged (C:=C) z H = U := merged_as_product Cpos large (i:=H) le_rfl
    rw [← changeU]
    exact (merged_small C Cpos zp.le zl le_rfl).trans (numerics.1.trans (by norm_num))
  have result := G.both_final_keys law (area:=area) (d:=old.direction) (E:=budget C last+3) (live:=old.live)
    sameSite old.opened old.opened (fun _ => Finset.Subset.refl _) Ubound oldJoint (fun _ => passing_pins raw) fixedBound
  have qEq : (((q C B : ℕ):ℝ)⁻¹) = z^qExponent C := by simp [q,z,inv_pow]
  have rateLower : ((((q C B : ℕ):ℝ)⁻¹)^2) ≤ grid.below H := by
    rw [qEq,← pow_mul]
    have h : grid.below H = current (C:=C) z H := cutoff_inside C hp le_rfl
    rw [h,show qExponent C*2 = 2*qExponent C by ring]
    exact pow_le_pow_of_le_one zp.le zl (final_cutoff_exponent C (Nat.le_succ _))
  have odds (g : V) : law.odds (.inl g) = grid.below H := grid.rank_cdf H (Nat.le_succ _)
  have permOdds : law.odds (.inr (G.siteName u)) = permit := by
    change (∑ b : Bool, if b = true then (if b = true then permit else 1-permit) else 0) = permit
    simp [Fintype.univ_bool]
  have weighted : (((q C B : ℕ):ℝ)⁻¹)^4 * permit ≤ law.weight (cutPins G.siteName keys) := by
    rw [G.opposite_shore_weight law mid left right,odds west,odds east,permOdds]
    have f := mul_le_mul rateLower rateLower (sq_nonneg _) (cp H le_rfl).le
    convert mul_le_mul_of_nonneg_right f pp.le using 1
    ring
  exact (div_le_div_of_nonneg_right weighted (by norm_num)).trans result

end HirschJournal.Marking.Board
