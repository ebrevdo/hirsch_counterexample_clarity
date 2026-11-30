import HirschJournal.GateEvaluation
import HirschJournal.LocalScreens

/-!
# Appendix A.1–A.2. Dependence on the current block's draws

A key's opening rule uses only ranks and permissions in its current
block. This is the locality required when choosing exits through fresh
children in the next merger.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} [Fintype V] {slots h : ℕ} (G : Board V slots)

def pinSite : G.Pin → ℕ
  | .inl g => G.site g
  | .inr s => s.val

def pinsIn (area : Set ℕ) : Finset G.Pin := Finset.univ.filter fun i => G.pinSite i ∈ area

@[simp] theorem mem_pinsIn {area : Set ℕ} {i : G.Pin} : i ∈ G.pinsIn area ↔ G.pinSite i ∈ area := by
  simp [pinsIn]

private theorem pinsIn_mono {a b : Set ℕ} (sub : a ⊆ b) : G.pinsIn a ⊆ G.pinsIn b :=
  fun _ hi => G.mem_pinsIn.mpr (sub (G.mem_pinsIn.mp hi))

/-- Each key can read a different region, fixed before the ranks. -/
def KeyLocal (area : V → Set ℕ) (opened : G.RankDraw h → Finset V) : Prop :=
  ∀ g, Pins.Reads (G.pinsIn (area g)) (fun x => g ∈ opened x)

omit [Fintype V] in
theorem cover_same {area : Set ℕ} {live : V → Prop} {b : ℕ} {u : V} {S T : Finset V}
    (same : ∀ g, G.site g ∈ area → (g ∈ S ↔ g ∈ T)) : G.covers area live b u S ↔ G.covers area live b u T := by
  have one {S T : Finset V} (sub : ∀ g, G.site g ∈ area → g ∈ S → g ∈ T)
      (cov : G.covers area live b u S) : G.covers area live b u T := by
    intro p hp
    obtain ⟨z,walk,_⟩ := hp.walk
    obtain ⟨g,hg,hs⟩ := cov p hp
    exact ⟨g,hg,sub g (walk.charge_inside hg) hs⟩
  exact ⟨one (fun g h => (same g h).mp),one (fun g h => (same g h).mpr)⟩

/-- The block containing any site includes that site. -/
theorem mergerArea_self {a : ℕ} (pos : 0 < a) (i s : ℕ) : s ∈ mergerArea a i s := by
  have hp : 0 < a^i := pow_pos pos _
  exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)⟩

/-- All sites in one block produce the same interval. -/
theorem mergerArea_eq {a : ℕ} (pos : 0 < a) {i s k : ℕ} (inBlock : k ∈ mergerArea a i s) :
    mergerArea a i k = mergerArea a i s := by
  have hp : 0 < a^i := pow_pos pos _
  have lo := (Nat.le_div_iff_mul_le hp).mpr inBlock.1
  have hi := (Nat.div_lt_iff_lt_mul hp).mpr inBlock.2
  have eq : k/a^i = s/a^i := by omega
  simp only [mergerArea,eq]

/-- A child of any site in a parent block stays in that parent. -/
theorem mergerArea_nested {a : ℕ} (pos : 0 < a) {i s k : ℕ} (hk : k ∈ mergerArea a (i+1) s) :
    mergerArea a i k ⊆ mergerArea a (i+1) s := by
  let w := a^i
  let j := s/(a^(i+1))
  have hp : 0 < w := pow_pos pos _
  have e : a^(i+1) = w*a := pow_succ a i
  have lo : j*a*w ≤ k := by
    have hh : j * a^(i+1) ≤ k := hk.1
    rwa [e,show j*(w*a)=j*a*w by ring] at hh
  have hi : k < (j+1)*a*w := by
    have hh : k < (j+1)*a^(i+1) := hk.2
    rwa [e,show (j+1)*(w*a)=(j+1)*a*w by ring] at hh
  have loIndex := (Nat.le_div_iff_mul_le hp).mpr lo
  have hiIndex := (Nat.div_lt_iff_lt_mul hp).mpr hi
  intro x hx
  have hx₁ : (k/w)*w ≤ x := hx.1
  have hx₂ : x < (k/w+1)*w := hx.2
  change j * a^(i+1) ≤ x ∧ x < (j+1)*a^(i+1)
  rw [e,show j*(w*a)=j*a*w by ring,show (j+1)*(w*a)=(j+1)*a*w by ring]
  exact ⟨(Nat.mul_le_mul_right w loIndex).trans hx₁,
    hx₂.trans_le (Nat.mul_le_mul_right w (Nat.succ_le_iff.mpr hiIndex))⟩

omit [Fintype V] in
/-- Reflection permutes entire blocks at every level whose width divides
the number of sites. -/
theorem mirror_merger_area {a count : ℕ} (pos : 0 < a) (bound : ∀ g, G.layer g < 3*count)
    (i : ℕ) (divides : a^i ∣ count) (u : V) :
    mirrorArea count (mergerArea a i (G.site u)) = mergerArea a i ((G.reflect bound).site u) := by
  let w := a^i
  let j := G.site u/w
  have wp : 0 < w := pow_pos pos _
  obtain ⟨n,total⟩ := divides
  have eqCount : count = n*w := by simpa only [w,mul_comm] using total
  have before : G.site u < count := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3)).mpr (by simpa [mul_comm] using bound u)
  have jlt : j < n := (Nat.div_lt_iff_lt_mul wp).mpr (eqCount ▸ before)
  have fit : (j+1)*w ≤ count := eqCount.symm ▸ Nat.mul_le_mul_right w (Nat.succ_le_iff.mpr jlt)
  have ordered : j*w ≤ (j+1)*w := Nat.mul_le_mul_right w (Nat.le_succ _)
  have eq : mirrorArea count (mergerArea a i (G.site u)) = Set.Ico ((n-(j+1))*w) ((n-(j+1)+1)*w) := by
    change mirrorArea count (Set.Ico (j*w) ((j+1)*w)) = _
    have countDiff : n-j = n-(j+1)+1 := by omega
    rw [mirrorArea_Ico ordered fit,eqCount,← Nat.sub_mul,← Nat.sub_mul,countDiff]
  have inside := (G.reflect_inside bound (mergerArea a i (G.site u)) u).mpr (mergerArea_self pos i (G.site u))
  rw [eq] at inside
  have lo := (Nat.le_div_iff_mul_le wp).mpr inside.1
  have hi := (Nat.div_lt_iff_lt_mul wp).mpr inside.2
  have index : ((G.reflect bound).site u)/w = n-(j+1) := by omega
  rw [eq]
  unfold mergerArea
  change _ = Set.Ico ((((G.reflect bound).site u)/w)*w) ((((G.reflect bound).site u)/w+1)*w)
  rw [index]

theorem initial_open_local (law : G.RankLaw (h:=h)) (area : V → Set ℕ)
    (inside : ∀ g, G.site g ∈ area g) : G.KeyLocal area (G.initialFrame law).opened := by
  intro g x y same
  have rank : x (.inl g) = y (.inl g) := same _ (G.mem_pinsIn.mpr (inside g))
  have permission : x (.inr (G.siteName g)) = y (.inr (G.siteName g)) := same _ (G.mem_pinsIn.mpr (inside g))
  simp only [initialFrame,initialOpen,Finset.mem_filter,Finset.mem_univ,true_and,rank,permission]

section RegionalScreen
attribute [local instance 10000] Classical.propDecidable

/-- Westward evaluation keeps the property that the opening rule for a key
reads only the ranks and permissions of its current parent block. -/
theorem west_open_local (early late : G.RankLaw (h:=h)) (live : V → Prop) (old : G.RankDraw h → Finset V)
    (before now : V → Set ℕ) (inside : ∀ g, G.site g ∈ now g)
    (nested : ∀ g k, G.site k ∈ now g → before k ⊆ now g) (oldLocal : G.KeyLocal before old)
    (b K : ℕ) (α : ℕ → ℝ) (mono : Monotone α) (threshold : ℝ) (bits : Option V → Bool)
    (select : CutSelector V slots := arbitraryCutSelector) :
    G.KeyLocal now (G.westAdvance early late live old now b K α threshold bits select).opened := by
  intro g x y same
  have oldSame {x y : G.RankDraw h} (eq : ∀ i ∈ G.pinsIn (now g), x i = y i) (k : V)
      (hk : G.site k ∈ now g) : k ∈ old x ↔ k ∈ old y :=
    oldLocal k x y (fun i hi => eq i (G.pinsIn_mono (nested g k hk) hi))
  have read : Pins.Reads (G.pinsIn (now g)) (blocked (now g) live old b g) := by
    intro x y eq
    apply G.cover_same
    intro k hk
    simp only [Finset.mem_filter,oldSame eq k hk]
  have screen := early.screen_reads read (2*K) α mono x y same
  have rank : x (.inl g) = y (.inl g) := same _ (G.mem_pinsIn.mpr (inside g))
  constructor
  · intro hx
    obtain ⟨oldX,screenX,rankX⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(oldSame same g (inside g)).mp oldX,screen.mp screenX,rank ▸ rankX⟩
  · intro hy
    obtain ⟨oldY,screenY,rankY⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨(oldSame same g (inside g)).mpr oldY,screen.mpr screenY,rank.symm ▸ rankY⟩

end RegionalScreen

private theorem anySiteNamed (s : G.Site) : ∃ u : V, G.siteName u = s := by
  obtain ⟨u,_,eq⟩ := Finset.mem_image.mp s.prop
  exact ⟨u,Subtype.ext eq⟩

private theorem mirrorAgreement {count : ℕ} (bound : ∀ g, G.layer g < 3*count)
    (area : Set ℕ) {x y : G.RankDraw h} (same : ∀ i ∈ G.pinsIn area, x i = y i) :
    ∀ i ∈ (G.reflect bound).pinsIn (mirrorArea count area), G.mirrorDraw bound x i = G.mirrorDraw bound y i := by
  intro i hi
  cases i with
  | inl g => exact same (.inl g) (G.mem_pinsIn.mpr ((G.reflect_inside bound area g).mp ((G.reflect bound).mem_pinsIn.mp hi)))
  | inr s =>
    obtain ⟨g,rfl⟩ := (G.reflect bound).anySiteNamed s
    have inside := (G.reflect_inside bound area g).mp ((G.reflect bound).mem_pinsIn.mp hi)
    change x (.inr ((G.mirrorSites bound).symm ((G.reflect bound).siteName g))) =
      y (.inr ((G.mirrorSites bound).symm ((G.reflect bound).siteName g)))
    rw [← G.mirrorSiteName bound,Equiv.symm_apply_apply]
    exact same (.inr (G.siteName g)) (G.mem_pinsIn.mpr inside)

theorem originalAgreement {count : ℕ} (bound : ∀ g, G.layer g < 3*count)
    (area : Set ℕ) {x y : (G.reflect bound).RankDraw h}
    (same : ∀ i ∈ (G.reflect bound).pinsIn (mirrorArea count area), x i = y i) :
    ∀ i ∈ G.pinsIn area, (G.mirrorDraw bound).symm x i = (G.mirrorDraw bound).symm y i := by
  intro i hi
  cases i with
  | inl g => exact same (.inl g) ((G.reflect bound).mem_pinsIn.mpr ((G.reflect_inside bound area g).mpr (G.mem_pinsIn.mp hi)))
  | inr s =>
    obtain ⟨g,rfl⟩ := G.anySiteNamed s
    have inside := (G.reflect_inside bound area g).mpr (G.mem_pinsIn.mp hi)
    change x (.inr ((G.mirrorSites bound) (G.siteName g))) = y (.inr ((G.mirrorSites bound) (G.siteName g)))
    rw [G.mirrorSiteName bound]
    exact same (.inr ((G.reflect bound).siteName g)) ((G.reflect bound).mem_pinsIn.mpr inside)

/-- Updating a block preserves its dependence on its own coordinates,
including when the old geographical direction was east. -/
theorem advance_open_local {count : ℕ} (bound : ∀ g, G.layer g < 3*count)
    (early late : G.RankLaw (h:=h)) (earlyMirror lateMirror : (G.reflect bound).RankLaw (h:=h))
    (prev : GateFrame (h:=h) G) (before now : V → Set ℕ) (inside : ∀ g, G.site g ∈ now g)
    (nested : ∀ g k, G.site k ∈ now g → before k ⊆ now g) (oldLocal : G.KeyLocal before prev.opened)
    (b K : ℕ) (α : ℕ → ℝ) (mono : Monotone α) (threshold : ℝ) (bits : Option V → Bool)
    (select : CutSelector V slots := arbitraryCutSelector) :
    G.KeyLocal now (G.advance bound early late earlyMirror lateMirror prev now b K α threshold bits select).opened := by
  unfold advance
  split
  · exact G.west_open_local early late prev.live prev.opened before now inside nested oldLocal b K α mono threshold bits select
  · let reflect := G.reflect bound
    let map := G.mirrorDraw (h:=h) bound
    let newer := fun u => mirrorArea count (now u)
    let older := fun u => mirrorArea count (before u)
    have read : reflect.KeyLocal older (prev.opened ∘ map.symm) := by
      intro g x y same
      exact oldLocal g _ _ (G.originalAgreement bound (before g) same)
    have inMirror (u : V) : reflect.site u ∈ newer u := (G.reflect_inside bound (now u) u).mpr (inside u)
    have nestedMirror (u k : V) (hk : reflect.site k ∈ newer u) : older k ⊆ newer u :=
      fun site member => ⟨member.1,nested u k ((G.reflect_inside bound (now u) k).mp hk) member.2⟩
    have next := reflect.west_open_local earlyMirror lateMirror prev.live (prev.opened ∘ map.symm)
      older newer inMirror nestedMirror read b K α mono threshold (reflectCoin bits) select
    intro g x y same
    exact next g (map x) (map y) (G.mirrorAgreement bound (now g) same)

/-- Appendix A.1. At every actual round, the old open keys in the next
child test read only the draws in that child. -/
theorem evaluate_local {count : ℕ} (bound : ∀ u, G.layer u < 3*count)
    (grid : RankGrid h) {permit : ℝ} (permPos : 0 < permit) (permLe : permit ≤ 1)
    (cutPos : ∀ r ≤ h, 0 < grid.below r) {a : ℕ} (pos : 0 < a)
    (K : ℕ) (β : ℕ → ℕ) (α : ℕ → ℕ → ℝ) (mono : ∀ i, Monotone (α i)) (t : ℕ → ℝ)
    (select : CutSelector V slots) (bits : Fin h → Option V → Bool) (i : ℕ) (ok : i < h) :
    G.KeyLocal (fun u => mergerArea a i (G.site u)) (G.evaluate grid permPos permLe cutPos bound a K β α t select bits i ok).opened := by
  induction i with
  | zero => exact G.initial_open_local _ _ (fun u => mergerArea_self pos 0 (G.site u))
  | succ i ih =>
    simp only [evaluate]
    exact G.advance_open_local bound _ _ _ _ _ (fun u => mergerArea a i (G.site u)) _
      (fun u => mergerArea_self pos (i+1) (G.site u))
      (fun g k hk => mergerArea_nested pos hk) (ih (Nat.lt_of_succ_lt ok)) _ _ _ (mono (i+1)) _ _ select

end HirschJournal.Marking.Board
