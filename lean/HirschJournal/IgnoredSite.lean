import HirschJournal.GateLocality

/-!
# Appendix A.1–A.4. The single-site exception under reflection

A set of keys avoiding the ignored site uses none of its fixed pins.
Reflection permutes this exceptional site along with its permission and
all keys on its two shores.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} [Fintype V] {slots : ℕ} (G : Board V slots)

def ignoredPins : Option G.Site → Finset G.Pin
  | none => ∅
  | some j => G.pinsIn {j.val}

def allowedKey (except : Option G.Site) (g : V) : Prop := except ≠ some (G.siteName g)

private theorem sitePinOutside (except : Option G.Site) (g : V) (allowed : G.allowedKey except g)
    (i : G.Pin) (whereAt : G.pinSite i = G.site g) : i ∉ G.ignoredPins except := by
  intro h
  cases except with
  | none => exact Finset.notMem_empty _ h
  | some site =>
    have eq : G.pinSite i = site.val := G.mem_pinsIn.mp h
    exact allowed (congrArg some (Subtype.ext (eq.symm.trans whereAt)))

theorem ignored_rank_outside (except : Option G.Site) (g : V) (allowed : G.allowedKey except g) :
    Sum.inl g ∉ G.ignoredPins except :=
  G.sitePinOutside except g allowed (.inl g) rfl

theorem ignored_permission_outside (except : Option G.Site) (g : V) (allowed : G.allowedKey except g) :
    Sum.inr (G.siteName g) ∉ G.ignoredPins except :=
  G.sitePinOutside except g allowed (.inr (G.siteName g)) rfl

private theorem permissionPin_mem {B : Finset V} {j : G.Site} :
    Sum.inr j ∈ cutPins G.siteName B ↔ ∃ g ∈ B, G.siteName g = j := by
  simp [cutPins,Finset.mem_image]

/-- The cuts extracted while ignoring a site avoid all its fixed pins. -/
theorem ignored_cut_outside (except : Option G.Site) (B : Finset V) (allowed : ∀ g ∈ B, G.allowedKey except g) :
    Disjoint (cutPins G.siteName B) (G.ignoredPins except) := by
  apply Finset.disjoint_left.mpr
  rintro (g | j) member inside
  · exact G.ignored_rank_outside except g (allowed g ((rankPin_mem ..).mp member)) inside
  · obtain ⟨g,hg,rfl⟩ := G.permissionPin_mem.mp member
    exact G.ignored_permission_outside except g (allowed g hg) inside

private theorem pinSite_below {count : ℕ} (bound : ∀ g, G.layer g < 3*count) (i : G.Pin) :
    G.pinSite i < count := by
  have hg (g : V) : G.site g < count :=
    (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3)).mpr (by simpa [mul_comm] using bound g)
  cases i with
  | inl g => exact hg g
  | inr j =>
    obtain ⟨g,_,he⟩ := Finset.mem_image.mp j.prop
    change j.val < count
    rw [← he]
    exact hg g

private theorem pinSite_mirror {count : ℕ} (bound : ∀ g, G.layer g < 3*count) (i : G.Pin) :
    (G.reflect bound).pinSite (G.mirrorPins bound i) = count-1-G.pinSite i := by
  cases i with
  | inl g => exact G.reflect_site bound g
  | inr j => rfl

private theorem pin_mapped {count : ℕ} (bound : ∀ g, G.layer g < 3*count) (S : Finset G.Pin) (i : G.Pin) :
    G.mirrorPins bound i ∈ S.map (G.mirrorPins bound).toEmbedding ↔ i ∈ S := by
  constructor
  · intro h
    obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp h
    exact (G.mirrorPins bound).injective eq ▸ hj
  · exact fun h => Finset.mem_map.mpr ⟨i,h,rfl⟩

/-- The excluded set of keys carries over exactly across reflection. -/
theorem allowedKey_mirror {count : ℕ} (bound : ∀ g, G.layer g < 3*count) (except : Option G.Site) (g : V) :
    (G.reflect bound).allowedKey (except.map (G.mirrorSites bound)) g ↔ G.allowedKey except g := by
  cases except with
  | none => simp [allowedKey]
  | some j =>
    let eq := G.mirrorSites bound
    change (some (eq j) ≠ some ((G.reflect bound).siteName g)) ↔ some j ≠ some (G.siteName g)
    rw [← G.mirrorSiteName bound]
    exact not_congr ⟨fun h => congrArg some (eq.injective (Option.some.inj h)),
      fun h => congrArg some (congrArg eq (Option.some.inj h))⟩

/-- The fixed coordinate set in the reflected experiment is the site
permutation of the original fixed set. -/
theorem ignoredPins_mirror {count : ℕ} (bound : ∀ g, G.layer g < 3*count) (except : Option G.Site) :
    (G.ignoredPins except).map (G.mirrorPins bound).toEmbedding =
      (G.reflect bound).ignoredPins (except.map (G.mirrorSites bound)) := by
  cases except with
  | none => rfl
  | some j =>
    ext p
    obtain ⟨i,rfl⟩ := (G.mirrorPins bound).surjective p
    rw [G.pin_mapped bound]
    change i ∈ G.pinsIn {j.val} ↔ G.mirrorPins bound i ∈ (G.reflect bound).pinsIn {(G.mirrorSites bound j).val}
    rw [G.mem_pinsIn,(G.reflect bound).mem_pinsIn,Set.mem_singleton_iff,Set.mem_singleton_iff,G.pinSite_mirror bound]
    change G.pinSite i = j.val ↔ count-1-G.pinSite i = count-1-j.val
    have l := G.pinSite_below bound i
    have r := G.pinSite_below bound (.inr j)
    change j.val < count at r
    omega

/-- Rank and shared permission pins of a cut carry over with its keys. -/
theorem cutPins_mirror {count : ℕ} (bound : ∀ g, G.layer g < 3*count) (B : Finset V) :
    (cutPins G.siteName B).map (G.mirrorPins bound).toEmbedding = cutPins (G.reflect bound).siteName B := by
  ext p
  obtain ⟨i,rfl⟩ := (G.mirrorPins bound).surjective p
  rw [G.pin_mapped bound]
  cases i with
  | inl g =>
    change Sum.inl g ∈ cutPins G.siteName B ↔ Sum.inl g ∈ cutPins (G.reflect bound).siteName B
    rw [rankPin_mem,rankPin_mem]
  | inr j =>
    change Sum.inr j ∈ cutPins G.siteName B ↔ Sum.inr (G.mirrorSites bound j) ∈ cutPins (G.reflect bound).siteName B
    rw [G.permissionPin_mem,(G.reflect bound).permissionPin_mem]
    simp only [← G.mirrorSiteName bound,(G.mirrorSites bound).injective.eq_iff]

end HirschJournal.Marking.Board
