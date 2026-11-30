import HirschJournal.Pins

/-!
# Appendix A.2. A screen only reads draws in its old test region

Removing prescribed pins outside the dependency region leaves the
conditional probability unchanged. Since thresholds increase with
cardinality, every screen violation can be detected within the region.
-/

noncomputable section
open Classical

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.AppendixA2.Pins

variable {ι : Type} [Fintype ι] {State : ι → Type} [∀ i, Fintype (State i)] (pin : Pins ι State)

/-- `E` is determined by the listed coordinates. -/
def Reads (region : Finset ι) (E : Draw State → Prop) : Prop :=
  ∀ x y, (∀ i ∈ region, x i = y i) → (E x ↔ E y)

/-- Pinning coordinates that the event does not read leaves its
conditional probability unchanged, even after the other pins are fixed. -/
theorem given_restrict {region : Finset ι} {E : Draw State → Prop}
    (eventReads : Reads region E) (T : Finset ι) : pin.given E T = pin.given E (T ∩ region) := by
  let keep := T ∩ region
  let discard := T \ region
  have dis : Disjoint keep discard := by
    apply Finset.disjoint_left.mpr
    intro i hk hd
    exact (Finset.mem_sdiff.mp hd).2 ((Finset.mem_inter.mp hk).2)
  have union : keep ∪ discard = T := by
    ext i
    by_cases h : i ∈ region <;> simp [keep,discard,h]
  have eq := pin.conditioned_given keep discard dis E
  rw [union] at eq
  have ignored : (pin.conditioned keep).given E discard = (pin.conditioned keep).prob E := by
    apply (pin.conditioned keep).given_away
    intro x y same
    exact eventReads x y (fun i hi => same i (fun h => (Finset.mem_sdiff.mp h).2 hi))
  rw [ignored,pin.conditioned_prob] at eq
  exact eq.symm

/-- Appendix A.2. It suffices to check present subsets within the
region, which is determined before the sample is read. -/
theorem screen_within {region : Finset ι} {E : Draw State → Prop}
    (eventReads : Reads region E) (d : ℕ) (α : ℕ → ℝ) (mono : Monotone α) (x : Draw State) :
    pin.screen E d α x ↔ ¬ E x ∧ ∀ T : Finset ι, T ⊆ region → T.card ≤ d →
      pin.present T x → pin.given E T ≤ α T.card := by
  constructor
  · exact fun ⟨bad,all⟩ => ⟨bad,fun T _ => all T⟩
  · rintro ⟨bad,inside⟩
    refine ⟨bad,fun T size present => ?_⟩
    have sub : T ∩ region ⊆ T := Finset.inter_subset_left
    have capped := Finset.card_le_card sub
    rw [pin.given_restrict eventReads]
    exact (inside (T ∩ region) Finset.inter_subset_right (capped.trans size)
      (fun i hi => present i (sub hi))).trans (mono capped)

/-- The screen itself reads only its old test region. -/
theorem screen_reads {region : Finset ι} {E : Draw State → Prop}
    (eventReads : Reads region E) (d : ℕ) (α : ℕ → ℝ) (mono : Monotone α) :
    Reads region (pin.screen E d α) := by
  intro x y same
  rw [pin.screen_within eventReads d α mono,pin.screen_within eventReads d α mono]
  have checks : ∀ T ⊆ region, pin.present T x ↔ pin.present T y := by
    intro T sub
    exact ⟨fun h i hi => same i (sub hi) ▸ h i hi,fun h i hi => (same i (sub hi)).symm ▸ h i hi⟩
  constructor
  · rintro ⟨bad,all⟩
    exact ⟨mt (eventReads x y same).mpr bad,fun T hs hc ht => all T hs hc ((checks T hs).mpr ht)⟩
  · rintro ⟨bad,all⟩
    exact ⟨mt (eventReads x y same).mp bad,fun T hs hc ht => all T hs hc ((checks T hs).mp ht)⟩

end HirschJournal.AppendixA2.Pins
