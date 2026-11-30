import HirschJournal.PositiveProbe

/-!
# The scheduler attachment invariant supplies request service

Common and color list descents leave the module attachment unchanged.
A price step pays for the live certificates of every child at that label.
The checked geometric invariant feeds the requested resource-wide service.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha T S Site Bundle : Type} [DecidableEq Client]
variable [Fintype L] [Fintype C] [Fintype T] [Fintype S]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C Alpha → LevelSlice L C T S)
variable (U : Set (Declared (entries ms))) (point : Declared (entries ms) → ℝ)
variable (probe : C) (tight : Set Client)
variable (allowance : ModulePlacement Client L C Alpha → ℝ)

local notation "LiveAt" => Live fallback ms time slope probes load U point probe tight
local notation "Native" => nativeSlice fallback ms time slope probes load

/-- The actual attachment invariant covers every module with that
attachment, including modules added by the request-list advances. -/
def attachmentGood (height : ℕ) (attach : Option (Client × L)) : Prop :=
  ∀ m (hm : m ∈ ms) (h : m.2.height = height), m.2.parent = attach →
    (LiveAt) height m hm h (allowance m)

/-- The checked local leaf and positive-height proofs give the
geometry needed by the actual resource request-list induction. -/
def toVertexData
    (probeTime : time = probes probe)
    (probeColor : ∀ m ∈ ms, (load m).data.color = probe)
    (margin : ∀ m ∈ ms, 0 < m.2.height →
      allowance m = (load m).data.ε * (load m).data.lambda / 4)
    (numbers : ∀ h m, m ∈ ms → m.2.height = h+1 → ∀ raise,
      PositiveParameters (Site := Site) (Bundle := Bundle) (nodeData fallback ms time slope probes load m h raise))
    (pairGap : ∀ h m, m ∈ ms → m.2.height = h+1 → ∀ j : kids ms m h,
      (childSlice fallback ms time slope probes load m h j).PairGap (16 * (load m).data.δ))
    (cap : ∀ h m, m ∈ ms → m.2.height = h+1 → ∀ j : kids ms m h,
      2 * (load m).data.δ ≤ allowance (childAt ms m h j)) :
    VertexData ms (declaredIn (entries ms) '' U) probe tight where
  good := attachmentGood fallback ms time slope probes load U point probe tight allowance
  next := by
    intro client placement member hgood hCommon hColor
    let m : ModulePlacement Client L C Alpha := (client, placement)
    cases h : placement.height with
    | zero =>
      have hgood' : attachmentGood fallback ms time slope probes load U point probe tight allowance
          0 placement.parent := by rwa [← h]
      left
      exact live_leaf_client (fallback := fallback) (m := m) (hm := member) (hh := h)
        probeTime (by simpa [Placement.colorSlot, h] using hColor fallback false)
        (hgood' m member h rfl)
    | succ height =>
      have hh : m.2.height = height+1 := h
      have hgood' : attachmentGood fallback ms time slope probes load U point probe tight allowance
          (height+1) placement.parent := by rwa [← h]
      have live := hgood' m member hh rfl
      rw [margin m member (by omega)] at live
      rcases positive_live_step fallback ms time slope probes load U point probe tight
        member hh (probeColor m member) (numbers height m member hh)
        (pairGap height m member hh) allowance (cap height m member hh)
        hCommon hColor live with direct | ⟨label, hChildren⟩
      · exact Or.inl direct
      · refine Or.inr ⟨label, by omega, ?_⟩
        change attachmentGood fallback ms time slope probes load U point probe tight allowance
          height (some (client,label))
        intro n hn hnHeight hnParent
        have hlist : n ∈ children ms client height :=
          mem_children_iff.mpr ⟨hn, hnHeight, label, hnParent⟩
        obtain ⟨j,hj⟩ := List.get_of_mem hlist
        have hlabel : childLabel fallback ms m height j = label := by
          change (((children ms client height).get j).2.parent.map Prod.snd).getD fallback = _
          rw [hj, hnParent]
          rfl
        have result := hChildren j hlabel
        change (LiveAt) height ((children ms client height).get j)
          (child_at_mem ms m height j) (child_at_height ms m height j) (allowance ((children ms client height).get j))
          at result
        have he : ∀ n' (eq : (children ms client height).get j = n')
            (member' : n' ∈ ms) (height' : n'.2.height = height),
            (LiveAt) height n' member' height' (allowance n') := by
          intro n' eq member' height'
          cases eq
          exact result
        exact he n hj hn hnHeight

end HirschJournal.Scheduler.Layout
