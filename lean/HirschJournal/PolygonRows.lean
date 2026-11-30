import HirschJournal.ExpansionRows

/-!
# The packet of rows for one polygon window (§3)

A packet consists of a finite list of affine representatives for each target
coordinate, and three finite lists for the minima. The input row selects only
the positive-weight lists. The minima below are computed from the installed
representatives at the point, rather than supplied as hypotheses.
-/

noncomputable section

open Set
open scoped BigOperators

namespace HirschJournal.FixedPolygon

variable {I Outer : Type} [Fintype I] [Fintype Outer]

/-- §3. Finite, nonempty lists of target representatives and idle entries.
A constant cap may occur on an idle list. Each target representative uses a
transverse coordinate. -/
structure Packet (I Outer : Type) [Fintype I] [Fintype Outer] where
  Entry : I ⊕ Fin 3 → Type
  [index : ∀ k, Fintype (Entry k)]
  [inhabited : ∀ k, Nonempty (Entry k)]
  entry : ∀ k, Entry k → Point Outer →ᵃ[ℝ] ℝ
  monotone : ∀ k e i, 0 ≤ ExpansionRows.coefficient (entry k e) i
  targetUses : ∀ (k : I) e, ∃ i, 0 < ExpansionRows.coefficient (entry (.inl k) e) i

attribute [instance] Packet.index Packet.inhabited

namespace Packet

variable (packet : Packet I Outer)

/-- Read one minimum at an actual point of the packet. -/
def minimum (k : I ⊕ Fin 3) (p : Point Outer) : ℝ :=
  (Finset.univ.image (fun e => packet.entry k e p)).min'
    (Finset.univ_nonempty.image _)

theorem minimum_least (k : I ⊕ Fin 3) (p : Point Outer) :
    IsLeast (range fun e => packet.entry k e p) (packet.minimum k p) := by
  let values := Finset.univ.image (fun e => packet.entry k e p)
  have nonempty : values.Nonempty := Finset.univ_nonempty.image _
  constructor
  · obtain ⟨e,_,eq⟩ := Finset.mem_image.mp (values.min'_mem nonempty)
    exact ⟨e,eq⟩
  · rintro v ⟨e,rfl⟩
    exact values.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))

def minima (p : Point Outer) : Minima :=
  ⟨packet.minimum (.inr 0) p,packet.minimum (.inr 1) p,packet.minimum (.inr 2) p⟩

theorem least_lists (p : Point Outer) (k : I ⊕ Fin 3) :
    IsLeast (range fun e => packet.entry k e p)
      (Sum.elim (fun i => packet.minimum (.inl i) p) (packet.minima p).component k) := by
  cases k with
  | inl i => exact packet.minimum_least _ _
  | inr f =>
    fin_cases f <;> exact packet.minimum_least _ _

/-- §3. The finitely many packet rows for an input row in one tangent window. -/
def row (t : Target) {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q) (ε : ℝ) (input : BlockingRow I)
    (small : |4*ε*input.bound.linear 1| ≤ 1/8) :
    ExpansionRows.Choices (t.packetWeights Q j ε input) packet.Entry → BlockingRow Outer :=
  ExpansionRows.packetRow (t.packetWeights Q j ε input)
    (t.packetWeights_nonneg start stop ε input small) packet.entry packet.monotone
    (by obtain ⟨i,hi⟩ := input.exists_pos_coefficient; exact ⟨.inl i,hi,packet.targetUses i⟩)
    (t.idleOffset Q j (4*ε*input.bound.linear 1) - ε*input.bound (timeOffset j))

/-- §3. With repeated choices at zero coefficients removed, the minimum slack
of the actual installed blocking rows is still exactly the scaled input slack. -/
theorem scaled_reading_is_least (t : Target) {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q)
    {ε : ℝ} (eps : 0 < ε) (input : BlockingRow I) (normalized : ∑ i, input.coefficients i = 1)
    (small : |4*ε*input.bound.linear 1| ≤ 1/8) (p : Point Outer) :
    IsLeast (range fun c => (packet.row t start stop ε input small c).slack p)
      (ε * input.slack (t.read Q j (packet.minima p) (fun i => packet.minimum (.inl i) p) ε)) := by
  have coeff := t.packetWeights_nonneg start stop ε input small
  have least := t.packet_expansion_least start stop p (packet.minima p)
    (fun i => packet.minimum (.inl i) p) eps input normalized small packet.entry (packet.least_lists p)
  have rows : (range fun c => (packet.row t start stop ε input small c).slack p) =
      range (fun c => t.packetExpansion Q j ε input packet.entry c p) := by
    ext v
    constructor
    · rintro ⟨c,rfl⟩
      exact ⟨ExpansionRows.fill c,(ExpansionRows.packetRow_slack ..).symm⟩
    · rintro ⟨c,rfl⟩
      refine ⟨fun i => c i.val,?_⟩
      apply (ExpansionRows.packetRow_slack ..).trans
      exact congrArg (fun f : Point Outer →ᵃ[ℝ] ℝ => f p)
        (ExpansionRows.fill_agrees coeff packet.entry _ c)
  rwa [rows]

/-- §3. Imposing the packet rows enforces exactly the normalized input row at
the reading. There is no loss of slack or attainment in either direction. -/
theorem all_rows_iff (t : Target) {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q)
    {ε : ℝ} (eps : 0 < ε) (input : BlockingRow I) (normalized : ∑ i, input.coefficients i = 1)
    (small : |4*ε*input.bound.linear 1| ≤ 1/8) (p : Point Outer) :
    (∀ c, 0 ≤ (packet.row t start stop ε input small c).slack p) ↔
      0 ≤ input.slack (t.read Q j (packet.minima p) (fun i => packet.minimum (.inl i) p) ε) := by
  have least := packet.scaled_reading_is_least t start stop eps input normalized small p
  constructor
  · intro bounds
    obtain ⟨c,eq⟩ := least.1
    exact nonneg_of_mul_nonneg_right (eq ▸ bounds c) eps
  · intro reading c
    exact (mul_nonneg eps.le reading).trans (least.2 ⟨c,rfl⟩)

end Packet
end HirschJournal.FixedPolygon
