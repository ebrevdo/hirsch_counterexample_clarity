import HirschJournal.PolygonFamily
import Mathlib.Topology.Order.Lattice

/-!
# The minima at an actual feasible point (§3)

Both capped clocks and the idle resource list give the same minima in all
three packets of a color. In particular the resource minimum can be taken
in two steps, first over the classes of one client and then over the clients.
-/

noncomputable section

open Set AffineMap

namespace HirschJournal.FixedPolygon

namespace Packet

variable {I Y : Type} [Fintype I] [Fintype Y] (packet : Packet I Y)

theorem continuous_minimum (k : I ⊕ Fin 3) : Continuous (packet.minimum k) := by
  classical
  have same : packet.minimum k = fun p =>
      Finset.univ.inf' Finset.univ_nonempty (fun e => packet.entry k e p) := by
    funext p
    obtain ⟨⟨a,ha⟩,low⟩ := packet.minimum_least k p
    exact le_antisymm (Finset.le_inf' _ _ (fun e _ => low (mem_range_self e)))
      ((Finset.inf'_le _ (Finset.mem_univ a)).trans ha.le)
  rw [same]
  exact Continuous.finset_inf'_apply _ (fun e _ => (packet.entry k e).continuous_of_finiteDimensional)

end Packet

namespace ColorLists

variable {C I Y : Type} [Fintype C] [Fintype I] [Nonempty I] [Fintype Y]
variable (lists : ColorLists C I Y)

def observed (p : Point Y) := lists.resourcePacket.minima p

theorem clock_observed (b : Bool) (p : Point Y) : (lists.clockPacket b).minima p = lists.observed p := rfl

theorem continuous_horizontal : Continuous (fun p => (lists.observed p).horizontal) :=
  (lists.resourcePacket.continuous_minimum (.inr 0)).sub (lists.resourcePacket.continuous_minimum (.inr 1))

private theorem clock_least_raw (b : Bool) (p : Point Y) :
    IsLeast (range fun k : Option C => Option.elim' lists.cap (fun i => p.2 (lists.clock b i)) k)
      (if b then (lists.observed p).c else (lists.observed p).a) := by
  cases b
  · convert lists.resourcePacket.minimum_least (.inr 0) p using 1
    ext v
    constructor
    · rintro ⟨k,rfl⟩; exact ⟨k,by cases k <;> rfl⟩
    · rintro ⟨k,rfl⟩; exact ⟨k,by cases k <;> rfl⟩
    rfl
  · convert lists.resourcePacket.minimum_least (.inr 1) p using 1
    ext v
    constructor
    · rintro ⟨k,rfl⟩; exact ⟨k,by cases k <;> rfl⟩
    · rintro ⟨k,rfl⟩; exact ⟨k,by cases k <;> rfl⟩
    rfl

/-- The cap and the real coordinates are the only entries of a clock minimum. -/
theorem clock_least (b : Bool) (p : Point Y) :
    IsLeast ((range fun i => p.2 (lists.clock b i)) ∪ {lists.cap})
      (if b then (lists.observed p).c else (lists.observed p).a) := by
  have eq : (range fun k : Option C => Option.elim' lists.cap (fun i => p.2 (lists.clock b i)) k) =
      (range fun i => p.2 (lists.clock b i)) ∪ {lists.cap} := by
    ext v
    constructor
    · rintro ⟨_|i,rfl⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨i,rfl⟩
    · rintro (⟨i,rfl⟩|rfl)
      · exact ⟨some i,rfl⟩
      · exact ⟨none,rfl⟩
  rw [← eq]
  exact lists.clock_least_raw b p

/-- §3. The clock minima are between the floor and the cap at every feasible point. -/
theorem clock_bounds (b : Bool) (p : Point Y) (floor : ℝ)
    (cap : floor ≤ lists.cap) (lower : ∀ i, floor ≤ p.2 (lists.clock b i)) :
    floor ≤ (if b then (lists.observed p).c else (lists.observed p).a) ∧
    (if b then (lists.observed p).c else (lists.observed p).a) ≤ lists.cap := by
  have least := lists.clock_least b p
  refine ⟨?_,least.2 (Or.inr rfl)⟩
  rcases least.1 with ⟨i,eq⟩ | eq
  · exact eq ▸ lower i
  · exact (Set.mem_singleton_iff.mp eq).symm ▸ cap

/-- The global red minimum is the minimum of the client minima. -/
theorem resource_least (p : Point Y) :
    IsLeast (range fun i : I => lists.resourcePacket.minimum (.inl i) p) (lists.observed p).resource := by
  let val (i : I) (k : lists.Class i) := lists.ε⁻¹ * (lists.red i k).slack p
  have combined : IsLeast (range fun k : Σ i, lists.Class i => val k.1 k.2) (lists.observed p).resource :=
    lists.resourcePacket.minimum_least (.inr 2) p
  have single (i : I) : IsLeast (range (val i)) (lists.resourcePacket.minimum (.inl i) p) :=
    lists.resourcePacket.minimum_least (.inl i) p
  have bound (i) : (lists.observed p).resource ≤ lists.resourcePacket.minimum (.inl i) p := by
    obtain ⟨k,eq⟩ := (single i).1
    exact (combined.2 (mem_range_self (⟨i,k⟩ : Σ i, lists.Class i))).trans eq.le
  obtain ⟨⟨i,k⟩,best⟩ := combined.1
  refine ⟨⟨i,le_antisymm (((single i).2 (mem_range_self k)).trans best.le) (bound i)⟩,?_⟩
  rintro v ⟨j,rfl⟩
  exact bound j

end ColorLists
end HirschJournal.FixedPolygon
