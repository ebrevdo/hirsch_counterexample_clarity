import HirschJournal.ActualMinima

/-!
# Feasibility puts the three minima above every tangent (§3)

The real target entries are covered by the zero floors of the input. In a
clock window its constant entry is covered by the actual cap rows. In the
resource window the represented clients already form the entire target list.
-/

noncomputable section

open Set AffineMap

namespace HirschJournal.FixedPolygon.ColorLists

variable {C I Y R S : Type} [Fintype C] [Fintype I] [Nonempty I] [Fintype Y]
variable (lists : ColorLists C I Y)

theorem single_entry (p : Point Y) (late : Bool) (i : C) :
    (lists.clockPacket late).minimum (.inl i) p = p.2 (lists.clock late i) := by
  obtain ⟨e,eq⟩ := ((lists.clockPacket late).minimum_least (.inl i) p).1
  exact eq.symm

/-- §3. The cap row with both idle minima attained is one of the installed rows. -/
theorem installedCap_least (late : Bool) {Q j : ℕ} (start : 0 < j) (stop : j ≤ 3*Q) (p : Point Y) :
    IsLeast (range fun choice => (lists.installedCap late start stop choice).slack p)
      (lists.cap - (clockTarget late).idleTarget Q j (lists.observed p)) := by
  refine capRows_least late start stop lists.cap (EntryList.capped (lists.clock (!late)) lists.cap)
    lists.allRed lists.allRed_uses p (lists.observed p) ?_ ?_
  · have clk := lists.clock_least (!late) p
    have equivalent : (range fun k : Option C =>
        (EntryList.capped (lists.clock (!late)) lists.cap).value k p) =
        (range fun i => p.2 (lists.clock (!late) i)) ∪ {lists.cap} := by
      ext v
      constructor
      · rintro ⟨_|i,rfl⟩
        · exact Or.inr rfl
        · exact Or.inl ⟨i,rfl⟩
      · rintro (⟨i,rfl⟩|rfl)
        · exact ⟨some i,rfl⟩
        · exact ⟨none,rfl⟩
    change IsLeast (range fun k : Option C => (EntryList.capped (lists.clock (!late)) lists.cap).value k p) _
    rw [equivalent]
    cases late <;> exact clk
  · exact lists.resourcePacket.minimum_least (.inr 2) p

variable (clock : R → BlockingRow C) (resource : S → BlockingRow I)

/-- §3. A feasible outer point lies above the selected tangent in either clock
window. Both the cap and every normalized clock zero floor are used. -/
theorem above_clock {Q : ℕ} (cSmall rSmall)
    (norm : ∀ r, (clock r).totalWeight = 1) (zero : ∀ i, ∃ r, clock r = BlockingRow.zeroFloor i)
    {p : Point Y} (feas : Feasible (lists.polygonRow clock resource Q cSmall rSmall) p)
    (t : Fin Q) (late : Bool) :
    tangent Q (clockIndex t late) (lists.observed p).horizontal ≤ (lists.observed p).vertical := by
  let target := clockTarget late
  let entry := fun i => (lists.clockPacket late).minimum (.inl i) p
  obtain ⟨start,stop⟩ := clockIndex_bounds t late
  have point := lists.clock_feasible clock resource cSmall rSmall norm feas t late
  apply target.above_tangent_of_read_floors start stop (lists.observed p) entry {lists.cap} lists.positive
  · have least := lists.clock_least late p
    simp only [entry,lists.single_entry]
    cases late <;> exact least
  · intro i
    obtain ⟨r,hr⟩ := zero i
    have row := point r
    rw [hr,BlockingRow.zeroFloor_slack] at row
    exact row
  · rintro c rfl
    rw [target.lowered_value_eq_idleTarget start stop]
    obtain ⟨choice,attains⟩ := (lists.installedCap_least late start stop p).1
    have nonneg := feas ⟨t,.inl ⟨late,.inr choice⟩⟩
    exact sub_nonneg.mp (attains ▸ nonneg)

/-- §3. In the resource window there is no extra constant entry. -/
theorem above_resource {Q : ℕ} (cSmall rSmall)
    (norm : ∀ r, (resource r).totalWeight = 1) (zero : ∀ i, ∃ r, resource r = BlockingRow.zeroFloor i)
    {p : Point Y} (feas : Feasible (lists.polygonRow clock resource Q cSmall rSmall) p)
    (t : Fin Q) :
    tangent Q (resourceIndex t) (lists.observed p).horizontal ≤ (lists.observed p).vertical := by
  have point := lists.resource_feasible clock resource cSmall rSmall norm feas t
  obtain ⟨start,stop⟩ := resourceIndex_bounds t
  apply Target.resource.above_tangent_of_read_floors start stop (lists.observed p)
    (fun i => lists.resourcePacket.minimum (.inl i) p) ∅ lists.positive
  · simpa only [union_empty,Target.value] using lists.resource_least p
  · intro i
    obtain ⟨r,hr⟩ := zero i
    have row := point r
    rw [hr,BlockingRow.zeroFloor_slack] at row
    exact row
  · simp

end HirschJournal.FixedPolygon.ColorLists
