import HirschJournal.ProbeFloors
import HirschJournal.Join

/-!
# Clock floors at the reserved row capacity (§§3 and 6)

Unused jump labels have slope increment zero. Thus an incoming list of
n episodes uses its prescribed floors inside the common allocation of P
jump pairs. Padding neither changes a clock value nor adds a time break.
-/

noncomputable section

namespace HirschJournal.ClockFloors.Jumps

variable {I J : Type} [Fintype I] [Fintype J]

def extend (e : I ↪ J) (f : Jumps I) : Jumps J where
  time := Coordinate.extend e f.time
  size := Coordinate.extend e f.size
  nonneg j := by
    by_cases inside : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := inside
      simpa only [Coordinate.extend_at] using f.nonneg i
    · rw [Coordinate.extend_outside _ _ inside]

theorem extend_value (e : I ↪ J) (f : Jumps I) (x : ℝ) : (f.extend e).value x = f.value x := by
  apply congrArg (1+·)
  change (∑ j, Coordinate.extend e f.size j * max (x-Coordinate.extend e f.time j) 0) = ∑ i, f.size i * max (x-f.time i) 0
  have sum := Coordinate.sum_extend e (fun j => max (x - Coordinate.extend e f.time j) 0) f.size
  simpa only [mul_comm,Coordinate.extend_at] using sum

/-- §3. The actual n jump pairs fit into the P pairs reserved in §6. -/
def reserve {n P : ℕ} (room : n ≤ P) : (Fin n × Bool) ↪ (Fin P × Bool) where
  toFun x := (x.1.castLE room,x.2)
  inj' := by
    intro a b eq
    exact Prod.ext (Fin.ext (congrArg (fun q : Fin P × Bool => q.1.val) eq)) (congrArg (fun q : Fin P × Bool => q.2) eq)

end HirschJournal.ClockFloors.Jumps
