import HirschJournal.PhysicalHierarchy
import HirschJournal.DeclaredScheduler

/-!
# The native module coordinates retain their declared names

The dependent disjoint sum used to build a child subtree projects onto
the coordinate names reserved by the request-layout traversal.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha T S : Type} [DecidableEq Client]
variable [Fintype L] [Fintype C] [Fintype T] [Fintype S]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C Alpha → LevelSlice L C T S)

abbrev nativeSlice (height : ℕ) (m : ModulePlacement Client L C Alpha) :=
  (toPhysicalTree fallback ms time slope probes load height m).build

/-- Exactly the W, p-W, F-W, G-p/2 and leaf names of the request layout. -/
def coordinateNames :
    (height : ℕ) → (m : ModulePlacement Client L C Alpha) →
      (nativeSlice fallback ms time slope probes load height m).Coord → Coordinate Client L C
  | 0, m, c => (m.1, .leaf c)
  | _height + 1, m, .inl i => (m.1, .common i false)
  | _height + 1, m, .inr (.inl i) => (m.1, .common i true)
  | _height + 1, m, .inr (.inr (.inl (i,c))) => (m.1, .color i false c)
  | _height + 1, m, .inr (.inr (.inr (.inl (i,c)))) => (m.1, .color i true c)
  | height + 1, m, .inr (.inr (.inr (.inr ⟨j,k⟩))) =>
    coordinateNames height ((children ms m.1 height).get j) k

/-- Every native field of an actual placed module is a declared scheduler
coordinate. No extra coordinates enter the transverse system. -/
theorem coordinate_names_declared :
    ∀ height (m : ModulePlacement Client L C Alpha), m ∈ ms → m.2.height = height →
      ∀ j : (nativeSlice fallback ms time slope probes load height m).Coord,
        ∃ key, (coordinateNames fallback ms time slope probes load height m j,key) ∈ entries ms := by
  intro height
  induction height with
  | zero =>
    intro m hm hh c
    exact ⟨m.2.colorList c, entry_of_module hm (by
      simp [Placement.slotKey, hh])⟩
  | succ height ih =>
    intro m hm hh j
    have hn : 0 < m.2.height := by omega
    rcases j with i | i
    · exact ⟨m.2.commonList, entry_of_module hm (by simp [Placement.slotKey, hn])⟩
    rcases i with i | i
    · exact ⟨m.2.commonList, entry_of_module hm (by simp [Placement.slotKey, hn])⟩
    rcases i with ⟨i,c⟩ | i
    · exact ⟨m.2.colorList c, entry_of_module hm (by simp [Placement.slotKey, hn])⟩
    rcases i with ⟨i,c⟩ | ⟨j,k⟩
    · exact ⟨m.2.colorList c, entry_of_module hm (by simp [Placement.slotKey, hn])⟩
    have hchild := mem_children_iff.mp (List.get_mem (children ms m.1 height) j)
    exact ih _ hchild.1 hchild.2.1 k

/-- Native fields land in the actual finite coordinate type of the driver. -/
def declaredNames {height : ℕ} {m : ModulePlacement Client L C Alpha} (hm : m ∈ ms)
    (hh : m.2.height = height) :
    (nativeSlice fallback ms time slope probes load height m).Coord → Declared (entries ms) :=
  fun i => ⟨coordinateNames fallback ms time slope probes load height m i,
    coordinate_names_declared fallback ms time slope probes load height m hm hh i⟩

end HirschJournal.Scheduler.Layout
