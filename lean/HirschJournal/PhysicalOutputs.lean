import HirschJournal.ModuleHierarchy
import HirschJournal.OutputRows
import HirschJournal.DeclaredScheduler
import HirschJournal.LayoutCounts

/-!
# Physical representatives on declared scheduler coordinates

The output for each produced class follows its actual price attachment
chain. The normal is homogeneous in the physical coordinates, and it
uses at least one declared coordinate of the originating class.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha K : Type}
variable [Fintype Client] [Fintype L] [Fintype C]

private theorem extend_nonnegative
    {I J : Type} (e : I ↪ J) (v : I → ℝ) (hv : 0 ≤ v) :
    0 ≤ Coordinate.extend e v := by
  intro j
  by_cases he : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := he
    rw [Coordinate.extend_at]
    exact hv i
  · rw [Coordinate.extend_outside _ _ he]
    exact le_rfl

omit [Fintype Client] in
private theorem declared_leaf {ms : List (ModulePlacement Client L C Alpha)}
    {m : ModulePlacement Client L C Alpha} (hm : m ∈ ms) {c : C}
    (height : m.2.height = 0) :
    ∃ i : Declared (entries ms), declaredIn (entries ms) i = (m.1, Slot.leaf c) := by
  let k := m.2.colorList c
  exact ⟨⟨(m.1, .leaf c), k, entry_of_module hm (by simp [Placement.slotKey, height, k])⟩, rfl⟩

omit [Fintype Client] in
private theorem declared_color {ms : List (ModulePlacement Client L C Alpha)}
    {m : ModulePlacement Client L C Alpha} (hm : m ∈ ms) {i : L} {c : C} {part : Bool}
    (height : 0 < m.2.height) :
    ∃ j : Declared (entries ms), declaredIn (entries ms) j = (m.1, Slot.color i part c) := by
  let k := m.2.colorList c
  exact ⟨⟨(m.1, .color i part c), k, entry_of_module hm (by simp [Placement.slotKey, height, k])⟩, rfl⟩

omit [Fintype Client] in
private theorem source_positive {ms : List (ModulePlacement Client L C Alpha)}
    {m : ModulePlacement Client L C Alpha} (hm : m ∈ ms) (c : C)
    (origin : DirectClass L) (hvalid : origin.valid m.2.height) :
    0 < directNormal m.1 c origin (Coordinate.extend (declaredIn (entries ms)) (fun _ => 1)) := by
  let e := declaredIn (entries ms)
  let v := Coordinate.extend e (fun _ => 1)
  have hv : 0 ≤ v := extend_nonnegative _ _ fun _ => zero_le_one
  have hone i (hi : ∃ j, e j = i) : v i = 1 := by
    obtain ⟨j, rfl⟩ := hi
    exact Coordinate.extend_at e (fun _ => 1) j
  cases origin with
  | leaf =>
    change m.2.height = 0 at hvalid
    change 0 < v (m.1, .leaf c)
    rw [hone _ (declared_leaf hm hvalid)]
    exact zero_lt_one
  | f i =>
    change 0 < m.2.height at hvalid
    change 0 < v (m.1, .common i false) + v (m.1, .color i false c)
    rw [hone _ (declared_color hm hvalid)]
    have hp : 0 ≤ v (m.1, .common i false) := hv _
    linarith only [hp]
  | g i =>
    change 0 < m.2.height at hvalid
    change 0 < (1/2 : ℝ) * (v (m.1, .common i false) + v (m.1, .common i true)) +
      v (m.1, .color i true c)
    rw [hone _ (declared_color hm hvalid)]
    have h₁ : 0 ≤ v (m.1, .common i false) := hv _
    have h₂ : 0 ≤ v (m.1, .common i true) := hv _
    linarith only [h₁, h₂]

omit [Fintype Client] [Fintype L] [Fintype C] in
private theorem propagated_positive (ε : ℕ → ℝ) (hε : ∀ h, 0 < ε h)
    (v : PhysicalSpace Client L C) (hv : 0 ≤ v) :
    ∀ path out, 0 < out v → 0 < propagatedNormal ε path out v := by
  intro path
  induction path with
  | nil => exact fun out h => h
  | cons a tail ih =>
    obtain ⟨client,i,h⟩ := a
    intro out hout
    apply ih
    exact add_pos_of_nonneg_of_pos (add_nonneg (hv _) (hv _)) (mul_pos (hε _) hout)

/-- Form the actual representatives from the given origin classes. The
selected path is unique once source clients occur at unique placements. -/
def outputsFromClasses (ms : List (ModulePlacement Client L C Alpha))
    (origin : K → ModulePlacement Client L C Alpha) (hOrigin : ∀ k, origin k ∈ ms)
    (direct : K → DirectClass L) (hDirect : ∀ k, (direct k).valid (origin k).2.height)
    (path : K → List (Client × L × ℕ))
    (ε : ℕ → ℝ) (hε : ∀ h, 0 < ε h) :
    Outputs (Declared (entries ms)) K C where
  value k c := (propagatedNormal ε (path k) (directNormal (origin k).1 c (direct k))).comp
    (Coordinate.extend (declaredIn (entries ms)))
  positive k c v hv := propagated_normal_nonnegative ε (fun h => (hε h).le) (path k)
    (origin k).1 c (direct k) _ (extend_nonnegative _ _ hv)
  uses k c := by
    refine ⟨fun _ => 1, ?_⟩
    exact propagated_positive ε hε _ (extend_nonnegative _ _ (fun _ => zero_le_one)) _
      (directNormal (origin k).1 c (direct k)) (source_positive (hOrigin k) c (direct k) (hDirect k))

variable [Nonempty L]

/-- Local output class of the actual finite class identifier. -/
def directOfLocal {height : ℕ} (k : SupportCount.LocalClasses L height) : DirectClass L := by
  by_cases h : height = 0
  · exact .leaf
  · have k' : Bool × L := by simpa [SupportCount.LocalClasses, h] using k
    exact if k'.1 then .g k'.2 else .f k'.2

omit [Fintype L] [Nonempty L] in
theorem directOfLocal_valid {height : ℕ} (k : SupportCount.LocalClasses L height) :
    (directOfLocal k).valid height := by
  unfold directOfLocal
  split
  · assumption
  · dsimp only
    split <;> exact Nat.pos_of_ne_zero ‹height ≠ 0›

def origin (ms : List (ModulePlacement Client L C Alpha)) (k : ProducedClass ms) :
    ModulePlacement Client L C Alpha := ms[k.1]

omit [Fintype Client] [Fintype L] [Fintype C] [Nonempty L] in
theorem origin_mem (ms : List (ModulePlacement Client L C Alpha)) (k : ProducedClass ms) :
    origin ms k ∈ ms := List.get_mem ..

/-- Global outputs indexed by exactly the actual finite produced classes. -/
def allPhysicalOutputs (ms : List (ModulePlacement Client L C Alpha))
    (attached : ∀ m ∈ ms, ∃ root ∈ ms, ∃ path, AttachmentChain ms m root path)
    (ε : ℕ → ℝ) (hε : ∀ h, 0 < ε h) :
    Outputs (Declared (entries ms)) (ProducedClass ms) C :=
  outputsFromClasses ms (origin ms) (origin_mem ms) (fun k => directOfLocal k.2)
    (fun k => directOfLocal_valid k.2)
    (fun k => Classical.choose (Classical.choose_spec
      (attached (origin ms k) (origin_mem ms k))).2) ε hε

/-- The represented resource coordinates form the image of origin clients
of the actual class family. -/
def RepresentedClient (ms : List (ModulePlacement Client L C Alpha)) :=
  {i : Client // ∃ k : ProducedClass ms, (origin ms k).1 = i}

def clientIn (ms : List (ModulePlacement Client L C Alpha)) : RepresentedClient ms ↪ Client :=
  ⟨Subtype.val, Subtype.val_injective⟩

abbrev ClientClass (ms : List (ModulePlacement Client L C Alpha)) (i : RepresentedClient ms) :=
  {k : ProducedClass ms // (origin ms k).1 = i.val}

instance (ms : List (ModulePlacement Client L C Alpha)) : Fintype (RepresentedClient ms) := by
  unfold RepresentedClient
  exact Fintype.ofFinite _

instance (ms : List (ModulePlacement Client L C Alpha)) (i : RepresentedClient ms) :
    Nonempty (ClientClass ms i) := by
  obtain ⟨k, hk⟩ := i.property
  exact ⟨⟨k, hk⟩⟩

instance (ms : List (ModulePlacement Client L C Alpha)) (i : RepresentedClient ms) :
    Fintype (ClientClass ms i) := Fintype.ofFinite _

end HirschJournal.Scheduler.Layout
