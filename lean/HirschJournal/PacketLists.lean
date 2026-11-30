import HirschJournal.PolygonRows
import HirschJournal.Normalize

/-!
# The three lists of a color (§3)

Each clock entry reads a single clock coordinate. Its idle list also contains
a constant cap. A resource coordinate is the minimum of its own raised red
slacks divided by the scale. As an idle list the resource uses all such slacks.
-/

noncomputable section

open Set AffineMap
open scoped BigOperators

namespace HirschJournal.FixedPolygon

variable {Y : Type} [Fintype Y]

/-- A finite nonempty list of affine expressions with nonnegative transverse normals. -/
structure EntryList (Y : Type) [Fintype Y] where
  Index : Type
  [indices : Fintype Index]
  [nonempty : Nonempty Index]
  value : Index → Point Y →ᵃ[ℝ] ℝ
  positive : ∀ k i, 0 ≤ ExpansionRows.coefficient (value k) i

attribute [instance] EntryList.indices EntryList.nonempty

namespace EntryList

def uses (a : EntryList Y) := ∀ k, ∃ i, 0 < ExpansionRows.coefficient (a.value k) i

/-- §3. The expression read at a clock coordinate. -/
def coordinate (i : Y) : Point Y →ᵃ[ℝ] ℝ :=
  ((LinearMap.proj i).comp (LinearMap.snd ℝ ℝ (Y → ℝ))).toAffineMap

@[simp] theorem coordinate_coeff (i j : Y) [DecidableEq Y] :
    ExpansionRows.coefficient (coordinate i) j = if i = j then 1 else 0 := by
  simp [ExpansionRows.coefficient,coordinate,Pi.basisFun_apply,Pi.single_apply]

/-- A real clock entry used as a target has a unique representative. -/
def single (i : Y) : EntryList Y where
  Index := Unit
  value _ := coordinate i
  positive _ j := by classical simp [coordinate_coeff]; split <;> norm_num

theorem single_uses (i : Y) : (single i).uses := by
  classical exact fun _ => ⟨i,by simp [single,coordinate_coeff]⟩

/-- §3. A clock used in an idle position can contribute a coordinate or its cap. -/
def capped {C : Type} [Fintype C] (coord : C → Y) (cap : ℝ) : EntryList Y where
  Index := Option C
  value := Option.elim' (AffineMap.const ℝ _ cap) (fun c => coordinate (coord c))
  positive k j := by
    classical
    cases k with
    | none => simp [ExpansionRows.coefficient]
    | some c => exact (single (coord c)).positive () j

/-- §3. The affine expression whose value is a blocking row's slack. -/
def rowSlack (r : BlockingRow Y) : Point Y →ᵃ[ℝ] ℝ :=
  (r.normal.comp (LinearMap.snd ℝ ℝ (Y → ℝ))).toAffineMap -
    r.bound.comp (LinearMap.fst ℝ ℝ (Y → ℝ)).toAffineMap

theorem rowSlack_apply (r : BlockingRow Y) (p : Point Y) : rowSlack r p = r.slack p := rfl

@[simp] theorem rowSlack_coeff (r : BlockingRow Y) (j : Y) :
    ExpansionRows.coefficient (rowSlack r) j = r.coefficients j := by
  classical
  simp [rowSlack,ExpansionRows.coefficient,BlockingRow.normal,Pi.basisFun_apply,Pi.single_apply]

/-- A resource target uses exactly the classes of its own client. -/
def resource {K : Type} [Fintype K] [Nonempty K] (red : K → BlockingRow Y) (ε : ℝ) (eps : 0 < ε) :
    EntryList Y where
  Index := K
  value k := ε⁻¹ • rowSlack (red k)
  positive k j := by
    change 0 ≤ ε⁻¹ * ExpansionRows.coefficient (rowSlack (red k)) j
    rw [rowSlack_coeff]
    exact mul_nonneg (inv_pos.mpr eps).le ((red k).nonneg_coefficients j)

theorem resource_uses {K : Type} [Fintype K] [Nonempty K] (red : K → BlockingRow Y)
    (ε : ℝ) (eps : 0 < ε) : (resource red ε eps).uses := by
  intro k
  obtain ⟨j,hj⟩ := (red k).exists_pos_coefficient
  refine ⟨j,?_⟩
  change 0 < ε⁻¹ * ExpansionRows.coefficient (rowSlack (red k)) j
  rw [rowSlack_coeff]
  exact mul_pos (inv_pos.mpr eps) hj

end EntryList

/-- Use the target entries and idle minima simultaneously in the finite packet. -/
def Packet.ofLists {I : Type} [Fintype I] (target : I → EntryList Y)
    (uses : ∀ i, (target i).uses) (idle : Fin 3 → EntryList Y) : Packet I Y := by
  let list := Sum.elim target idle
  exact {
    Entry := fun k => (list k).Index
    entry := fun k => (list k).value
    monotone := fun k => (list k).positive
    targetUses := uses }

/-- §3. The actual clock coordinates and raised scheduler output rows of one
color. Resource clients range over the represented clients, each of which has
at least one class. -/
structure ColorLists (Clock Client Y : Type) [Fintype Y] where
  clock : Bool → Clock → Y
  Class : Client → Type
  [classes : ∀ i, Fintype (Class i)]
  [represented : ∀ i, Nonempty (Class i)]
  red : ∀ i, Class i → BlockingRow Y
  cap : ℝ
  ε : ℝ
  positive : 0 < ε

attribute [instance] ColorLists.classes ColorLists.represented

namespace ColorLists

variable {Clock Client : Type} [Fintype Clock] [Fintype Client] [Nonempty Client]
variable (lists : ColorLists Clock Client Y)

/-- The two capped clocks and the joint list of all red representatives. -/
def idle : Fin 3 → EntryList Y := by
  let i : Client := Classical.choice inferInstance
  let _ : Nonempty (Σ i, lists.Class i) := ⟨⟨i,Classical.choice (lists.represented i)⟩⟩
  exact ![EntryList.capped (lists.clock false) lists.cap, EntryList.capped (lists.clock true) lists.cap,
    EntryList.resource (K := Σ i, lists.Class i) (fun k => lists.red k.1 k.2) lists.ε lists.positive]

def clockPacket (late : Bool) : Packet Clock Y :=
  Packet.ofLists (fun c => EntryList.single (lists.clock late c))
    (fun _ => EntryList.single_uses _) lists.idle

def resourcePacket : Packet Client Y :=
  Packet.ofLists (fun i => EntryList.resource (lists.red i) lists.ε lists.positive)
    (fun i => EntryList.resource_uses (lists.red i) lists.ε lists.positive) lists.idle

/-- §6. A target resource coordinate gives exactly one choice per class of its client. -/
theorem resource_choices (i : Client) :
    Fintype.card (lists.resourcePacket.Entry (.inl i)) = Fintype.card (lists.Class i) := rfl

omit [Fintype Client] [Nonempty Client] in
/-- §6. Either idle clock gives its real entries together with one cap choice. -/
theorem clock_choices (late : Bool) :
    Fintype.card ((EntryList.capped (lists.clock late) lists.cap).Index) = Fintype.card Clock + 1 :=
  Fintype.card_option

end ColorLists
end HirschJournal.FixedPolygon
