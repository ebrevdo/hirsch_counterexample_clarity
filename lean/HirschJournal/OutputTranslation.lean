import HirschJournal.ModuleHierarchy
import HirschJournal.ModuleShift

/-!
# Physical versus native output values

Each owner receives the translation of its own module height. Direct
outputs shift by the full local shift. Propagated outputs have the exact
affine offset obtained by accumulating this rule along their price chain.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

variable {Client L C : Type}

/-- The change from native to physical variables at a fixed probe. -/
def shiftVector (ownerHeight : Client → ℕ) (shift : ℕ → ℝ) :
    PhysicalSpace Client L C
  | (client, .leaf _) => shift (ownerHeight client)
  | (client, .common _ _) | (client, .color _ _ _) => shift (ownerHeight client) / 2

theorem price_shift (ownerHeight : Client → ℕ) (shift : ℕ → ℝ)
    (client : Client) (i : L) :
    priceNormal client i (shiftVector (C := C) ownerHeight shift) = shift (ownerHeight client) := by
  change shift (ownerHeight client) / 2 + shift (ownerHeight client) / 2 = _
  ring

theorem direct_shift (ownerHeight : Client → ℕ) (shift : ℕ → ℝ)
    (client : Client) (c : C) (origin : DirectClass L) :
    directNormal client c origin (shiftVector ownerHeight shift) = shift (ownerHeight client) := by
  cases origin with
  | leaf => rfl
  | f i =>
    change shift (ownerHeight client) / 2 + shift (ownerHeight client) / 2 = _
    ring
  | g i =>
    change (1/2 : ℝ) * priceNormal client i (shiftVector (C := C) ownerHeight shift) +
      shift (ownerHeight client) / 2 = _
    rw [price_shift]
    ring

/-- All prior native-to-physical offsets, from the origin outward. -/
def outputOffset (ownerHeight : Client → ℕ) (shift ε : ℕ → ℝ) :
    List (Client × L × ℕ) → ℝ → ℝ
  | [], initial => initial
  | (parent, _, height) :: tail, initial =>
    outputOffset ownerHeight shift ε tail (shift (ownerHeight parent) + ε height * initial)

theorem propagated_shift (ownerHeight : Client → ℕ) (shift ε : ℕ → ℝ)
    (path : List (Client × L × ℕ))
    (output : PhysicalSpace Client L C →ₗ[ℝ] ℝ) :
    propagatedNormal ε path output (shiftVector ownerHeight shift) =
      outputOffset ownerHeight shift ε path (output (shiftVector ownerHeight shift)) := by
  induction path generalizing output with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨parent,i,height⟩ := head
    rw [propagatedNormal, ih]
    simp only [outputOffset, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, price_shift]

/-- A representative at a translated point equals its native linear
reading plus exactly the accumulated child offsets. -/
theorem translated_output (ownerHeight : Client → ℕ) (shift ε : ℕ → ℝ)
    (point : PhysicalSpace Client L C) (path : List (Client × L × ℕ))
    (client : Client) (c : C) (origin : DirectClass L) :
    propagatedNormal ε path (directNormal client c origin)
        (point + shiftVector ownerHeight shift) =
      propagatedNormal ε path (directNormal client c origin) point +
        outputOffset ownerHeight shift ε path (shift (ownerHeight client)) := by
  rw [map_add, propagated_shift, direct_shift]

end HirschJournal.Scheduler.Layout
