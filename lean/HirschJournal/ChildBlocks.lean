import HirschJournal.ModuleAlternative

/-!
# Descent to an individual child block

The installed subtree uses disjoint coordinate blocks for the children.
A row of a different child then vanishes on a motion of the selected
block. The local parent theorem becomes a genuine child-block vertex
statement at the selected label.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Blocks

variable {A : Type} {X : A → Type}

def projection (a : A) : ((Σ b, X b) → ℝ) →ₗ[ℝ] (X a → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj ⟨a, i⟩

def extension [DecidableEq A] (a : A) (d : X a → ℝ) : (Σ b, X b) → ℝ :=
  fun i => Pi.single (M := fun b => X b → ℝ) a d i.1 i.2

@[simp] theorem projection_extension_self [DecidableEq A] (a : A) (d : X a → ℝ) :
    projection a (extension a d) = d := by
  funext i
  change Pi.single (M := fun b => X b → ℝ) a d a i = d i
  rw [Pi.single_eq_same]

theorem projection_extension_other [DecidableEq A] {a b : A} (h : b ≠ a)
    (d : X a → ℝ) : projection b (extension a d) = 0 := by
  funext i
  change Pi.single (M := fun b => X b → ℝ) a d b i = 0
  rw [Pi.single_eq_of_ne h]
  rfl

theorem extension_zero_outside [DecidableEq A] {a : A} {U : Set (Σ b, X b)}
    {d : X a → ℝ} (h : ∀ i, (⟨a, i⟩ : Σ b, X b) ∉ U → d i = 0) :
    ∀ j ∉ U, extension a d j = 0 := by
  rintro ⟨b, j⟩ hj
  by_cases he : b = a
  · subst b
    change Pi.single (M := fun b => X b → ℝ) a d a j = 0
    rw [Pi.single_eq_same]
    exact h _ hj
  · change Pi.single (M := fun b => X b → ℝ) a d b j = 0
    rw [Pi.single_eq_of_ne he]
    rfl

theorem supported_composed_projection {a : A} {U : Set (Σ b, X b)}
    (f : (X a → ℝ) →ₗ[ℝ] ℝ) :
    Supported U (f.comp (projection a)) ↔
      Supported {i | (⟨a, i⟩ : Σ b, X b) ∈ U} f := by
  classical
  constructor
  · intro h d hd
    have hz : ∀ j ∈ U, extension a d j = 0 := by
      intro j hj
      exact extension_zero_outside (U := Uᶜ) (d := d)
        (fun i hi => hd i (by simpa using hi)) j (by simpa using hj)
    have he := h (extension a d) hz
    simpa only [LinearMap.comp_apply, projection_extension_self] using he
  · intro h d hd
    apply h
    intro i hi
    exact hd ⟨a, i⟩ hi

variable {L C T S : Type} [Fintype L] {K B : A → Type}

/-- A selected child has no nonzero two-sided direction. Its old rows and
the inherited raised floors are the only tight equations it needs to
keep. Other child blocks are fixed by the zero extension. -/
theorem child_block_direction_zero
    (data : ModuleData L C (Σ a, X a) (Σ a, K a) T S (Σ a, B a))
    (localOutput : ∀ a, K a → C → (X a → ℝ) →ₗ[ℝ] ℝ)
    (oldNormal : ∀ a, B a → (X a → ℝ) →ₗ[ℝ] ℝ)
    (outputForm : ∀ a k c, data.output ⟨a, k⟩ c = (localOutput a k c).comp (projection a))
    (rowForm : ∀ a r, data.childNormal ⟨a, r⟩ = (oldNormal a r).comp (projection a))
    {U : Set (Coord L C (Σ a, X a))} {point : Space L C (Σ a, X a)}
    (vertex : data.NoMotion U point) {label : L} (a : A)
    (eps : 0 < data.ε) (lam : 0 < data.lambda) (lamSmall : data.lambda < data.δ / 4)
    (δpos : 0 < data.δ)
    (positive : 0 < data.theta point label) (bounded : data.theta point label ≤ data.δ)
    (attached : ∀ k : K a, data.attach ⟨a, k⟩ = label)
    (raise : ∀ k c, 0 ≤ data.yRaise k c ∧ data.yRaise k c ≤ data.eta)
    (pairs : ∀ (k : K a) p, data.Retained U (.yPair ⟨a, k⟩ p) →
      16 * data.δ ≤ data.childValue point ⟨a, k⟩ p.val.1 + data.childValue point ⟨a, k⟩ p.val.2)
    (d : X a → ℝ) (hout : ∀ j, childCoord (⟨a, j⟩ : Σ a, X a) ∉ U → d j = 0)
    (hOld : ∀ r : B a, data.Tight U point (.child ⟨a, r⟩) → oldNormal a r d = 0)
    (hRaised : ∀ (k : K a) c, data.Retained U (.yFloor ⟨a,k⟩ c) →
      data.childValue point ⟨a,k⟩ c = data.theta point label + data.yRaise ⟨a,k⟩ c / data.ε →
      localOutput a k c d = 0) :
    d = 0 := by
  classical
  have hz := data.child_motion_zero_of_parent vertex eps lam lamSmall δpos positive bounded
    (fun k => k.1 = a) (by rintro ⟨b,k⟩ rfl; exact attached k) raise
    (by rintro ⟨b,k⟩ p rfl hPair; exact pairs k p hPair)
    (extension a d)
    (extension_zero_outside (U := {j | childCoord j ∈ U}) hout)
    (by
      rintro ⟨b,k⟩ c hb
      rw [outputForm, LinearMap.comp_apply, projection_extension_other hb, map_zero])
    (by
      rintro ⟨b,r⟩ ht
      rw [rowForm, LinearMap.comp_apply]
      by_cases hb : b = a
      · subst b
        rw [projection_extension_self]
        exact hOld r ht
      · rw [projection_extension_other hb, map_zero])
    (by
      rintro ⟨b,k⟩ c rfl hr he
      rw [outputForm, LinearMap.comp_apply, projection_extension_self]
      exact hRaised k c hr he)
  have h := congrArg (projection a) hz
  simpa only [projection_extension_self, map_zero] using h

end HirschJournal.Scheduler.Blocks
