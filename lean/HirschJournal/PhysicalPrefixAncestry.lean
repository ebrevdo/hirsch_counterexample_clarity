import HirschJournal.PhysicalOutputAncestry

/-!
# Ancestry of an authored child output (§6)

A child-output floor or pair is authored at an intermediate attachment.
Positive coefficients persist in the unique full root output, so that
the same shared request route bounds the intermediate row.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

open SupportCount

variable {Client L C A : Type}
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype A] [DecidableEq L]

omit [Fintype Client] [Fintype L] [Fintype C] [Fintype A] [DecidableEq L] in
theorem AttachmentPrefix.extend_to_root {ms : List (ModulePlacement Client L C A)}
    {origin owner root : ModulePlacement Client L C A} {segment tail : List (Client × L × ℕ)}
    (first : AttachmentPrefix ms origin owner segment) (last : AttachmentChain ms owner root tail) :
    AttachmentChain ms origin root (segment ++ tail) := by
  induction first with
  | here => exact last
  | head parent attached height smaller ih =>
    exact .step parent attached height (ih last)

omit [Fintype Client] [Fintype L] [Fintype C] [Fintype A] [DecidableEq L] in
theorem propagated_split (ε : ℕ → ℝ) (segment tail : List (Client × L × ℕ))
    (out : PhysicalSpace Client L C →ₗ[ℝ] ℝ) :
    propagatedNormal ε (segment ++ tail) out =
      propagatedNormal ε tail (propagatedNormal ε segment out) := by
  induction segment generalizing out with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨parent,label,height⟩ := head
    exact ih _

omit [Fintype Client] [Fintype L] [Fintype C] [Fintype A] [DecidableEq L] in
/-- Nonnegative price coordinates and strictly positive height
multipliers preserve positivity from an earlier output. -/
theorem propagated_positive (ε : ℕ → ℝ) (hε : ∀ h, 0 < ε h)
    (tail : List (Client × L × ℕ)) (point : PhysicalSpace Client L C) (nonneg : 0 ≤ point)
    (out : PhysicalSpace Client L C →ₗ[ℝ] ℝ) (positive : 0 < out point) :
    0 < propagatedNormal ε tail out point := by
  induction tail generalizing out with
  | nil => exact positive
  | cons head rest ih =>
    obtain ⟨parent,label,height⟩ := head
    change 0 < propagatedNormal ε rest (priceNormal parent label + ε height • out) point
    apply ih
    change 0 < (point (parent,.common label false) + point (parent,.common label true)) +
      ε height * out point
    exact add_pos_of_nonneg_of_pos (add_nonneg (nonneg _) (nonneg _)) (mul_pos (hε _) positive)

/-- A floor or pair formed from the same class at an intermediate
attachment has the same upper ancestry bound as its full root output. -/
theorem physical_prefix_ancestry (first : L) (h H : ℕ)
    (roots : List (ResourceRequest Client L A (h+2*H))) (ε : ℕ → ℝ) (hε : ∀ h, 0 < ε h)
    (unique : ((modules first (h+2*H) roots (Placement.initial (Color := C) h H)).map Prod.fst).Nodup) :
    let ms := modules first (h+2*H) roots (Placement.initial (Color := C) h H)
    let _ : DecidableEq (Declared (entries ms)) := Classical.decEq _
    ∀ (k : ProducedClass ms) (owner : ModulePlacement Client L C A)
      (_hm : owner ∈ ms) (segment : List (Client × L × ℕ)),
    AttachmentPrefix ms (origin ms k) owner segment →
    ∀ (c d : C) (seed : Finset (Declared (entries ms))),
      (∀ i ∈ seed, let emb := declaredIn (entries ms)
        let value (color : C) := (propagatedNormal ε segment
          (directNormal (origin ms k).1 color (directOfLocal k.2))).comp (Coordinate.extend emb)
        0 < coefficient (value c) i ∨ 0 < coefficient (value d) i) →
      (Request.ancestorNames H (declaredList (entries ms) H .root) seed).card ≤ 2*(h+2*H)+4 := by
  classical
  let ms := modules first (h+2*H) roots (Placement.initial (Color := C) h H)
  dsimp only
  intro k owner hm segment part c d seed positive
  let emb := declaredIn (entries ms)
  let attach := reaches_root (Color := C) first h H roots
  let output := allPhysicalOutputs ms attach ε hε
  obtain ⟨root,_,tail,rest⟩ := attach owner hm
  let choiceRoot := Classical.choose (attach (origin ms k) (origin_mem ms k))
  let choicePath := Classical.choose (Classical.choose_spec (attach (origin ms k) (origin_mem ms k))).2
  have chosen : AttachmentChain ms (origin ms k) choiceRoot choicePath :=
    Classical.choose_spec (Classical.choose_spec (attach (origin ms k) (origin_mem ms k))).2
  have names : ∀ m ∈ ms, ∀ q ∈ ms, m.1 = q.1 → m = q :=
    fun m hm q hq eq => List.inj_on_of_nodup_map unique hm hq eq
  have path := (AttachmentChain.unique names chosen (part.extend_to_root rest)).2
  apply physical_two_color_ancestry first h H roots ε hε unique k c d seed
  intro i hi
  have extend (color : C) (hp : 0 < coefficient ((propagatedNormal ε segment
      (directNormal (origin ms k).1 color (directOfLocal k.2))).comp (Coordinate.extend emb)) i) :
      0 < coefficient (output.value k color) i := by
    change 0 < (propagatedNormal ε choicePath (directNormal (origin ms k).1 color (directOfLocal k.2)))
      (Coordinate.extend emb (Pi.basisFun ℝ (Declared (entries ms)) i))
    rw [path,propagated_split]
    apply propagated_positive ε hε
    · rw [Pi.basisFun_apply,Coordinate.extend_single]
      intro coord
      simp [Pi.single_apply]
      split <;> norm_num
    · exact hp
  exact (positive i hi).imp (extend c) (extend d)

end HirschJournal.Scheduler.Layout
