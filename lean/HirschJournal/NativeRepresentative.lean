import HirschJournal.SubtreeOutputs
import HirschJournal.PhysicalOutputs
import HirschJournal.PlacementAncestry

/-!
# Identifying the red representative for a native root class

The output of a native module-tree class has the same linear part and
affine offset as its actual root representative. The output does not
change its origin or color when it passes through a price attachment.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha T S : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Fintype C] [Fintype T] [Fintype S] [Nonempty L]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C Alpha → LevelSlice L C T S)

local notation "Name" => coordinateNames fallback ms time slope probes load
local notation "Native" => nativeSlice fallback ms time slope probes load

omit [Fintype L] [Nonempty L] in
private theorem local_class_of_direct {height : ℕ} (direct : DirectClass L)
    (valid : direct.valid height) :
    ∃ localClass : SupportCount.LocalClasses L height, directOfLocal localClass = direct := by
  cases direct with
  | leaf =>
    change height = 0 at valid
    subst height
    exact ⟨(),rfl⟩
  | f i =>
    have pos : 0 < height := valid
    cases height with
    | zero => omega
    | succ h => exact ⟨(false, i),rfl⟩
  | g i =>
    have pos : 0 < height := valid
    cases height with
    | zero => omega
    | succ h => exact ⟨(true, i),rfl⟩

omit [DecidableEq Client] [Fintype Client] [Fintype L] [Fintype C]
  [Fintype T] [Fintype S] [Nonempty L] in
private theorem produced_class_with_origin
    (owner : ModulePlacement Client L C Alpha) (hOwner : owner ∈ ms)
    (direct : DirectClass L) (hvalid : direct.valid owner.2.height) :
    ∃ produced : ProducedClass ms, origin ms produced = owner ∧ directOfLocal produced.2 = direct := by
  obtain ⟨i, hi⟩ := List.get_of_mem hOwner
  change ms[i] = owner at hi
  have hv : direct.valid ms[i].2.height := hi.symm ▸ hvalid
  obtain ⟨localClass, hl⟩ := local_class_of_direct direct hv
  exact ⟨⟨i,localClass⟩, hi, hl⟩

omit [Fintype Client] [Nonempty L] in
/-- At a root with zero local shift, an equality on the native class
is an equality of the actual supported red output, once its support
is read on the same declared coordinates. The displayed equality is
at the level of readings, before imposing any raise. -/
theorem native_root_reading
    (distinct : (ms.map Prod.fst).Nodup)
    (attach : ∀ m ∈ ms, ∃ root ∈ ms, ∃ path, AttachmentChain ms m root path)
    (ε shift : ℕ → ℝ) (heps : ∀ h, 0 < ε h) (ownerHeight : Client → ℕ)
    (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (scale : ∀ n ∈ ms, 0 < n.2.height → (load n).data.ε = ε n.2.height)
    (childShift : ∀ n ∈ ms, 0 < n.2.height → (load n).data.childShift = shift (n.2.height-1))
    (root : ModulePlacement Client L C Alpha) (hRoot : root ∈ ms) (atRoot : root.2.parent = none)
    (zeroShift : shift root.2.height = 0)
    (nativeClass : ((Native) root.2.height root).Class) :
    ∃ k : ProducedClass ms,
      (origin ms k).1 = (classRoute fallback ms time slope probes load root.2.height root nativeClass).client ∧
      directOfLocal k.2 = (classRoute fallback ms time slope probes load root.2.height root nativeClass).direct ∧
      ∀ c (y : Declared (entries ms) → ℝ),
      let full := Coordinate.extend (declaredIn (entries ms)) y
      let physical := allPhysicalOutputs ms attach ε heps
      let nativePoint := (full - shiftVector ownerHeight shift) ∘ (Name) root.2.height root
      physical.value k c y =
        ((Native) root.2.height root).output nativeClass c nativePoint +
          ((Native) root.2.height root).offset nativeClass c := by
  let route := classRoute fallback ms time slope probes load root.2.height root nativeClass
  obtain ⟨base,hBase,hClient,hValid,path⟩ := class_route_chain fallback ms time slope probes load
    root.2.height root hRoot rfl nativeClass (.root atRoot)
  change base.1 = route.client at hClient
  change route.direct.valid base.2.height at hValid
  have hPath : AttachmentChain ms base root route.path := by
    simpa only [List.append_nil] using path
  obtain ⟨k,hk,hdirect⟩ := produced_class_with_origin ms base hBase route.direct hValid
  let chosenRoot := Classical.choose (attach (origin ms k) (origin_mem ms k))
  let chosenPath := Classical.choose (Classical.choose_spec (attach (origin ms k) (origin_mem ms k))).2
  have hchoose : AttachmentChain ms (origin ms k) chosenRoot chosenPath :=
    Classical.choose_spec (Classical.choose_spec (attach (origin ms k) (origin_mem ms k))).2
  have hroute : AttachmentChain ms (origin ms k) root route.path := hk.symm ▸ hPath
  have pathEq := (AttachmentChain.unique (unique_client_of_nodup ms distinct) hchoose hroute).2
  refine ⟨k, (congrArg Prod.fst hk).trans hClient, hdirect, fun c y => ?_⟩
  let full := Coordinate.extend (declaredIn (entries ms)) y
  let native := full - shiftVector ownerHeight shift
  change propagatedNormal ε chosenPath (directNormal (origin ms k).1 c (directOfLocal k.2)) full =
    ((Native) root.2.height root).output nativeClass c (native ∘ (Name) root.2.height root) +
      ((Native) root.2.height root).offset nativeClass c
  rw [pathEq, hdirect, hk, hClient]
  have hGlobal : full = native + shiftVector ownerHeight shift := by
    dsimp [native]
    rw [sub_add_cancel]
  nth_rw 1 [hGlobal]
  rw [translated_output]
  have hnormal := native_output_normal fallback ms time slope probes load ε
    root.2.height root hRoot rfl scale nativeClass c native
  change ((Native) root.2.height root).output nativeClass c (native ∘ (Name) root.2.height root) =
    propagatedNormal ε route.path (directNormal route.client c route.direct) native at hnormal
  rw [← hnormal]
  have hoffset := native_output_offset fallback ms time slope probes load ε shift ownerHeight
    root.2.height root hRoot rfl owner scale childShift nativeClass c
  change outputOffset ownerHeight shift ε route.path (shift (ownerHeight route.client)) =
    shift root.2.height + ((Native) root.2.height root).offset nativeClass c at hoffset
  rw [hoffset, zeroShift, zero_add]

/-- Affine coordinate substitution preserves support of a read row. -/
theorem supported_of_affine_reading {I J : Type} [Fintype I]
    (out : (I → ℝ) →ₗ[ℝ] ℝ) (normal : (J → ℝ) →ₗ[ℝ] ℝ)
    (coord : J → I) (offset : J → ℝ) (a : ℝ)
    (agree : ∀ y, out y = normal (y ∘ coord - offset) + a)
    {U : Set I} (support : Supported (coord ⁻¹' U) normal) :
    Localization.supports (coefficient out) U := by
  classical
  have he : ∀ y, out y = normal (y ∘ coord) := by
    intro y
    have h₀ := agree 0
    change out 0 = normal (0 - offset) + a at h₀
    rw [map_zero, map_sub, map_zero] at h₀
    rw [agree y, map_sub]
    linarith
  intro i hi
  by_contra h
  unfold coefficient at hi
  rw [he] at hi
  have hz : ∀ j ∈ coord ⁻¹' U, (Pi.basisFun ℝ I i ∘ coord) j = 0 := by
    intro j hj
    have hne : i ≠ coord j := fun he => h (he.symm ▸ hj)
    simp [Pi.basisFun_apply, Function.comp_apply, hne]
  exact hi.ne' (support _ hz)

omit [Nonempty L] in
/-- A supported tight output in a native root chart is precisely
exhibited by an actual supported red representative of the same class. -/
theorem native_root_tight_red
    (distinct : (ms.map Prod.fst).Nodup)
    (attach : ∀ m ∈ ms, ∃ root ∈ ms, ∃ path, AttachmentChain ms m root path)
    (ε shift : ℕ → ℝ) (heps : ∀ h, 0 < ε h) (ownerHeight : Client → ℕ)
    (owner : ∀ n ∈ ms, ownerHeight n.1 = n.2.height)
    (scale : ∀ n ∈ ms, 0 < n.2.height → (load n).data.ε = ε n.2.height)
    (childShift : ∀ n ∈ ms, 0 < n.2.height → (load n).data.childShift = shift (n.2.height-1))
    (root : ModulePlacement Client L C Alpha) (hRoot : root ∈ ms) (atRoot : root.2.parent = none)
    (zeroShift : shift root.2.height = 0)
    (nativeClass : ((Native) root.2.height root).Class) :
    ∃ k : ProducedClass ms,
      (origin ms k).1 = (classRoute fallback ms time slope probes load root.2.height root nativeClass).client ∧
      ∀ c (U : Set (Declared (entries ms))) (y : Declared (entries ms) → ℝ)
      (timePhysical raise : ℝ),
      let coord := declaredNames fallback ms time slope probes load hRoot rfl
      let physical := allPhysicalOutputs ms attach ε heps
      let reading := ((Native) root.2.height root).output nativeClass c
      let offset := shiftVector (C := C) (L := L) ownerHeight shift ∘ (Name) root.2.height root
      Supported (coord ⁻¹' U) reading →
      reading (y ∘ coord - offset) + ((Native) root.2.height root).offset nativeClass c = raise →
        (physical.red k c raise).SupportedOn U ∧ (physical.red k c raise).slack (timePhysical,y) = 0 := by
  obtain ⟨k,horigin,_,hk⟩ := native_root_reading fallback ms time slope probes load distinct attach ε shift heps
    ownerHeight owner scale childShift root hRoot atRoot zeroShift nativeClass
  refine ⟨k, horigin, fun c U y actualTime raise => ?_⟩
  let coord := declaredNames fallback ms time slope probes load hRoot rfl
  let physical := allPhysicalOutputs ms attach ε heps
  let reading := ((Native) root.2.height root).output nativeClass c
  let offset := shiftVector (C := C) (L := L) ownerHeight shift ∘ (Name) root.2.height root
  have hRead (z : Declared (entries ms) → ℝ) :
      physical.value k c z = reading (z ∘ coord - offset) + ((Native) root.2.height root).offset nativeClass c := by
    have he := hk c z
    dsimp only at he
    convert he using 2
    apply congrArg reading
    funext i
    change z (coord i) - offset i =
      Coordinate.extend (declaredIn (entries ms)) z ((Name) root.2.height root i) - offset i
    rw [show ((Name) root.2.height root i) = declaredIn (entries ms) (coord i) from rfl,
      Coordinate.extend_at]
  change Supported (coord ⁻¹' U) reading →
    reading (y ∘ coord - offset) + ((Native) root.2.height root).offset nativeClass c = raise →
    (physical.red k c raise).SupportedOn U ∧ (physical.red k c raise).slack (actualTime,y) = 0
  intro hs ht
  refine ⟨supported_of_affine_reading _ reading coord offset _ hRead hs, ?_⟩
  rw [physical.red_slack, hRead, ht, sub_self]

end HirschJournal.Scheduler.Layout
