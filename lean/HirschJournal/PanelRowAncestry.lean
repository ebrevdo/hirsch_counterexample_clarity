import HirschJournal.HeightPanel
import HirschJournal.LocalAuthoredAncestry
import HirschJournal.PhysicalPrefixAncestry
import HirschJournal.SubtreeOutputs

/-!
# The ancestry of an actual authored height row (§6)

Rows using a child output follow that one class to its origin.
The remaining rows are supported on the common fields and at most
two colors of the authoring module.
-/

noncomputable section

open scoped BigOperators

namespace HirschJournal.Scheduler.Layout.Panel

open SupportCount

variable {Client L C A T P : Type} [DecidableEq Client] [DecidableEq L]
variable [Fintype Client] [Fintype L] [Nonempty L] [Fintype C] [Nonempty C]
variable [Fintype A] [Fintype T] [Fintype P]
variable (first : L) (h H : ℕ) (roots : List (ResourceRequest Client L A (h+2*H)))

private abbrev placed :=
  modules (Color := C) first (h+2*H) roots (Placement.initial h H)

variable (panel : Panel (T := T) (P := P) (placed (C := C) first h H roots))
variable (ε : ℕ → ℝ) (hε : ∀ h, 0 < ε h)
variable (allScales : ∀ p (m : ModulePlacement Client L C A), m ∈ placed (C := C) first h H roots →
  0 < m.2.height → (panel.load p m).data.ε = ε m.2.height)
variable (unique : ((placed (C := C) first h H roots).map Prod.fst).Nodup)

local notation "Global" => placed (C := C) first h H roots

private def coordinates (p : P) (t : ℕ) (m : ModulePlacement Client L C A)
    (hm : m ∈ (Global)) (height : m.2.height = t) :=
  declaredNames first (Global) (panel.time p) panel.slope (panel.probes p) (panel.load p) hm height

private abbrev slice (p : P) (t : ℕ) (m : ModulePlacement Client L C A) :=
  nativeSlice first (Global) (panel.time p) panel.slope (panel.probes p) (panel.load p) t m

private def physicalClass (p : P) (t : ℕ) (m : ModulePlacement Client L C A)
    (hm : m ∈ (Global)) (height : m.2.height = t) (k : (slice first h H roots panel p t m).Class) (c : C) :
    (Declared (entries (Global)) → ℝ) →ₗ[ℝ] ℝ :=
  ((slice first h H roots panel p t m).output k c).comp
    (LinearMap.pi fun i => LinearMap.proj (coordinates first h H roots panel p t m hm height i))

omit [Nonempty L] [Nonempty C] [Fintype P] in
include ε hε allScales unique in
set_option maxHeartbeats 350000 in
private theorem native_class_ancestry (p : P) (t : ℕ) (m : ModulePlacement Client L C A)
    (hm : m ∈ (Global)) (height : m.2.height = t)
    (k : (slice first h H roots panel p t m).Class)
    (c d : C) (seed : Finset (Declared (entries (Global))))
    (supported : ∀ i ∈ seed,
      0 < coefficient (physicalClass first h H roots panel p t m hm height k c) i ∨
      0 < coefficient (physicalClass first h H roots panel p t m hm height k d) i) :
    (by
      let _ : DecidableEq (Declared (entries (Global))) := Classical.decEq _
      exact (Request.ancestorNames H (declaredList (entries (Global)) H .root) seed).card) ≤
      2*(h+2*H)+4 := by
  classical
  let ms := (Global)
  let emb := declaredIn (entries ms)
  let load := panel.load p
  let route := classRoute first ms (panel.time p) panel.slope (panel.probes p) load t m k
  let complete := reaches_root (Color := C) first h H roots
  obtain ⟨root,_,tail,chain⟩ := complete m hm
  obtain ⟨source,here,same,valid,book⟩ := class_route_chain first ms (panel.time p) panel.slope
    (panel.probes p) load t m hm height k chain
  change source.1 = route.client at same
  change route.direct.valid source.2.height at valid
  change AttachmentChain ms source root (route.path ++ tail) at book
  obtain ⟨j,hj⟩ := List.get_of_mem here
  change ms[j] = source at hj
  have loc : route.direct.valid ms[j].2.height := by rw [hj]; exact valid
  obtain ⟨cls,he⟩ := class_of_valid_direct route.direct loc
  let produced : ProducedClass ms := ⟨j,cls⟩
  have atOrigin : origin ms produced = source := hj
  let pickedRoot := Classical.choose (complete (origin ms produced) (origin_mem ms produced))
  let pickedPath := Classical.choose (Classical.choose_spec
    (complete (origin ms produced) (origin_mem ms produced))).2
  have chosen : AttachmentChain ms (origin ms produced) pickedRoot pickedPath :=
    Classical.choose_spec (Classical.choose_spec (complete (origin ms produced) (origin_mem ms produced))).2
  have equivBook : AttachmentChain ms (origin ms produced) root (route.path ++ tail) := atOrigin.symm ▸ book
  have each : ∀ x ∈ ms, ∀ y ∈ ms, x.1 = y.1 → x = y :=
    fun x hx y hy same => List.inj_on_of_nodup_map unique hx hy same
  have path := (AttachmentChain.unique each chosen equivBook).2
  apply physical_two_color_ancestry first h H roots ε hε unique produced c d seed
  intro i hi
  let basis := Pi.basisFun ℝ (Declared (entries ms)) i
  let x := Coordinate.extend emb basis
  have xPos : 0 ≤ x := by
    change 0 ≤ Coordinate.extend emb (Pi.basisFun ℝ (Declared (entries ms)) i)
    rw [Pi.basisFun_apply,Coordinate.extend_single]
    intro coord
    simp [Pi.single_apply]
    split <;> norm_num
  have transfers (color : C) (pos : 0 < coefficient
      (physicalClass first h H roots panel p t m hm height k color) i) :
      0 < coefficient ((allPhysicalOutputs ms complete ε hε).value produced color) i := by
    have formula := native_output_normal first ms (panel.time p) panel.slope (panel.probes p)
      load ε t m hm height (allScales p) k color x
    have read : x ∘ coordinateNames first ms (panel.time p) panel.slope (panel.probes p) load t m =
        basis ∘ coordinates first h H roots panel p t m hm height := by
      funext v
      let j := coordinates first h H roots panel p t m hm height v
      change Coordinate.extend emb basis (emb j) = basis j
      exact Coordinate.extend_at emb basis j
    rw [read] at formula
    change 0 < (slice first h H roots panel p t m).output k color
      (basis ∘ coordinates first h H roots panel p t m hm height) at pos
    rw [formula] at pos
    change 0 < propagatedNormal ε pickedPath (directNormal (origin ms produced).1 color
      (directOfLocal produced.2)) x
    change directOfLocal produced.2 = route.direct at he
    rw [path,propagated_split,he,atOrigin,same]
    exact propagated_positive ε hε tail x xPos _ pos
  exact (supported i hi).imp (transfers c) (transfers d)

omit [Fintype P] in
include ε hε allScales unique in
set_option maxHeartbeats 500000 in
/-- All actual authored rows have logarithmic-depth ancestry plus the
fixed charge for the local labels at their source. -/
theorem authored_row_ancestry (t : ℕ) (r : panel.Authored first t) :
    (by
      let _ : DecidableEq (Declared (entries (Global))) := Classical.decEq _
      exact (Request.ancestorNames H (declaredList (entries (Global)) H .root)
        (Finset.univ.filter (fun i => 0 < coefficient (panel.normal first t r) i))).card) ≤
      2*(h+2*H)+8*Fintype.card L+4 := by
  classical
  let ms := (Global)
  let : DecidableEq (Declared (entries ms)) := Classical.decEq _
  let : DecidableEq (Coordinate Client L C) := Classical.decEq _
  obtain ⟨p,⟨j,hh⟩,row,authored⟩ := r
  let m := ms[j]
  have hm : m ∈ ms := List.get_mem ms j
  change m.2.height = t at hh
  let read := coordinates first h H roots panel p t m hm hh
  let f := physicalNormal first ms (panel.time p) panel.slope (panel.probes p) (panel.load p) hm hh row
  let seed := Finset.univ.filter fun i => 0 < coefficient f i
  let emb := declaredIn (entries ms)
  let measure (selected : Finset (Declared (entries ms))) :=
    (Request.ancestorNames H (declaredList (entries ms) H .root) selected).card
  change measure seed ≤ _
  have localCover (c d : C) (vanishes : ∀ x : Declared (entries ms) → ℝ,
      (∀ i, emb i ∈ originSlots m c d → x i = 0) → f x = 0) :
      measure seed ≤ 2*(h+2*H)+8*Fintype.card L+4 := by
    have subset : seed.image emb ⊆ originSlots m c d := by
      intro i hi
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
      by_contra unused
      have atZero : f (Pi.basisFun ℝ (Declared (entries ms)) v) = 0 := by
        apply vanishes
        intro a ha
        have ne : a ≠ v := by
          intro he
          subst a
          exact unused ha
        rw [Pi.basisFun_apply]
        exact Pi.single_eq_of_ne (M := fun _ : Declared (entries ms) => ℝ) ne (1 : ℝ)
      have hp : 0 < f (Pi.basisFun ℝ (Declared (entries ms)) v) := (Finset.mem_filter.mp hv).2
      rw [atZero] at hp
      exact (lt_irrefl _ hp)
    exact (local_origin_ancestry first h H roots ε unique m c d hm seed subset).trans
      (Nat.le_add_right ..)
  have classCover (k : (slice first h H roots panel p t m).Class) (c d : C)
      (bounded : ∀ i ∈ seed, 0 < coefficient (physicalClass first h H roots panel p t m hm hh k c) i ∨
        0 < coefficient (physicalClass first h H roots panel p t m hm hh k d) i) :
      measure seed ≤ 2*(h+2*H)+8*Fintype.card L+4 := by
    apply (native_class_ancestry first h H roots panel ε hε allScales unique p t m hm hh k c d seed bounded).trans
    omega
  have singleClass (k : (slice first h H roots panel p t m).Class) (c : C)
      (eq : f = physicalClass first h H roots panel p t m hm hh k c) :
      measure seed ≤ 2*(h+2*H)+8*Fintype.card L+4 := by
    apply classCover k c c
    intro i hi
    have hp : 0 < coefficient f i := (Finset.mem_filter.mp hi).2
    exact Or.inl (eq ▸ hp)
  have doubleClass (k : (slice first h H roots panel p t m).Class) (c d : C)
      (eq : f = physicalClass first h H roots panel p t m hm hh k c +
        physicalClass first h H roots panel p t m hm hh k d) :
      measure seed ≤ 2*(h+2*H)+8*Fintype.card L+4 := by
    apply classCover k c d
    intro i hi
    have hp : 0 < coefficient f i := (Finset.mem_filter.mp hi).2
    rw [eq] at hp
    have hpos : 0 < coefficient (physicalClass first h H roots panel p t m hm hh k c) i +
        coefficient (physicalClass first h H roots panel p t m hm hh k d) i := hp
    exact lt_or_lt_of_add_lt_add (by simpa only [zero_add] using hpos)
  cases t with
  | zero =>
    change C × Option Bool at row
    exact singleClass () row.1 rfl
  | succ dep =>
    have positive : 0 < m.2.height := by omega
    let any : C := Classical.choice inferInstance
    have w (c d : C) (x : Declared (entries ms) → ℝ)
        (vanish : ∀ i, emb i ∈ originSlots m c d → x i = 0) (i : L) :
        x (read (wCoord i)) = 0 := by
      apply vanish
      exact common_in_originSlots m c d i false positive
    have price (c d : C) (x : Declared (entries ms) → ℝ)
        (vanish : ∀ i, emb i ∈ originSlots m c d → x i = 0) (i : L) :
        x (read (pCoord i)) = 0 := by
      apply vanish
      exact common_in_originSlots m c d i true positive
    cases row with
    | wFloor i => exact localCover any any (fun x hz => w any any x hz i)
    | pFloor i =>
      apply localCover any any
      intro x hz
      change x (read (wCoord i)) + x (read (pCoord i)) = 0
      rw [w any any x hz i,price any any x hz i,add_zero]
    | pLink i => exact localCover any any (fun x hz => price any any x hz i)
    | fLink i c =>
      apply localCover c c
      intro x hz
      change x (read (fCoord i c)) = 0
      apply hz
      exact color_in_originSlots m c c i false positive (Or.inl rfl)
    | gLink i c =>
      apply localCover c c
      intro x hz
      change x (read (gCoord i c)) = 0
      apply hz
      exact color_in_originSlots m c c i true positive (Or.inl rfl)
    | fFloor i c => exact singleClass (.inl (i,false)) c rfl
    | gFloor i c => exact singleClass (.inl (i,true)) c rfl
    | yFloor k c => exact singleClass (.inr k) c rfl
    | fPair i colors => exact doubleClass (.inl (i,false)) colors.val.1 colors.val.2 rfl
    | gPair i colors => exact doubleClass (.inl (i,true)) colors.val.1 colors.val.2 rfl
    | yPair k colors => exact doubleClass (.inr k) colors.val.1 colors.val.2 rfl
    | price test =>
      apply localCover any any
      intro x hz
      change (∑ i : L, (panel.load p m).data.testWeight test i • HirschJournal.Scheduler.P i) (x ∘ read) = 0
      simp only [LinearMap.sum_apply,LinearMap.smul_apply,HirschJournal.Scheduler.P,W,
        LinearMap.add_apply,LinearMap.proj_apply]
      apply Finset.sum_eq_zero
      intro i _
      change (panel.load p m).data.testWeight test i * (x (read (wCoord i)) + x (read (pCoord i))) = 0
      rw [w any any x hz i,price any any x hz i,add_zero,mul_zero]
    | signal test =>
      apply localCover any any
      intro x hz
      change (∑ i : L, (panel.load p m).data.signalWeight test i • W i) (x ∘ read) = 0
      simp only [LinearMap.sum_apply,LinearMap.smul_apply,W,LinearMap.proj_apply]
      apply Finset.sum_eq_zero
      intro i _
      change (panel.load p m).data.signalWeight test i * x (read (wCoord i)) = 0
      rw [w any any x hz i,mul_zero]
    | child ignore => exact False.elim authored

omit [Fintype P] in
include ε hε allScales unique in
/-- The actual ordinary height installation retains precisely the
authored normals. Its certificate transfers the ancestry bound to every
label of the ordinary scheduler given to the driver. -/
theorem installed_ordinary_ancestry {depth : ℕ}
    (stage : panel.OwnedStage first depth) (gap : ℝ)
    (floors : ∀ i : Declared (entries (Global)), ∃ r : stage.installed.Row, ∃ w : ℝ, 0 < w ∧
      (stage.installed.rows r).normal =
        w • (LinearMap.proj i : (Declared (entries (Global)) → ℝ) →ₗ[ℝ] ℝ))
    (r : stage.installed.Row) :
    ((ordinarySystem (Global) (allPhysicalOutputs (Global) (reaches_root first h H roots) ε hε) H
      stage.installed.rows gap floors).rowAncestry (.inl r)).card ≤ 2*(h+2*H)+8*Fintype.card L+4 := by
  classical
  let : DecidableEq (Declared (entries (Global))) := Classical.decEq _
  obtain ⟨t,_,authored,equal⟩ := stage.owner r
  change (Request.ancestorNames H (declaredList (entries (Global)) H .root)
    (Finset.univ.filter (fun i => 0 < (stage.installed.rows r).coefficients i))).card ≤ _
  rw [equal]
  exact authored_row_ancestry first h H roots panel ε hε allScales unique t authored

end HirschJournal.Scheduler.Layout.Panel
