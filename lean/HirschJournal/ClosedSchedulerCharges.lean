import HirschJournal.SchedulerFootprints

/-!
# The resource charge contains the scheduler-side request ancestors (§6)

The origin and every used request step carry declared scheduler slots.
For a slot charged at a step, its own ancestors are read on the tail
beyond that step. They are already charged by the same resource path.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

open SupportCount

variable {Client L C A : Type}
variable [DecidableEq (Coordinate Client L C)]

private theorem direct_charge_declared {p : Placement Client L C A}
    (client : Client) (cls : DirectClass L) (color : C) (valid : cls.valid p.height)
    {entry : Coordinate Client L C} (used : entry ∈ (chargedOrigin client cls).charge color) :
    ∃ slot : Slot L C, entry = (client,slot) ∧ slot.readable color ∧ ∃ k, p.slotKey slot = some k := by
  cases cls with
  | leaf =>
    change p.height = 0 at valid
    simp only [chargedOrigin, OutputOrigin.charge, Finset.mem_singleton] at used
    exact ⟨.leaf color,used,rfl,p.colorList color,by simp [Placement.slotKey,valid]⟩
  | f i =>
    change 0 < p.height at valid
    simp only [chargedOrigin, OutputOrigin.charge, Finset.mem_insert, Finset.mem_singleton] at used
    rcases used with he | he
    · exact ⟨.common i false,he,trivial,p.commonList,by simp [Placement.slotKey,valid]⟩
    · exact ⟨.color i false color,he,rfl,p.colorList color,by simp [Placement.slotKey,valid]⟩
  | g i =>
    change 0 < p.height at valid
    simp only [chargedOrigin, OutputOrigin.charge, Finset.mem_insert, Finset.mem_singleton] at used
    rcases used with he | he | he
    · exact ⟨.common i false,he,trivial,p.commonList,by simp [Placement.slotKey,valid]⟩
    · exact ⟨.common i true,he,trivial,p.commonList,by simp [Placement.slotKey,valid]⟩
    · exact ⟨.color i true color,he,rfl,p.colorList color,by simp [Placement.slotKey,valid]⟩

private theorem step_charge_declared [DecidableEq L] (first : L) (ε : ℕ → ℝ)
    (step : ResourceStep Client L C A) (color : C)
    (read : ∃ next, step.placement.route first step.parent step.option = some next)
    {entry : Coordinate Client L C} (used : entry ∈ (stepCharge ε step).charge color) :
    ∃ slot : Slot L C, entry = (step.parent,slot) ∧ slot.readable color ∧
      ∃ k, step.placement.slotKey slot = some k := by
  obtain ⟨child,parent,p,opt⟩ := step
  obtain ⟨next,read⟩ := read
  cases opt with
  | price i =>
    by_cases positive : 0 < p.height
    · simp only [stepCharge, chargedPrice, Advance.charge, Finset.mem_insert, Finset.mem_singleton] at used
      rcases used with he | he
      · exact ⟨.common i false,he,trivial,p.commonList,by simp [Placement.slotKey,positive]⟩
      · exact ⟨.common i true,he,trivial,p.commonList,by simp [Placement.slotKey,positive]⟩
    · simp [Placement.route,positive] at read
  | common i part letter =>
    by_cases legal : 0 < p.height ∧ 0 < p.commonDepth
    · simp only [stepCharge, Advance.charge, Finset.mem_singleton] at used
      exact ⟨.common i part,used,trivial,p.commonList,by simp [Placement.slotKey,legal.1]⟩
    · simp [Placement.route,legal] at read
  | color i part letter =>
    simp only [stepCharge, Advance.charge, Finset.mem_singleton] at used
    refine ⟨p.colorSlot i part color,used,?_,?_⟩
    · by_cases zero : p.height = 0 <;> simp [Placement.colorSlot, zero, Slot.readable]
    · by_cases zero : p.height = 0
      · exact ⟨p.colorList color,by simp [Placement.colorSlot,Placement.slotKey,zero]⟩
      · exact ⟨p.colorList color,by simp [Placement.colorSlot,Placement.slotKey,zero,Nat.pos_of_ne_zero zero]⟩

variable [Fintype L] [Fintype C] [Fintype A] [DecidableEq L]
variable [DecidableEq (ResourceStep Client L C A)]

/-- The canonical charge union for one input row's represented clients. -/
def routeFootprint
    (row : Finset Client) (route : Client → List (ResourceStep Client L C A))
    (cls : Client → DirectClass L) (color : C) (ε : ℕ → ℝ) : Finset (Coordinate Client L C) :=
  (row.biUnion (fun c => (route c).toFinset)).biUnion (fun e => (stepCharge ε e).charge color) ∪
    row.biUnion (fun c => (chargedOrigin c (cls c)).charge color)

/-- The charge sets for any family of representatives are closed under the
actual scheduler request ancestors of their charged coordinates. -/
theorem routeFootprint_closed (first : L) (h H : ℕ)
    (roots : List (ResourceRequest Client L A (h+2*H)))
    (row : Finset Client) (place : Client → Placement Client L C A)
    (route : Client → List (ResourceStep Client L C A)) (cls : Client → DirectClass L)
    (color : C) (ε : ℕ → ℝ)
    (unique : ((modules first (h+2*H) roots (Placement.initial (Color := C) h H)).map Prod.fst).Nodup)
    (admitted : ∀ c ∈ row, ((c,place c),route c) ∈
      tracedModules first (h+2*H) roots (Placement.initial h H) (fun _ => []))
    (valid : ∀ c ∈ row, (cls c).valid (place c).height) :
    let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
    let ms := modules first (h+2*H) roots p
    Request.ancestorNames H (schedulerList (entries ms) H .root) (routeFootprint row route cls color ε) ⊆
      routeFootprint row route cls color ε := by
  let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
  let ms := modules first (h+2*H) roots p
  let traced := tracedModules first (h+2*H) roots p (fun _ => [])
  let e := entries ms
  let F := routeFootprint row route cls color ε
  change Request.ancestorNames H (schedulerList e H .root) F ⊆ F
  have names : (e.map Prod.fst).Nodup := entries_nodup unique
  have footprint_edge {c : Client} (hc : c ∈ row) {step : ResourceStep Client L C A} (hs : step ∈ route c)
      {i : Coordinate Client L C} (hi : i ∈ (stepCharge ε step).charge color) : i ∈ F := by
    apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨step,Finset.mem_biUnion.mpr ⟨c,hc,List.mem_toFinset.mpr hs⟩,hi⟩
  have use_slot {client : Client} {place : Placement Client L C A} {tail : List (ResourceStep Client L C A)}
      (hr : ((client,place),tail) ∈ traced) {c : Client} (hc : c ∈ row) (sub : tail ⊆ route c)
      {slot : Slot L C} (reads : slot.readable color) {key : ListKey Client L C A}
      (live : place.slotKey slot = some key)
      {path : List (Coordinate Client L C)} (named : ((client,slot),path) ∈
        Request.namedPaths H (schedulerList e H .root) (fun i => [i]))
      {ancestor : Coordinate Client L C} (inside : ancestor ∈ path) (entry : (client,slot) ∈ F) :
      ancestor ∈ F := by
    have parent : (client,place) ∈ ms := by
      change (client,place) ∈ modules first (h+2*H) roots p
      rw [← traced_modules_project first (h+2*H) roots p (fun _ => [])]
      exact List.mem_map_of_mem (f := Prod.fst) hr
    have scopes := traced_has_scopes (C := C) first h H roots _ hr
    rcases scheduler_ancestors_charged names scopes slot color reads live
      (entry_of_module parent live) named ancestor inside ε with same | ⟨step,hm,hstep⟩
    · exact same.symm ▸ entry
    · exact footprint_edge hc (sub hm) hstep
  intro ancestor hanc
  rcases Request.mem_ancestorNames.mp hanc with direct | ⟨i,path,named,active,inside⟩
  · exact direct
  · rcases Finset.mem_union.mp active with edgeSide | originSide
    · obtain ⟨step, edgeMem, used⟩ := Finset.mem_biUnion.mp edgeSide
      obtain ⟨c,hc,inTrace⟩ := Finset.mem_biUnion.mp edgeMem
      obtain ⟨leading,tail,split⟩ := List.append_of_mem (List.mem_toFinset.mp inTrace)
      have ht : (route c) = leading ++ step::tail := split
      obtain ⟨atParent, legal⟩ := traced_edge_at_parent (C := C) first h H roots _ (admitted c hc) leading step tail ht
      obtain ⟨slot, rfl, readable, key, live⟩ := step_charge_declared first ε step color legal used
      have sub : tail ⊆ route c := by
        intro s hs
        rw [ht]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hs)
      exact use_slot atParent hc sub readable live named inside active
    · obtain ⟨c,hc,used⟩ := Finset.mem_biUnion.mp originSide
      obtain ⟨slot,rfl,readable,key,live⟩ := direct_charge_declared c (cls c) color (valid c hc) used
      exact use_slot (admitted c hc) hc (fun _ hs => hs) readable live named inside active

end HirschJournal.Scheduler.Layout

namespace HirschJournal.Request

/-- Passing to a smaller group of retained coordinates cannot increase its
named ancestry. -/
theorem ancestorNames_mono {I A : Type} [Fintype A] [DecidableEq I] (d : ℕ)
    (roots : List (Request I A d)) {a b : Finset I} (sub : a ⊆ b) :
    ancestorNames d roots a ⊆ ancestorNames d roots b := by
  intro i belongs
  rcases mem_ancestorNames.mp belongs with simple | ⟨c,path,found,used,below⟩
  · exact mem_ancestorNames.mpr (Or.inl (sub simple))
  · exact mem_ancestorNames.mpr (Or.inr ⟨c,path,found,sub used,below⟩)

end HirschJournal.Request

namespace HirschJournal.Scheduler.Layout

open SupportCount

variable {Client L C A : Type} [Fintype Client] [Fintype L] [Fintype C] [Fintype A] [DecidableEq L]

/-- The original resource ancestor bound controls the declared scheduler
ancestor budget of an entire family of supported representatives. -/
theorem scheduler_declared_charge (first : L) (h H : ℕ)
    (roots : List (ResourceRequest Client L A (h+2*H)))
    (row : Finset Client) (place : Client → Placement Client L C A)
    (route : Client → List (ResourceStep Client L C A)) (cls : Client → DirectClass L)
    (color : C) (ε : ℕ → ℝ)
    (unique : ((modules first (h+2*H) roots (Placement.initial (Color := C) h H)).map Prod.fst).Nodup)
    (admitted : ∀ c ∈ row, ((c,place c),route c) ∈
      tracedModules first (h+2*H) roots (Placement.initial h H) (fun _ => []))
    (valid : ∀ c ∈ row, (cls c).valid (place c).height) :
    let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
    let ms := modules first (h+2*H) roots p
    let _ : DecidableEq Client := Classical.decEq _
    let _ : DecidableEq (Declared (entries ms)) := Classical.decEq _
    let _ : DecidableEq (Coordinate Client L C) := Classical.decEq _
    ∃ F : Finset (Coordinate Client L C),
      (∀ c ∈ row, support (propagatedNormal ε (priceTrail (route c))
        (directNormal c color (cls c))) ⊆ F) ∧
      ∀ names : Finset (Declared (entries ms)), names.image (declaredIn (entries ms)) ⊆ F →
        (Request.ancestorNames H (declaredList (entries ms) H .root) names).card ≤
          5*(Request.ancestorNames (h+2*H) roots row).card := by
  let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
  let ms := modules first (h+2*H) roots p
  dsimp only
  let : DecidableEq Client := Classical.decEq _
  let : DecidableEq (Coordinate Client L C) := Classical.decEq _
  let : DecidableEq (ResourceStep Client L C A) := Classical.decEq _
  let : DecidableEq (Declared (entries ms)) := Classical.decEq _
  obtain ⟨F, explicitly, combined, singles, count⟩ := resource_footprint_from_input first h H roots row
    (fun _ => 1) place route cls color ε unique admitted
  have closed := routeFootprint_closed first h H roots row place route cls color ε unique admitted valid
  have hexp : F = routeFootprint row route cls color ε := explicitly
  rw [← hexp] at closed
  refine ⟨F, singles, fun names subset => ?_⟩
  let emb := declaredIn (entries ms)
  have mapped :
      (Request.ancestorNames H (declaredList (entries ms) H .root) names).image emb =
      Request.ancestorNames H (schedulerList (entries ms) H .root) (names.image emb) := by
    rw [← Request.ancestorNames_embed, rename_declaredList]
  have hsub : Request.ancestorNames H (schedulerList (entries ms) H .root) (names.image emb) ⊆ F :=
    (Request.ancestorNames_mono _ _ subset).trans closed
  rw [← Finset.card_image_of_injective _ emb.injective, mapped]
  exact (Finset.card_le_card hsub).trans count

end HirschJournal.Scheduler.Layout
