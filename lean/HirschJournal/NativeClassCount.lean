import HirschJournal.SubtreeOutputs
import HirschJournal.LocalAuthoredAncestry

/-!
# Counting the actual native attachment classes (§6)

A class is specified uniquely by its direct source and the path to its
current attachment. Under the unique occurrence names of the routed
forest, this identifiers injects into the finite produced classes.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

open SupportCount

variable {Client L C A T S : Type} [DecidableEq Client]
variable [Fintype Client] [Fintype L] [Nonempty L] [Fintype C] [Fintype T] [Fintype S]
variable (first : L) (ms : List (ModulePlacement Client L C A))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C A → LevelSlice L C T S)

local notation "Native" => nativeSlice first ms time slope probes load
local notation "Route" => classRoute first ms time slope probes load

private def ClassRoute.target (r : ClassRoute Client L) : Client :=
  (r.path.getLast?.map Prod.fst).getD r.client

omit [Fintype Client] [Nonempty L] in
private theorem class_target :
    ∀ height (m : ModulePlacement Client L C A) (k : ((Native) height m).Class),
      ((Route) height m k).target = m.1 := by
  intro h m k
  cases h with
  | zero => rfl
  | succ h =>
    rcases k with ⟨i,b⟩ | ⟨j,k⟩
    · cases b <;> rfl
    · simp [ClassRoute.target,classRoute,List.getLast?_append]

omit [Fintype Client] [Nonempty L] in
/-- The route is injective on the native class index of one actual module. -/
theorem native_class_route_injective (unique : (ms.map Prod.fst).Nodup) :
    ∀ height (m : ModulePlacement Client L C A), Function.Injective ((Route) height m) := by
  intro height
  induction height with
  | zero =>
    intro m a b _
    change Unit at a b
    cases a
    cases b
    rfl
  | succ height ih =>
    intro m x y same
    rcases x with ⟨i,bit⟩ | ⟨j,k⟩ <;> rcases y with ⟨i',bit'⟩ | ⟨j',k'⟩
    · cases bit <;> cases bit' <;>
        simp_all [classRoute] <;> rfl
    · have h := congrArg (fun route : ClassRoute Client L => route.path.length) same
      cases bit <;> simp [classRoute] at h
    · have h := congrArg (fun route : ClassRoute Client L => route.path.length) same
      cases bit' <;> simp [classRoute] at h
    · let ch := (children ms m.1 height).get j
      let ch' := (children ms m.1 height).get j'
      let a := (Route) height ch k
      let a' := (Route) height ch' k'
      have client := congrArg ClassRoute.client same
      change a.client = a'.client at client
      have direct := congrArg ClassRoute.direct same
      change a.direct = a'.direct at direct
      have path := congrArg ClassRoute.path same
      let i := (ch.2.parent.map Prod.snd).getD first
      let i' := (ch'.2.parent.map Prod.snd).getD first
      change a.path ++ [(m.1,i,height+1)] = a'.path ++ [(m.1,i',height+1)] at path
      have length : a.path.length = a'.path.length := by
        have h := congrArg List.length path
        simpa only [List.length_append,List.length_cons,List.length_nil,Nat.add_right_cancel_iff] using h
      have matchPaths := (List.append_inj path length).1
      have matchRoutes : a = a' := by
        generalize a = x at client direct matchPaths ⊢
        generalize a' = y at client direct matchPaths ⊢
        cases x
        cases y
        congr
      have sameChild : ch.1 = ch'.1 :=
        (class_target first ms time slope probes load height ch k).symm.trans
          ((congrArg ClassRoute.target matchRoutes).trans
            (class_target first ms time slope probes load height ch' k'))
      have within : ch ∈ ms := (mem_children_iff.mp (List.get_mem (children ms m.1 height) j)).1
      have within' : ch' ∈ ms := (mem_children_iff.mp (List.get_mem (children ms m.1 height) j')).1
      have eqChild := List.inj_on_of_nodup_map unique within within' sameChild
      have childrenNodup : (children ms m.1 height).Nodup := unique.of_map.filter _
      have eqIndex : j = j' := childrenNodup.injective_get eqChild
      subst j'
      have co := ih ch matchRoutes
      subst k'
      rfl

variable (unique : (ms.map Prod.fst).Nodup)
variable (attach : ∀ m ∈ ms, ∃ root ∈ ms, ∃ path, AttachmentChain ms m root path)

omit [Fintype Client] [Nonempty L] in
include attach in
private theorem class_has_origin (height : ℕ) (m : ModulePlacement Client L C A) (hm : m ∈ ms)
    (hh : m.2.height = height) (native : ((Native) height m).Class) :
    ∃ k : ProducedClass ms,
      (origin ms k).1 = ((Route) height m native).client ∧
      directOfLocal k.2 = ((Route) height m native).direct ∧
      ∃ root path, AttachmentChain ms (origin ms k) root
        (((Route) height m native).path ++ path) ∧ AttachmentChain ms m root path := by
  obtain ⟨root,_,tail,chain⟩ := attach m hm
  obtain ⟨source,occurs,byName,valid,chainAtSource⟩ :=
    class_route_chain first ms time slope probes load height m hm hh native chain
  obtain ⟨j,hj⟩ := List.get_of_mem occurs
  change ms[j] = source at hj
  have hi : ((Route) height m native).direct.valid ms[j].2.height := by rw [hj]; exact valid
  obtain ⟨direct,he⟩ := class_of_valid_direct _ hi
  let k : ProducedClass ms := ⟨j,direct⟩
  have equal : origin ms k = source := hj
  exact ⟨k,(congrArg Prod.fst equal).trans byName,he,root,tail,equal.symm ▸ chainAtSource,chain⟩

omit [Fintype Client] in
include unique attach in
set_option maxHeartbeats 350000 in
/-- At any actual attachment the total number of native classes is
bounded by the single finite index of all physical origins. -/
theorem native_actual_class_count (height : ℕ) (m : ModulePlacement Client L C A)
    (hm : m ∈ ms) (hh : m.2.height = height) :
    @Fintype.card ((Native) height m).Class ((Native) height m).classFinite ≤
      2*Fintype.card L*ms.length := by
  classical
  let _ := ((Native) height m).classFinite
  let originChoice (k : ((Native) height m).Class) :=
    Classical.choose (class_has_origin first ms time slope probes load attach height m hm hh k)
  have uniqueOrigin : ∀ m ∈ ms, ∀ n ∈ ms, m.1 = n.1 → m=n :=
    fun m hm n hn => List.inj_on_of_nodup_map unique hm hn
  have injective : Function.Injective originChoice := by
    intro k k' same
    obtain ⟨name1, form1, root1, tail1, route1, chain1⟩ :=
      Classical.choose_spec (class_has_origin first ms time slope probes load attach height m hm hh k)
    obtain ⟨name2, form2, root2, tail2, route2, chain2⟩ :=
      Classical.choose_spec (class_has_origin first ms time slope probes load attach height m hm hh k')
    change originChoice k = originChoice k' at same
    change (origin ms (originChoice k)).1 = _ at name1
    change (origin ms (originChoice k')).1 = _ at name2
    change directOfLocal (originChoice k).2 = _ at form1
    change directOfLocal (originChoice k').2 = _ at form2
    change AttachmentChain ms (origin ms (originChoice k)) root1 _ at route1
    change AttachmentChain ms (origin ms (originChoice k')) root2 _ at route2
    have tail := (AttachmentChain.unique uniqueOrigin chain1 chain2).2
    rw [← same] at name2 form2 route2
    have paths := (AttachmentChain.unique uniqueOrigin route1 route2).2
    rw [← tail] at paths
    apply native_class_route_injective first ms time slope probes load unique height m
    have final := List.append_cancel_right paths
    have names := name1.symm.trans name2
    have forms := form1.symm.trans form2
    generalize (Route) height m k = a at names forms final ⊢
    generalize (Route) height m k' = b at names forms final ⊢
    cases a
    cases b
    simp_all
  exact (Fintype.card_le_of_injective originChoice injective).trans (produced_class_count ms)

end HirschJournal.Scheduler.Layout
