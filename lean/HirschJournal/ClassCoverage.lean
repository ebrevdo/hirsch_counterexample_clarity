import HirschJournal.NativeRepresentative

/-!
# Every produced class occurs in the native root product

A class starts at the direct output of its origin and then is propagated
once at each actual price attachment. The whole path preserves the
client and the direct class identity.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha T S : Type} [DecidableEq Client]
variable [Fintype L] [Fintype C] [Fintype T] [Fintype S]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load : ModulePlacement Client L C Alpha → LevelSlice L C T S)

local notation "Native" => nativeSlice fallback ms time slope probes load
local notation "Route" => classRoute fallback ms time slope probes load

private theorem native_direct_class (m : ModulePlacement Client L C Alpha)
    (direct : DirectClass L) (valid : direct.valid m.2.height) :
    ∃ k : ((Native) m.2.height m).Class, (Route) m.2.height m k = ⟨m.1,direct,[]⟩ := by
  cases hh : m.2.height with
  | zero =>
    cases direct with
    | leaf => exact ⟨(),rfl⟩
    | f i => have h : 0 < m.2.height := valid; omega
    | g i => have h : 0 < m.2.height := valid; omega
  | succ h =>
    cases direct with
    | leaf => have he : m.2.height = 0 := valid; omega
    | f i => exact ⟨.inl (i,false),rfl⟩
    | g i => exact ⟨.inl (i,true),rfl⟩

private theorem pass_class_to_parent
    {m parent : ModulePlacement Client L C Alpha}
    (hm : m ∈ ms) {label : L} (attached : m.2.parent = some (parent.1,label))
    (hHeight : m.2.height + 1 = parent.2.height)
    (localClass : ((Native) m.2.height m).Class) :
    ∃ k : ((Native) parent.2.height parent).Class,
      let route := (Route) m.2.height m localClass
      (Route) parent.2.height parent k =
        {route with path := route.path ++ [(parent.1,label,parent.2.height)]} := by
  let kids := children ms parent.1 m.2.height
  have hmem : m ∈ kids := mem_children_iff.mpr ⟨hm,rfl,label,attached⟩
  obtain ⟨j,hj⟩ := List.get_of_mem hmem
  let route := (Route) m.2.height m localClass
  have hClass : ∃ k : ((Native) m.2.height (kids.get j)).Class,
      (Route) m.2.height (kids.get j) k = route := by
    rw [hj]
    exact ⟨localClass,rfl⟩
  obtain ⟨k,hk⟩ := hClass
  have hi : (((kids.get j).2.parent).map Prod.snd).getD fallback = label := by
    rw [hj, attached]
    rfl
  have hs : ∃ z : ((Native) (m.2.height+1) parent).Class,
      (Route) (m.2.height+1) parent z =
        {route with path := route.path ++ [(parent.1,label,m.2.height+1)]} := by
    refine ⟨.inr ⟨j,k⟩, ?_⟩
    change {(Route) m.2.height (kids.get j) k with path :=
      ((Route) m.2.height (kids.get j) k).path ++
        [(parent.1,(((kids.get j).2.parent).map Prod.snd).getD fallback,m.2.height+1)]} = _
    rw [hk, hi]
  rwa [hHeight] at hs

private theorem pass_class_on_chain
    {m root : ModulePlacement Client L C Alpha} {path : List (Client × L × ℕ)}
    (chain : AttachmentChain ms m root path) (hm : m ∈ ms)
    (localClass : ((Native) m.2.height m).Class) :
    ∃ k : ((Native) root.2.height root).Class,
      let route := (Route) m.2.height m localClass
      (Route) root.2.height root k = {route with path := route.path ++ path} := by
  induction chain with
  | root =>
    refine ⟨localClass,?_⟩
    simp
  | @step m parent root tail label hparent attached hHeight rest ih =>
    obtain ⟨p,hp⟩ := pass_class_to_parent fallback ms time slope probes load hm attached hHeight localClass
    obtain ⟨k,hk⟩ := ih hparent p
    refine ⟨k,?_⟩
    dsimp only at hp hk ⊢
    rw [hk,hp]
    simp [List.append_assoc]

/-- An actual produced client class has the matching native root class,
with its whole physical price path. -/
theorem actual_class_covered
    (chains : ∀ m ∈ ms, ∃ root ∈ ms, ∃ path, AttachmentChain ms m root path)
    (produced : ProducedClass ms) :
    ∃ root ∈ ms, ∃ path, AttachmentChain ms (origin ms produced) root path ∧
      ∃ k : ((Native) root.2.height root).Class,
        (Route) root.2.height root k =
          ⟨(origin ms produced).1, directOfLocal produced.2, path⟩ := by
  obtain ⟨root,hroot,path,hchain⟩ := chains (origin ms produced) (origin_mem ms produced)
  obtain ⟨localClass,hloc⟩ := native_direct_class fallback ms time slope probes load
    (origin ms produced) (directOfLocal produced.2) (directOfLocal_valid produced.2)
  obtain ⟨k,hk⟩ := pass_class_on_chain fallback ms time slope probes load hchain
    (origin_mem ms produced) localClass
  refine ⟨root,hroot,path,hchain,k,?_⟩
  dsimp only at hk
  rw [hk,hloc]
  rfl

end HirschJournal.Scheduler.Layout
