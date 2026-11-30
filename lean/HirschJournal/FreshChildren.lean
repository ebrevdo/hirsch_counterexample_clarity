import HirschJournal.CutTransfers
import HirschJournal.Pins

/-!
# Appendix A.1. The fresh-child estimate

The exit vertex chosen in one child is measured from that child's
coordinates. Tests in children farther west read disjoint coordinates.
The joined walk counts each site's moves in its own child only.
-/

noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 10000] Classical.propDecidable

namespace HirschJournal.AppendixA2.Pins

variable {ι : Type} [Fintype ι] {State : ι → Type} [∀ i, Fintype (State i)]
  (pin : Pins ι State)

/-- If a choice of vertex is made using coordinates in `S`, then it can
be tested against events reading only complementary coordinates without
inflating a uniform probability bound. -/
theorem fresh_target {V : Type} [Fintype V] (S : Finset ι)
    (target : Draw State → Option V) (test : V → Draw State → Prop)
    (within : ∀ x y : Draw State, (∀ i ∈ S, x i = y i) → target x = target y)
    (away : ∀ v x y, (∀ i ∉ S, x i = y i) → (test v x ↔ test v y))
    {t : ℝ} (tn : 0 ≤ t) (bound : ∀ v, (∃ x, target x = some v) → pin.prob (test v) ≤ t) :
    pin.prob (fun x => ∃ v, target x = some v ∧ test v x) ≤ t := by
  have hm (v : V) : pin.prob (fun x => target x = some v ∧ test v x) ≤
      t * pin.prob (fun x => target x = some v) := by
    by_cases h : ∃ x, target x = some v
    · have same : (fun x => target x = some v ∧ test v x) = (fun x => test v x ∧ target x = some v) := by
        funext x
        exact propext and_comm
      rw [same, pin.separate S (away v) (fun x y hh => by rw [within x y hh])]
      exact mul_le_mul_of_nonneg_right (bound v h) (pin.prob_nonnegative _)
    · have no (x : Draw State) : ¬target x = some v := fun hv => h ⟨x,hv⟩
      simp [prob, mean, ind, no]
  have choose : (∑ v : V, pin.prob (fun x => target x = some v)) ≤ 1 := by
    simp only [prob,← pin.mean_sum]
    rw [← pin.mean_const 1]
    apply pin.mean_mono
    intro x
    cases ht : target x with
    | none => simp [ind, ht]
    | some v =>
      rw [Finset.sum_eq_single v]
      · simp [ind,ht]
      · intro w _ hm
        simp [ind,ht,Ne.symm hm]
      · simp
  calc
    _ ≤ ∑ v : V, pin.prob (fun x => target x = some v ∧ test v x) := by
      apply le_trans _ (pin.prob_union Finset.univ _)
      apply pin.prob_mono
      rintro x ⟨v,hv,ht⟩
      exact ⟨v,Finset.mem_univ _,hv,ht⟩
    _ ≤ ∑ v : V, t * pin.prob (fun x => target x = some v) := Finset.sum_le_sum (fun v _ => hm v)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right tn choose

end HirschJournal.AppendixA2.Pins

namespace HirschJournal.Marking.Board
attribute [-instance] Classical.propDecidable
attribute [local instance 5] Classical.propDecidable

open HirschJournal.AppendixA2

variable {V : Type} {slots : ℕ} {G : Board V slots} {u v : V} {path : List (Step V)}

/-- A west exit of a test from a child is precisely one site to the west
of the child's left boundary. -/
theorem west_exit_site {lo hi : ℕ} (start : G.site u ∈ Set.Ico lo hi)
    (walk : G.Walk (Set.Ico lo hi) u path v)
    (exit : G.site v ∉ Set.Ico lo hi ∧ G.shore true v) : G.site v + 1 = lo := by
  obtain ⟨m,_,valid,eq,inside⟩ := walk.last_exit start exit.1
  have outside : G.site m.destination ≠ G.site m.source := fun hm => exit.1 (eq ▸ (hm.symm ▸ inside))
  rcases valid with basic | ⟨_,i,hjump⟩
  · have face := crossing_shore basic outside
    have he : m.direction = false := by
      cases hd : m.direction
      · rfl
      · have exitShore : G.shore true m.destination := eq.symm ▸ exit.2
        simp [shore,hd] at face exitShore
        have falseEquality : (0 : ℕ) = 2 := face.symm.trans exitShore
        exact (by norm_num at falseEquality)
    have hw := G.west (he ▸ basic)
    have different : G.layer m.destination / 3 ≠ G.layer m.source / 3 := outside
    have bounds : lo ≤ G.layer m.source / 3 ∧ G.layer m.source / 3 < hi := inside
    have miss : ¬ (lo ≤ G.layer m.destination / 3 ∧ G.layer m.destination / 3 < hi) := fun h => exit.1 (eq ▸ h)
    change G.layer v / 3 + 1 = lo
    rw [← eq]
    omega
  · exact (outside (congrArg (· / 3) (G.candidate_shape hjump).2.1)).elim

/-- A paid west test has no free prefix. For a merged block it suffices to
bound coverage of these tests, since they are among the allowed tests. -/
def paidCover (G : Board V slots) (area : Set ℕ) (live : V → Prop) (budget : ℕ) (start : V)
    (keys : Finset V) : Prop := ∀ path last, G.Walk area start path last → G.Ends area false last →
      (∀ s, G.cost s path ≤ budget) → ∃ g ∈ G.charges live path, g ∈ keys

theorem covers_paid {area : Set ℕ} {live : V → Prop} {b : ℕ} {keys : Finset V}
    (cover : G.covers area live b u keys) : G.paidCover area live b u keys := by
  intro p last hp he hb
  exact cover p ⟨u,last,[],p,rfl,.stop u,hp,he,hb⟩


def childArea (left width j : ℕ) : Set ℕ := Set.Ico (left+j*width) (left+(j+1)*width)

def prefixArea (left width j : ℕ) : Set ℕ := Set.Ico left (left+(j+1)*width)

private theorem child_in_prefix (left width j : ℕ) : childArea left width j ⊆ prefixArea left width j := by
  intro s hs
  exact ⟨(Nat.le_add_right ..).trans hs.1,hs.2⟩

private theorem prefix_in_next (left width j : ℕ) : prefixArea left width j ⊆ prefixArea left width (j+1) := by
  intro s hs
  exact ⟨hs.1,hs.2.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)⟩

private def missPaid (G : Board V slots) (area : Set ℕ) (live : V → Prop) (b : ℕ) (start : V)
    (openKeys : Finset V) (r : List (Step V) × V) : Prop :=
  G.Walk area start r.1 r.2 ∧ G.Ends area false r.2 ∧ (∀ s, G.cost s r.1 ≤ b) ∧
    ∀ g ∈ G.charges live r.1, g ∉ openKeys

private theorem not_paidCover {area : Set ℕ} {live : V → Prop} {b : ℕ} {keys : Finset V} :
    ¬G.paidCover area live b u keys ↔ ∃ r, G.missPaid area live b u keys r := by
  constructor
  · intro hn
    by_contra! hh
    exact hn (fun p k hp he hb => by
      have no : ¬G.missPaid area live b u keys (p,k) := hh (p,k)
      by_contra! miss
      exact no ⟨hp,he,hb,miss⟩)
  · rintro ⟨⟨p,k⟩,hp,he,hb,hm⟩ cover
    obtain ⟨g,hg,hkey⟩ := cover p k hp he hb
    exact hm g hg hkey

private def chooseChild (G : Board V slots) (area : Set ℕ) (live : V → Prop) (b : ℕ) (start : V)
    (openKeys : Finset V) : Option (List (Step V) × V) :=
  if h : ∃ r, G.missPaid area live b start openKeys r then some h.choose else none

private theorem choose_ok {area : Set ℕ} {live : V → Prop} {b : ℕ} {openKeys : Finset V}
    {r : List (Step V) × V} (h : G.chooseChild area live b u openKeys = some r) :
    G.missPaid area live b u openKeys r := by
  unfold chooseChild at h
  split at h
  · rename_i hEx
    exact Option.some.inj h ▸ hEx.choose_spec
  · simp at h

/-- Appendix A.1. With disjoint coordinates for different child opening
rules, a merged west test starting in child `j` is covered with probability
at most `(j+1)t`. The paid-route induction visits each child at most once.
The fixed-start estimate in an earlier child remains valid after the
exit vertex is selected using the current child's draws. -/
theorem fresh_children [Fintype V] {ι : Type} [Fintype ι] {State : ι → Type} [∀ i, Fintype (State i)]
    (law : Pins ι State) (live : V → Prop) (left width count β : ℕ) (wpos : 0 < width)
    (draws : ℕ → Finset ι) (opened : ℕ → Pins.Draw State → Finset V)
    (nonoverlap : ∀ i j, i < j → j < count → Disjoint (draws i) (draws j))
    (reads : ∀ j < count, ∀ x y : Pins.Draw State, (∀ i ∈ draws j, x i = y i) → opened j x = opened j y)
    (keys : ∀ j < count, ∀ x g, g ∈ opened j x → G.site g ∈ childArea left width j)
    {t : ℝ} (tn : 0 ≤ t)
    (childBound : ∀ j < count, ∀ u, G.site u ∈ childArea left width j →
      law.prob (fun x => G.covers (childArea left width j) live β u (opened j x)) ≤ t)
    (j : ℕ) (hl : j < count) (start : V) (inside : G.site start ∈ childArea left width j) :
    law.prob (fun x => G.paidCover (prefixArea left width j) live (β+3) start
      ((Finset.range (j+1)).biUnion (fun k => opened k x))) ≤ (j+1 : ℕ) * t := by
  let A := fun j => prefixArea left width j
  let I := fun j => childArea left width j
  let allOpen := fun (j : ℕ) (x : Pins.Draw State) => (Finset.range (j+1)).biUnion (fun k => opened k x)
  let Covered := fun j (v : V) x => G.paidCover (A j) live (β+3) v (allOpen j x)
  change law.prob (Covered j start) ≤ _
  induction j generalizing start with
  | zero =>
    have area : A 0 = I 0 := by simp [A,I,prefixArea,childArea]
    have openEq (x : Pins.Draw State) : allOpen 0 x = opened 0 x := by simp [allOpen, Finset.range_one]
    have mono : law.prob (Covered 0 start) ≤ law.prob (fun x => G.covers (I 0) live β start (opened 0 x)) := by
      apply law.prob_mono
      intro x h p hp
      obtain ⟨last,hwalk,ends⟩ := hp.walk
      simpa only [openEq] using h p last (area.symm ▸ hwalk) (area.symm ▸ ends) hp.cost
    simpa only [Nat.zero_add,Nat.cast_one,one_mul] using mono.trans (childBound 0 hl start inside)
  | succ j ih =>
    let n := j+1
    let localCover := fun x => G.paidCover (I n) live (β+3) start (opened n x)
    let select := fun x => G.chooseChild (I n) live (β+3) start (opened n x)
    let target := fun x => (select x).bind fun r => if G.site r.2 ∈ A j then some r.2 else none
    have selected_only (x y : Pins.Draw State) (agree : ∀ i ∈ draws n, x i = y i) : target x = target y := by
      unfold target select
      rw [reads n hl x y agree]
    have prior_only (v : V) (x y : Pins.Draw State) (agree : ∀ i ∉ draws n, x i = y i) :
        Covered j v x ↔ Covered j v y := by
      have hEach (k : ℕ) (hk : k ∈ Finset.range (j+1)) : opened k x = opened k y := by
        have earlier : k < n := Finset.mem_range.mp hk
        apply reads k (earlier.trans hl)
        intro i hi
        exact agree i (fun h => Finset.disjoint_left.mp (nonoverlap k n earlier hl) hi h)
      have equal : allOpen j x = allOpen j y := Finset.biUnion_congr rfl hEach
      simp only [Covered,equal]
    have exit_prior {last : V} {p : List (Step V)} (hp : G.Walk (I n) start p last)
        (out : G.site last ∉ I n ∧ G.shore true last) : G.site last ∈ I j := by
      have bound := west_exit_site inside hp out
      change G.site last + 1 = left + (j+1)*width at bound
      change left+j*width ≤ G.site last ∧ G.site last < left+(j+1)*width
      simp only [Nat.succ_mul] at bound ⊢
      omega
    have target_prior (v : V) (h : ∃ x, target x = some v) : G.site v ∈ I j := by
      obtain ⟨x,hx⟩ := h
      cases he : select x with
      | none => simp [target,he] at hx
      | some p =>
        have selectOk : G.missPaid (I n) live (β+3) start (opened n x) p := choose_ok he
        have inside' : G.site p.2 ∈ A j := by
          by_contra hn
          simp [target,he,hn] at hx
        have ev : p.2 = v := by simpa only [target,he,Option.bind_some,ite_eq_left inside',Option.some.injEq] using hx
        rcases selectOk.2.1 with leaf | exit
        · have impossible : False := by
            have lo := leaf.1.1
            have hi := inside'.2
            dsimp [A,I,prefixArea,childArea,n] at lo hi
            exact hi.not_ge lo
          exact impossible.elim
        · exact ev ▸ exit_prior selectOk.1 exit
    have target_bound : law.prob (fun x => ∃ v, target x = some v ∧ Covered j v x) ≤ (j+1 : ℕ) * t :=
      law.fresh_target (draws n) target (Covered j) selected_only prior_only (mul_nonneg (by positivity) tn)
        (fun v hv => ih (Nat.lt_of_succ_lt hl) v (target_prior v hv))
    have localBound : law.prob localCover ≤ t := by
      apply le_trans (law.prob_mono (G := fun x => G.covers (I n) live β start (opened n x)) ?_)
        (childBound n hl start inside)
      intro x h p hp
      obtain ⟨last,hwalk,hend⟩ := hp.walk
      exact h p last hwalk hend hp.cost
    have headKeys (x : Pins.Draw State) (g : V) (hg : g ∈ allOpen n x)
        (atHead : G.site g ∈ I n) : g ∈ opened n x := by
      obtain ⟨k,hk,hg⟩ := Finset.mem_biUnion.mp hg
      have hn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      by_cases h : k = n
      · exact h ▸ hg
      · have previous := keys k (hn.trans_lt hl) x g hg
        have order : left + (k+1)*width ≤ left + n*width := Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (lt_of_le_of_ne hn h))) _
        exact (previous.2.not_ge (atHead.1.trans' order)).elim
    have tailKeys (x : Pins.Draw State) (g : V) (hg : g ∈ allOpen n x) (atTail : G.site g ∈ A j) :
        g ∈ allOpen j x := by
      obtain ⟨k,hk,hg⟩ := Finset.mem_biUnion.mp hg
      have hn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      by_cases h : k = n
      · have lim := (keys n hl x g (h ▸ hg)).1
        exact (atTail.2.not_ge lim).elim
      · exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (lt_of_le_of_ne hn h),hg⟩
    have pointwise (x : Pins.Draw State) (blocked : Covered n start x) :
        localCover x ∨ ∃ v, target x = some v ∧ Covered j v x := by
      by_cases home : localCover x
      · exact Or.inl home
      · right
        have hex := not_paidCover.mp home
        have chose : ∃ r, select x = some r := by
          unfold select chooseChild
          rw [dite_eq_left hex]
          exact ⟨_,rfl⟩
        obtain ⟨⟨front,last⟩,hsel⟩ := chose
        obtain ⟨hwalk,hend,hcost,hmiss⟩ := choose_ok hsel
        have lifted := hwalk.widen (child_in_prefix left width n)
        rcases hend with leaf | exit
        · obtain ⟨g,hg,hgo⟩ := blocked front last lifted
            (Or.inl ⟨child_in_prefix left width n leaf.1,leaf.2⟩) hcost
          exact (hmiss g hg (headKeys x g hgo (hwalk.charge_inside hg))).elim
        · have insidePrior := exit_prior hwalk exit
          have prior : G.site last ∈ A j := child_in_prefix left width j insidePrior
          have eq : target x = some last := by
            simp [target,hsel,prior]
          refine ⟨last,eq,?_⟩
          by_contra hb
          obtain ⟨⟨tail,final⟩,tailWalk,ending,tailCost,tailMiss⟩ := not_paidCover.mp hb
          have endMerged : G.Ends (A n) false final := by
            rcases ending with leaf | out
            · exact Or.inl ⟨prefix_in_next left width j leaf.1,leaf.2⟩
            · have exitsLeft := west_exit_site (child_in_prefix left width j insidePrior) tailWalk out
              exact Or.inr ⟨fun hi =>
                Nat.not_succ_le_self (G.site final) (exitsLeft.trans_le (show left ≤ G.site final from hi.1)),out.2⟩
          have spend (s : ℕ) : G.cost s (front ++ tail) ≤ β+3 := by
            rw [cost_append]
            by_cases earlier : s < left + n*width
            · have hz := cost_zero G front s (fun m hm eq => earlier.not_ge (eq ▸ (hwalk.sources m hm).1))
              rw [hz,zero_add]
              exact tailCost s
            · have hz := cost_zero G tail s (fun m hm eq => earlier (eq ▸ (tailWalk.sources m hm).2))
              rw [hz,add_zero]
              exact hcost s
          obtain ⟨g,hg,hgo⟩ := blocked (front++tail) final (lifted.append (tailWalk.widen (prefix_in_next left width j)))
            endMerged spend
          rw [charges_append] at hg
          rcases List.mem_append.mp hg with ht | hf
          · exact hmiss g ht (headKeys x g hgo (hwalk.charge_inside ht))
          · exact tailMiss g hf (tailKeys x g hgo (tailWalk.charge_inside hf))
    have h := (law.prob_mono pointwise).trans (law.prob_or _ _)
    apply h.trans
    have hh := add_le_add localBound target_bound
    apply hh.trans_eq
    simp only [Nat.cast_add, Nat.cast_one]
    ring


/-- Appendix A.1. A whole merged block has old coverage probability at
most `count * t`, uniformly in the starting vertex in the block. -/
theorem merged_coverage [Fintype V] {ι : Type} [Fintype ι] {State : ι → Type} [∀ i, Fintype (State i)]
    (law : Pins ι State) (live : V → Prop) (left width count β : ℕ) (wpos : 0 < width)
    (draws : ℕ → Finset ι) (opened : ℕ → Pins.Draw State → Finset V)
    (nonoverlap : ∀ i j, i < j → j < count → Disjoint (draws i) (draws j))
    (reads : ∀ j < count, ∀ x y : Pins.Draw State, (∀ i ∈ draws j, x i = y i) → opened j x = opened j y)
    (keys : ∀ j < count, ∀ x g, g ∈ opened j x → G.site g ∈ childArea left width j)
    {t : ℝ} (tn : 0 ≤ t)
    (childBound : ∀ j < count, ∀ u, G.site u ∈ childArea left width j →
      law.prob (fun x => G.covers (childArea left width j) live β u (opened j x)) ≤ t)
    (start : V) (inside : G.site start ∈ Set.Ico left (left+count*width)) :
    law.prob (fun x => G.covers (Set.Ico left (left+count*width)) live (β+3) start
      ((Finset.range count).biUnion (fun k => opened k x))) ≤ (count : ℝ) * t := by
  let n := G.site start - left
  let j := n / width
  have coverCount : n < count * width := by
    dsimp [n]
    have lo := inside.1
    have hi := inside.2
    omega
  have jlt : j < count := (Nat.div_lt_iff_lt_mul wpos).mpr coverCount
  have sin : G.site start ∈ childArea left width j := by
    have hd := Nat.div_mul_le_self n width
    have hmod := Nat.mod_lt n wpos
    have eq := Nat.mod_add_div n width
    rw [mul_comm width] at eq
    have sum := Nat.sub_add_cancel inside.1
    change left+j*width ≤ G.site start ∧ G.site start < left+(j+1)*width
    dsimp only [j] at *
    rw [Nat.succ_mul]
    omega
  have hbound := fresh_children law live left width count β wpos draws opened nonoverlap reads keys tn childBound j jlt start sin
  apply (le_trans (law.prob_mono ?_) hbound).trans
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt jlt)) tn
  intro x cover path last walk ending budget
  have into : prefixArea left width j ⊆ Set.Ico left (left+count*width) := by
    intro s hs
    exact ⟨hs.1,hs.2.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt jlt)) _)⟩
  have stop : G.Ends (Set.Ico left (left+count*width)) false last := by
    rcases ending with leaf | exit
    · exact Or.inl ⟨into leaf.1,leaf.2⟩
    · have leftExit := west_exit_site (child_in_prefix left width j sin) walk exit
      exact Or.inr ⟨fun hi => Nat.not_succ_le_self _ (leftExit.trans_le hi.1),exit.2⟩
  obtain ⟨g,hg,hopen⟩ := covers_paid cover path last (walk.widen into) stop budget
  obtain ⟨i,hi,hmember⟩ := Finset.mem_biUnion.mp hopen
  have hi' := Finset.mem_range.mp hi
  have bigger : i ≤ j := by
    apply le_of_not_gt
    intro h
    have loc := keys i hi' x g hmember
    have hp := (walk.charge_inside hg).2
    have ll : left+(j+1)*width ≤ left+i*width :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)) _
    exact hp.not_ge (ll.trans loc.1)
  exact ⟨g,hg,Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le bigger),hmember⟩⟩

end HirschJournal.Marking.Board
