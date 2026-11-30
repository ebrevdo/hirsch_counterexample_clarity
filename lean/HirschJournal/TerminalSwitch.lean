import HirschJournal.TwoSpineLaw

/-!
# Appendix A.4. The last east key and the direction switch

The terminal key is determined by basic moves alone. A charge can reach
its key by a basic redirection, hence acyclicity separates the terminal
requiring one from the terminals requiring zero.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace HirschJournal.Marking.Board

open HirschJournal.AppendixA2

variable {V : Type} {slots : ℕ} {G : Board V slots} {area : Set ℕ} {u v w : V}
  {live : V → Prop}

/-- Reachability on a single east spine, forgetting the length of the prefix. -/
inductive EastReach (G : Board V slots) (area : Set ℕ) : V → V → Prop
  | here (x : V) : EastReach G area x x
  | step {x y z : V} : G.site x ∈ area → G.basic x true = some y → EastReach G area y z → EastReach G area x z

namespace EastReach

theorem join (h : G.EastReach area u v) (k : G.EastReach area v w) : G.EastReach area u w := by
  induction h with
  | here => exact k
  | step hi hm hu ih => exact .step hi hm (ih k)

theorem layers (h : G.EastReach area u v) : G.layer u ≤ G.layer v := by
  induction h with
  | here => rfl
  | step hi hm hu ih =>
    rw [G.east hm] at ih
    exact (Nat.le_succ _).trans ih

theorem ranks (h : G.EastReach area u v) : G.rank u ≤ G.rank v := by
  induction h with
  | here => rfl
  | step hi hm hu ih => exact (G.basic_rank hm).le.trans ih

theorem eq_of_layer (h : G.EastReach area u v) (eq : G.layer u = G.layer v) : u = v := by
  cases h with
  | here => rfl
  | step hi hm ht =>
    have he := ht.layers
    rw [G.east hm, eq] at he
    omega

theorem suffix (h : G.EastReach area u v) (k : G.EastReach area u w) (order : G.layer v ≤ G.layer w) :
    G.EastReach area v w := by
  induction h with
  | here => exact k
  | @step u s v hi hm hs ih =>
    cases k with
    | here =>
      have ge := hs.layers
      rw [G.east hm] at ge
      omega
    | @step _ t w hj hn ht =>
      have same : s = t := Option.some.inj (hm.symm.trans hn)
      exact ih (same.symm ▸ ht) order

theorem spine (h : G.EastReach area u v) : ∃ path, G.Spine area true u path v := by
  induction h with
  | here => exact ⟨[],.stop _⟩
  | @step u v w hi hb ht ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨⟨u,true,v⟩ :: p,.next (m := ⟨u,true,v⟩) hi rfl hb hp⟩

end EastReach

variable {path : List (Step V)}

theorem Spine.reaches (h : G.Spine area true u path v) : G.EastReach area u v := by
  induction h with
  | stop => exact .here _
  | next hi hd hm ht ih => exact .step hi hm ih

/-- An east spine's charge is its next directional shore key. -/
theorem Spine.east_charge {g : V} (h : G.Spine area true u path v) (hg : g ∈ G.charges live path) :
    G.EastReach area u g ∧ G.site g ∈ area ∧ G.shore true g := by
  induction h with
  | stop => simp [charges] at hg
  | @next m moves last hi hd hm ht ih =>
    obtain ⟨s, hs, hc⟩ := List.mem_filterMap.mp hg
    rcases List.mem_cons.mp hs with eq | hdown
    · subst s
      have he : m.destination = g := Option.some.inj (hm.symm.trans (hd ▸ G.charge_basic hc))
      have hshape : G.layer m.source % 3 = 1 := by
        have flag : G.flagged live m.source m.direction := by
          by_contra hn
          simp [charge, hn] at hc
        obtain ⟨k, y, hy, _⟩ := flag
        exact (G.candidate_shape hy).1
      refine ⟨.step hi (he ▸ hm) (.here _), (G.charge_site hc).symm ▸ hi, ?_⟩
      have hs := G.east (he ▸ hm)
      simp [shore]
      omega
    · have h := ih (List.mem_filterMap.mpr ⟨s,hdown,hc⟩)
      exact ⟨.step hi hm h.1, h.2⟩

/-- The last east-shore key still in the block can be the starting key. -/
def LastEast (G : Board V slots) (area : Set ℕ) (u x : V) : Prop :=
  G.EastReach area u x ∧ G.site x ∈ area ∧ G.shore true x ∧
    ∀ y, G.EastReach area u y → G.site y ∈ area → G.shore true y → G.layer y ≤ G.layer x

theorem LastEast.unique {x y : V} (hx : G.LastEast area u x) (hy : G.LastEast area u y) : x = y := by
  have le := hy.2.2.2 x hx.1 hx.2.1 hx.2.2.1
  have ge := hx.2.2.2 y hy.1 hy.2.1 hy.2.2.1
  exact (hx.1.suffix hy.1 le).eq_of_layer (le_antisymm le ge)

theorem LastEast.prepend {x : V} (hx : G.LastEast area v x) (h : G.EastReach area u v) : G.LastEast area u x := by
  refine ⟨h.join hx.1, hx.2.1, hx.2.2.1, ?_⟩
  intro y hy hi hs
  rcases le_total (G.layer y) (G.layer v) with left | right
  · exact left.trans hx.1.layers
  · exact hx.2.2.2 y (h.suffix hy right) hi hs

private theorem lastEast_exists [Fintype V] {g : V} (reach : G.EastReach area u g)
    (inside : G.site g ∈ area) (shore : G.shore true g) : ∃ x, G.LastEast area u x := by
  let every := Finset.univ.filter fun x => G.EastReach area u x ∧ G.site x ∈ area ∧ G.shore true x
  obtain ⟨x,hx,hmax⟩ := every.exists_max_image G.layer ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,reach,inside,shore⟩⟩
  have he := (Finset.mem_filter.mp hx).2
  exact ⟨x,he.1,he.2.1,he.2.2,fun y hr hi hs => hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,hi,hs⟩)⟩

/-- Appendix A.4. This terminal depends on basic steps, not on the marks. -/
def terminal (G : Board V slots) (area : Set ℕ) (u : V) : Option V :=
  if h : ∃ x, G.LastEast area u x then some h.choose else none

@[simp] theorem terminal_some {x : V} : G.terminal area u = some x ↔ G.LastEast area u x := by
  unfold terminal
  split
  · rename_i h
    exact ⟨fun eq => Option.some.inj eq ▸ h.choose_spec, fun hx => congrArg some (h.choose_spec.unique hx)⟩
  · simp_all

theorem terminal_exists [Fintype V] (hi : G.site u ∈ area) (hs : G.shore true u) :
    ∃ x, G.terminal area u = some x := by
  obtain ⟨x, hx⟩ := lastEast_exists (G := G) (.here u) hi hs
  exact ⟨x,terminal_some.mpr hx⟩

/-- Every charge on an east spine has the terminal of that spine. -/
theorem Spine.charge_terminal [Fintype V] {g : V} (h : G.Spine area true u path v)
    (hg : g ∈ G.charges live path) : ∃ x, G.terminal area g = some x ∧ G.terminal area u = some x := by
  have ⟨reach,hi,hs⟩ := h.east_charge hg
  obtain ⟨x,he⟩ := terminal_exists hi hs
  exact ⟨x,he,terminal_some.mpr ((terminal_some.mp he).prepend reach)⟩

/-- A west continuation can use a leading east spine for free. -/
theorem covers_at_east_suffix {e : ℕ} {D : Finset V}
    (front : G.Spine area true u path v) (clean : ∀ g ∈ G.charges live path, g ∉ D)
    (coversStart : G.covers area live e u D) : G.covers area live e v D := by
  rintro steps ⟨mid,last,pre,paid,rfl,lead,tail,stop,allow⟩
  have test : G.WestTest area e u (path ++ (pre ++ paid)) :=
    ⟨mid,last,path ++ pre,paid,(List.append_assoc ..).symm,front.append lead,tail,stop,allow⟩
  obtain ⟨g,hg,hD⟩ := coversStart _ test
  rw [charges_append] at hg
  exact ⟨g,(List.mem_append.mp hg).resolve_left (fun hm => clean g hm hD),hD⟩


/-- The members of a cut that can be charged from a given key at budget `e`. -/
def chargeable (G : Board V slots) (area : Set ℕ) (live : V → Prop) (e : ℕ) (x : V) (B : Finset V) : Finset V :=
  B.filter (fun g => ∃ path, G.WestTest area e x path ∧ g ∈ G.charges live path)

/-- Dropping unchargeable keys from a cut missing the east spine preserves
coverage of the terminal's short test. -/
theorem terminal_subcut_covers {short longer : ℕ} {B : Finset V} {x : V}
    (hx : G.terminal area u = some x) (budget : short ≤ longer)
    (hc : G.covers area live longer u B) (misses : ¬G.eastHit area live u B) :
    G.covers area live short x (G.chargeable area live short x B) := by
  obtain ⟨p, hp⟩ := (terminal_some.mp hx).1.spine
  have hc' : G.covers area live short u B := fun p he => hc p (he.more budget)
  have cover := covers_at_east_suffix hp (fun g hg hB => misses ⟨p,x,hp,g,hg,hB⟩) hc'
  intro path ht
  obtain ⟨g,hg,hB⟩ := cover path ht
  exact ⟨g,hg,Finset.mem_filter.mpr ⟨hB,path,ht,hg⟩⟩

/-- The one selected cut for a heavy key. Its members are all chargeable
from the terminal, and the cut covers the larger west test at the key. -/
structure Chosen (G : Board V slots) (area : Set ℕ) (live : V → Prop)
    (short longer K : ℕ) (v : V) where
  keys : Finset V
  size : keys.card ≤ K
  covers : G.covers area live longer v keys
  avoids : ¬G.eastHit area live v keys
  fromTerminal : ∃ x, G.terminal area v = some x ∧
    ∀ g ∈ keys, ∃ path, G.WestTest area short x path ∧ g ∈ G.charges live path

/-- A heavy family has a usable cut once the two discarded classes have
total weight below the heavy threshold. -/
theorem heavy_exists {short longer K : ℕ} {x : V} (hx : G.terminal area u = some x)
    (family : Finset (Finset V)) (weight : Finset V → ℝ) (threshold : ℝ)
    (large : threshold ≤ ∑ B ∈ family, weight B)
    (small : ∑ B ∈ family.filter (fun B => G.eastHit area live u B ∨
      G.chargeable area live short x B ≠ B), weight B < threshold)
    (size : ∀ B ∈ family, B.card ≤ K) (cover : ∀ B ∈ family, G.covers area live longer u B) :
    ∃ D : G.Chosen area live short longer K u, D.keys ∈ family := by
  have candidate : ∃ B ∈ family, ¬G.eastHit area live u B ∧ G.chargeable area live short x B = B := by
    by_contra! hn
    have all : (family.filter (fun B => G.eastHit area live u B ∨
        G.chargeable area live short x B ≠ B)) = family := by
      apply Finset.filter_eq_self.mpr
      intro B hb
      by_cases he : G.eastHit area live u B
      · exact Or.inl he
      · exact Or.inr (hn B hb he)
    rw [all] at small
    exact small.not_ge large
  obtain ⟨B,hb,hm,he⟩ := candidate
  refine ⟨⟨B,size B hb,cover B hb,hm,x,hx,?_⟩,hb⟩
  intro g hg
  have hmem : g ∈ G.chargeable area live short x B := he.symm ▸ hg
  exact (Finset.mem_filter.mp hmem).2

namespace Chosen

variable {short longer K : ℕ} (D : G.Chosen area live short longer K u)

/-- The distinct terminals at which this cut prescribes a zero. -/
def zeros : Finset V := D.keys.biUnion (fun g => (G.terminal area g).toFinset)

theorem zeros_card : D.zeros.card ≤ K := by
  unfold zeros
  calc
    _ ≤ ∑ g ∈ D.keys, (G.terminal area g).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ D.keys, 1 := Finset.sum_le_sum (fun g _ => by cases G.terminal area g <;> simp)
    _ ≤ K := by simpa using D.size

/-- Acyclicity separates the one-bit terminal from all prescribed zeros. -/
theorem one_not_zero {x : V} (hx : G.terminal area u = some x) : x ∉ D.zeros := by
  intro hz
  obtain ⟨g,hg,hm⟩ := Finset.mem_biUnion.mp hz
  have he : G.terminal area g = some x := by
    cases ht : G.terminal area g with
    | none => simp [ht] at hm
    | some y => simpa [ht, eq_comm] using hm
  obtain ⟨y,hy,hs⟩ := D.fromTerminal
  have same : y = x := Option.some.inj (hy.symm.trans hx)
  obtain ⟨p,hp,hg'⟩ := hs g hg
  obtain ⟨_,hw,_⟩ := hp.walk
  exact ((hw.charge_rank hg').trans_le (terminal_some.mp he).1.ranks).ne (congrArg G.rank same)

/-- The one terminal and all zero terminals demanded by the chosen cut. -/
def accepts (bits : Option V → Bool) : Prop :=
  ∃ x, G.terminal area u = some x ∧ bits (some x) = true ∧ ∀ y ∈ D.zeros, bits (some y) = false

end Chosen

/-- A single independent fair bit per coordinate. Coordinate `none` is
reserved for the common direction coin. -/
def fairTable (value : Option V → Bool) : Pins (Option V) (fun _ => Bool) where
  atom _ _ := 1 / 2
  nonnegative := by intro; norm_num
  unit := by intro; norm_num [Fintype.univ_bool]
  succeeds i b := b = value i
  positive := by
    intro i
    cases h : value i <;> norm_num [h, Fintype.univ_bool]

/-- The fair table prescribes any pattern on `S` with probability `2⁻|S|`. -/
theorem fair_pattern [Fintype V] (S : Finset (Option V)) (value : Option V → Bool) :
    (fairTable (fun _ : Option V => true)).prob (fun bits => ∀ i ∈ S, bits i = value i) =
      (1 / 2 : ℝ) ^ S.card := by
  change (fairTable value).prob ((fairTable value).present S) = _
  rw [(fairTable value).prob_present]
  have each (i : Option V) : (fairTable value).odds i = 1 / 2 := by
    cases hv : value i <;> norm_num [Pins.odds, fairTable, hv, Fintype.univ_bool]
  simp [Pins.weight, each]

/-- A light key takes west. A heavy key takes east exactly when its one
chosen cut passes the terminal-bit rule. -/
def retain (selected : Option (G.Chosen area live short longer K u)) (bits : Option V → Bool) : Prop :=
  match selected with
  | none => bits none = false
  | some D => bits none = true ∧ D.accepts bits

/-- Appendix A.4. The shared direction and at most `K+1` terminal bits
retain each key with probability at least `2⁻(K+2)`. -/
theorem retain_prob [Fintype V] {short longer K : ℕ}
    (selected : Option (G.Chosen area live short longer K u)) :
    (1 / 2 : ℝ) ^ (K+2) ≤ (fairTable (fun _ : Option V => true)).prob (retain selected) := by
  cases selected with
  | none =>
    have h := fair_pattern ({none} : Finset (Option V)) (fun _ => false)
    simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at h
    change _ ≤ (fairTable (fun _ : Option V => true)).prob (fun bits => bits none = false)
    rw [h]
    calc
      _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := pow_one _
  | some D =>
    obtain ⟨x,hx,_⟩ := D.fromTerminal
    let zero := D.zeros.image some
    let S := insert none (insert (some x) zero)
    let pattern := fun i : Option V => decide (i = none ∨ i = some x)
    have cap : S.card ≤ K+2 := by
      have h1 := Finset.card_insert_le none (insert (some x) zero)
      have h2 := Finset.card_insert_le (some x) zero
      have hz : zero.card ≤ K := Finset.card_image_le.trans D.zeros_card
      dsimp only [S]
      omega
    calc
      _ ≤ (1 / 2 : ℝ) ^ S.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) cap
      _ = (fairTable (fun _ : Option V => true)).prob (fun bits => ∀ i ∈ S, bits i = pattern i) := (fair_pattern S pattern).symm
      _ ≤ _ := by
        apply Pins.prob_mono
        intro bits hb
        refine ⟨?_,x,hx,?_,?_⟩
        · simpa [pattern] using hb none (by simp [S])
        · simpa [pattern] using hb (some x) (by simp [S])
        · intro y hy
          have hne : y ≠ x := fun h => D.one_not_zero hx (h ▸ hy)
          have mem : some y ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y,hy,rfl⟩))
          simpa [pattern,hne] using hb (some y) mem


abbrev Plan (G : Board V slots) (area : Set ℕ) (live : V → Prop) (short longer K : ℕ) :=
  (v : V) → Option (G.Chosen area live short longer K v)

/-- A live interior is filtered by the decision at its basic east key. -/
def after {short longer K : ℕ} (plan : G.Plan area live short longer K) (bits : Option V → Bool) (u : V) : Prop :=
  live u ∧ ∃ v, G.basic u true = some v ∧ retain (plan v) bits

theorem after_prob [Fintype V] {short longer K : ℕ} (plan : G.Plan area live short longer K)
    (hu : live u) (hkey : G.basic u true = some v) :
    (1 / 2 : ℝ) ^ (K + 2) ≤ (fairTable (fun _ : Option V => true)).prob (fun bits => after plan bits u) := by
  apply (retain_prob (plan v)).trans
  exact Pins.prob_mono _ (fun bits hb => ⟨hu,v,hkey,hb⟩)

theorem charges_mono {old new : V → Prop} (h : ∀ v, new v → old v) {steps : List (Step V)} :
    G.charges new steps ⊆ G.charges old steps := by
  intro g hg
  obtain ⟨m,hm,hc⟩ := List.mem_filterMap.mp hg
  refine List.mem_filterMap.mpr ⟨m,hm,?_⟩
  have hflag : G.flagged new m.source m.direction := by
    by_contra hno
    simp [charge,hno] at hc
  obtain ⟨i,k,he,hl⟩ := hflag
  have hold : G.flagged old m.source m.direction := ⟨i,k,he,h k hl⟩
  simp only [charge, hold, ite_eq_left]
  exact G.charge_basic hc

private theorem charge_accepts {short longer K : ℕ} (plan : G.Plan area live short longer K)
    (bits : Option V → Bool) {m : Step V} {g : V} (east : m.direction = true)
    (hc : G.charge (after plan bits) m = some g) : retain (plan g) bits := by
  have hflag : G.flagged (after plan bits) m.source m.direction := by
    by_contra hno
    simp [charge,hno] at hc
  obtain ⟨i,k,hm,_,v,hkey,hret⟩ := hflag
  have eq := (G.candidate_shape hm).2.2
  have hbasic : G.basic m.source true = some g := east ▸ G.charge_basic hc
  rw [east,hkey,hbasic] at eq
  exact (Option.some.inj eq) ▸ hret

/-- A live witness of an east charge must have a one at the associated
terminal once the common direction coin chooses east. -/
theorem east_charge_one {short longer K : ℕ} (plan : G.Plan area live short longer K)
    (bits : Option V → Bool) (east : bits none = true) {m : Step V} {g : V}
    (hd : m.direction = true) (hc : G.charge (after plan bits) m = some g) :
    ∃ x, G.terminal area g = some x ∧ bits (some x) = true := by
  have yes := charge_accepts plan bits hd hc
  cases hp : plan g with
  | none => simp [retain,hp,east] at yes
  | some D =>
    obtain ⟨_,x,hx,hb,_⟩ := (show bits none = true ∧ D.accepts bits by simpa only [retain,hp] using yes)
    exact ⟨x,hx,hb⟩

private theorem Spine.east_moves (h : G.Spine area true u path v) (m : Step V) (hm : m ∈ path) :
    m.direction = true := by
  induction h with
  | stop => simp at hm
  | @next head rest last hi hd hb ht ih =>
    rcases List.mem_cons.mp hm with he | hl
    · exact he.symm ▸ hd
    · exact ih hl

/-- Appendix A.4. After redirection to a selected cut member, its entire
east spine has no new charge. Any putative charge would demand a one at
the same terminal where the chosen cut prescribed a zero. -/
theorem clean_east_suffix [Fintype V] {short longer K : ℕ} (plan : G.Plan area live short longer K)
    (bits : Option V → Bool) (east : bits none = true)
    {D : G.Chosen area live short longer K u} {g last : V}
    (accept : D.accepts bits) (hg : g ∈ D.keys) (spine : G.Spine area true g path last) :
    G.charges (after plan bits) path = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hy
  obtain ⟨x,hx,hyTerminal⟩ := spine.charge_terminal hy
  obtain ⟨m,hm,hc⟩ := List.mem_filterMap.mp hy
  obtain ⟨z,hz,one⟩ := east_charge_one plan bits east (spine.east_moves m hm) hc
  have eq : z = x := Option.some.inj (hz.symm.trans hx)
  subst z
  have mem : x ∈ D.zeros := Finset.mem_biUnion.mpr ⟨g,hg,by rw [hyTerminal]; simp⟩
  obtain ⟨_,_,_,all⟩ := accept
  exact Bool.noConfusion (one.symm.trans (all x mem))

private theorem prefix_at_charge {b : ℕ} {pre rest : List (Step V)} {m : Step V} {g : V}
    (hp : G.WestTest area b u (pre ++ m :: rest)) (hc : G.charge live m = some g) :
    ∃ route, G.Walk area u route g ∧ (∀ s, G.cost s route ≤ b+3) ∧
      G.charges live route ⊆ G.charges live (pre ++ m :: rest) := by
  obtain ⟨_, hw, _⟩ := hp.walk
  obtain ⟨_, first, tail⟩ := hw.split
  cases tail with
  | next hi hm ht =>
    let redirected : Step V := { m with destination := g }
    have step : G.Walk area m.source [redirected] g :=
      .next (m := redirected) hi (Or.inl (G.charge_basic hc)) (.stop g)
    refine ⟨pre ++ [redirected], first.append step, ?_, ?_⟩
    · intro s
      have hcost := hp.cost s
      have eq : G.cost s [redirected] = G.cost s [m] := by
        simp only [cost,redirected,List.filter_cons,List.filter_nil]
        split <;> rfl
      rw [cost_append,eq]
      rw [show pre ++ m :: rest = pre ++ ([m] ++ rest) from rfl,cost_append,cost_append] at hcost
      omega
    · intro k hk
      simp only [charges_append] at hk
      rcases List.mem_append.mp hk with ha | hb
      · rw [charges_append]
        exact List.mem_append_left _ ha
      obtain ⟨m',hm',hkey⟩ := List.mem_filterMap.mp hb
      have he : m' = redirected := List.mem_singleton.mp hm'
      subst m'
      exact List.mem_filterMap.mpr ⟨m,List.mem_append_right _ (List.mem_cons_self ..),hkey⟩

/-- Appendix A.4. A heavy key escapes east unless old west coverage and
an old east-spine hit occur simultaneously. The missed west test charges
the chosen cut and supplies a redirection to its charge-free suffix. -/
theorem heavy_route [Fintype V] {short longer K : ℕ} (plan : G.Plan area live short longer K)
    (bits : Option V → Bool) {D : G.Chosen area live short longer K u} {opened : Finset V}
    (inside : G.site u ∈ area) (selected : plan u = some D) (accept : retain (plan u) bits)
    (good : ¬(G.covers area live longer u opened ∧ G.eastHit area live u opened)) :
    ∃ route last, G.Walk area u route last ∧ G.Ends area true last ∧
      (∀ s, G.cost s route ≤ longer + 6) ∧
      ∀ k ∈ G.charges (after plan bits) route, k ∉ opened := by
  have hkeep : bits none = true ∧ D.accepts bits := by simpa only [retain,selected] using accept
  obtain ⟨route,last,spine,ending⟩ := spine_to_end u inside true
  by_cases hmiss : ∀ k ∈ G.charges (after plan bits) route, k ∉ opened
  · exact ⟨route,last,spine.walk,ending,fun s => (spine.east_cost s).trans (by omega),hmiss⟩
  · push Not at hmiss
    obtain ⟨g,hg,hm⟩ := hmiss
    have strong : G.eastHit area live u opened := ⟨route,last,spine,g,charges_mono (fun k h => h.1) hg,hm⟩
    have hwest : ¬ G.covers area live longer u opened := fun h => good ⟨h,strong⟩
    have misses : ∃ west, G.WestTest area longer u west ∧ ∀ g ∈ G.charges live west, g ∉ opened := by
      by_contra! hall
      exact hwest (fun p hp => hall p hp)
    obtain ⟨west,hw,hn⟩ := misses
    obtain ⟨cutKey,hck,hkey⟩ := D.covers west hw
    obtain ⟨m,hm,hc⟩ := List.mem_filterMap.mp hck
    obtain ⟨pre,rest,eq⟩ := List.mem_iff_append.mp hm
    have within : G.site cutKey ∈ area := by
      obtain ⟨_,walk,_⟩ := hw.walk
      exact walk.charge_inside hck
    obtain ⟨head,hh,hbudget,hsub⟩ := prefix_at_charge (eq ▸ hw) hc
    obtain ⟨tail,finish,spine,ending⟩ := spine_to_end cutKey within true
    have empty := clean_east_suffix plan bits hkeep.1 hkeep.2 hkey spine
    refine ⟨head ++ tail,finish,hh.append spine.walk,ending,?_,?_⟩
    · intro s
      rw [cost_append]
      exact (Nat.add_le_add (hbudget s) (spine.east_cost s)).trans_eq (by omega)
    · intro k hk
      rw [charges_append,empty,List.append_nil] at hk
      exact hn k (eq.symm ▸ hsub (charges_mono (fun g h => h.1) hk))


/-- A missed old west test still misses after the live set decreases. -/
theorem light_route {short longer wide K : ℕ} (plan : G.Plan area live short longer K)
    (bits : Option V → Bool) {opened : Finset V}
    (good : ¬G.covers area live wide u opened) :
    ∃ route last, G.Walk area u route last ∧ G.Ends area false last ∧
      (∀ s, G.cost s route ≤ wide + 3) ∧ ∀ k ∈ G.charges (after plan bits) route, k ∉ opened := by
  have miss : ∃ path, G.WestTest area wide u path ∧ ∀ k ∈ G.charges live path, k ∉ opened := by
    by_contra! hall
    exact good (fun path hp => hall path hp)
  obtain ⟨route,hr,hm⟩ := miss
  obtain ⟨last,hw,he⟩ := hr.walk
  exact ⟨route,last,hw,he,hr.cost,fun k hk => hm k (charges_mono (fun _ h => h.1) hk)⟩

private theorem path_cost_le_length (G : Board V slots) (steps : List (Step V)) (s : ℕ) : G.cost s steps ≤ steps.length :=
  List.length_filter_le _ _

private theorem charges_le_length (G : Board V slots) (live : V → Prop) (steps : List (Step V)) :
    (G.charges live steps).toFinset.card ≤ steps.length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

/-- Appendix A.4. Follow the common direction to the first flag. The east
prefix reaches an accepted east key directly. The west prefix uses the
flag's live entry and then its basic east move. There are at most two
charged keys and at most five moves per site. -/
theorem first_prefix [Fintype V] {short longer K : ℕ} (plan : G.Plan area live short longer K)
    (bits : Option V → Bool) (inside : G.site u ∈ area) :
    (∃ path last, G.Walk area u path last ∧ G.Ends area (bits none) last ∧
      (∀ s, G.cost s path ≤ 3) ∧ G.charges (after plan bits) path = []) ∨
    ∃ path key, G.Walk area u path key ∧ G.site key ∈ area ∧ G.shore true key ∧ retain (plan key) bits ∧
      (∀ s, G.cost s path ≤ 5) ∧ (G.charges (after plan bits) path).toFinset.card ≤ 2 := by
  let next := after plan bits
  obtain ⟨path, last, spine, finishes⟩ := spine_to_end u inside (bits none)
  have fast : ∀ s, G.cost s path ≤ 3 := by
    intro s
    cases b : bits none
    · exact (b ▸ spine).west_cost s
    · exact (b ▸ spine).east_cost s
  by_cases hn : G.charges next path = []
  · exact Or.inl ⟨path,last,spine.walk,finishes,fast,hn⟩
  right
  obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil _ hn
  have hfound : ∃ g ∈ G.charges next path, g ∈ (Finset.univ : Finset V) ∧ G.site g ∉ (∅ : Finset ℕ) :=
    ⟨g,hg,Finset.mem_univ _,Finset.notMem_empty _⟩
  obtain ⟨pre,m,rest,key,eq,hc,_,_,before⟩ := first_eligible Finset.univ ∅ hfound
  have no : G.charges next pre = [] := List.eq_nil_iff_forall_not_mem.mpr
    (fun g hg => Finset.notMem_empty _ (before g hg (Finset.mem_univ _)))
  have cheap : ∀ s, G.cost s pre ≤ 3 := by
    intro s
    have hh := fast s
    rw [eq,cost_append] at hh
    exact (Nat.le_add_right ..).trans hh
  have pathSplit : G.Spine area (bits none) u (pre ++ m :: rest) last := eq ▸ spine
  obtain ⟨x, lead, tail⟩ := pathSplit.split
  cases tail with
  | next sourceInside hdir hmove restSpine =>
    have finish {paid : List (Step V)} {dest : V} (go : G.Walk area m.source paid dest)
        (len : paid.length ≤ 2) (inBlock : G.site dest ∈ area) (eastKey : G.shore true dest)
        (accepted : retain (plan dest) bits) :
        ∃ route key, G.Walk area u route key ∧ G.site key ∈ area ∧ G.shore true key ∧ retain (plan key) bits ∧
          (∀ s, G.cost s route ≤ 5) ∧ (G.charges next route).toFinset.card ≤ 2 := by
      refine ⟨pre ++ paid,dest,lead.walk.append go,inBlock,eastKey,accepted,?_,?_⟩
      · intro s
        rw [cost_append]
        exact Nat.add_le_add (cheap s) ((path_cost_le_length G paid s).trans len)
      · rw [charges_append,no,List.nil_append]
        exact (charges_le_length G next paid).trans len
    cases b : bits none with
    | true =>
      have dir : m.direction = true := hdir.trans b
      have hbasic : G.basic m.source m.direction = some m.destination := hdir.symm ▸ hmove
      have same : m.destination = key := Option.some.inj (hbasic.symm.trans (G.charge_basic hc))
      have step : G.Walk area m.source [m] key := same ▸
        (.next (m := m) sourceInside (Or.inl hbasic) (.stop m.destination))
      have onPath : key ∈ G.charges next path := by
        rw [eq]
        exact List.mem_filterMap.mpr ⟨m,List.mem_append_right _ (List.mem_cons_self ..),hc⟩
      have info := (b ▸ spine).east_charge onPath
      exact finish step (by simp) info.2.1 info.2.2 (charge_accepts plan bits dir hc)
    | false =>
      have dir : m.direction = false := hdir.trans b
      have flag : G.flagged next m.source m.direction := by
        by_contra hf
        simp [charge,hf] at hc
      obtain ⟨i, j, hlist, _, east, hbasic, accept⟩ := flag
      have shape := (G.candidate_shape hlist)
      have jsite : G.site j = G.site m.source := congrArg (· / 3) shape.2.1
      have later := G.east hbasic
      have esite : G.site east = G.site m.source := by
        change G.layer east / 3 = G.layer m.source / 3
        omega
      have eastShore : G.shore true east := by
        simp [shore]
        omega
      let step : Step V := ⟨j,true,east⟩
      have one : G.Walk area j [step] east := .next (m := step) (jsite.symm ▸ sourceInside) (Or.inl hbasic) (.stop _)
      by_cases eqj : j = m.source
      · exact finish (eqj ▸ one) (by simp) (esite.symm ▸ sourceInside) eastShore accept
      · let leap : Step V := ⟨m.source,false,j⟩
        have hcj : G.candidate m.source false i = some j := dir ▸ hlist
        have valid : G.valid leap := Or.inr ⟨eqj,i,hcj⟩
        have two : G.Walk area m.source [leap,step] east := .next (m := leap) sourceInside valid one
        exact finish two (by simp) (esite.symm ▸ sourceInside) eastShore accept


/-- Either directional test allows a free prefix on the opposite spine. -/
def DirectionalTest (G : Board V slots) (area : Set ℕ) (dir : Bool) (e : ℕ) (u : V) (path : List (Step V)) : Prop :=
  ∃ mid last pre paid, path = pre ++ paid ∧ G.Spine area (!dir) u pre mid ∧ G.Walk area mid paid last ∧
    G.Ends area dir last ∧ ∀ s, G.cost s paid ≤ e

theorem DirectionalTest.of_walk {e : ℕ} {dir : Bool} (walk : G.Walk area u path v) (finish : G.Ends area dir v)
    (hcost : ∀ s, G.cost s path ≤ e) : G.DirectionalTest area dir e u path :=
  ⟨u,v,[],path,rfl,.stop u,walk,finish,hcost⟩

def directionCover (G : Board V slots) (area : Set ℕ) (live : V → Prop) (dir : Bool) (e : ℕ)
    (u : V) (openKeys : Finset V) : Prop :=
  ∀ path, G.DirectionalTest area dir e u path → ∃ g ∈ G.charges live path, g ∈ openKeys

/-- Appendix A.4. Fix the structural draws. The prefix contributes at most
`2p` to coverage. Light-key west cover and jointly blocked heavy-key east
cover contribute the given fixed-key bound. The raw-pin hypothesis needs
to hold only at keys that can actually be open. -/
theorem round_coverage [Fintype V] {short longer wide K R : ℕ} (plan : G.Plan area live short longer K)
    (bits : Option V → Bool) {State : G.Pin → Type} [∀ i, Fintype (State i)] (law : Pins G.Pin State)
    (opened : Pins.Draw State → Finset V) {p target : ℝ} (pNonnegative : 0 ≤ p) (targetNonnegative : 0 ≤ target)
    (hpin : ∀ x g, g ∈ opened x → law.succeeds (.inl g) (x (.inl g)) ∧ law.odds (.inl g) ≤ p)
    (light : ∀ v, G.site v ∈ area → G.shore true v → plan v = none →
      law.prob (fun x => G.covers area live wide v (opened x)) ≤ target)
    (heavy : ∀ v, G.site v ∈ area → G.shore true v → (plan v).isSome →
      law.prob (fun x => G.covers area live longer v (opened x) ∧ G.eastHit area live v (opened x)) ≤ target)
    (hwest : 5 + (wide+3) ≤ R) (heast : 5 + (longer+6) ≤ R) (inside : G.site u ∈ area) :
    law.prob (fun x => G.directionCover area (after plan bits) (bits none) R u (opened x)) ≤ 2*p + target := by
  let next := after plan bits
  rcases first_prefix plan bits inside with noCharge | hasCharge
  · obtain ⟨path,last,walk,finish,cost,no⟩ := noCharge
    have empty (x : Pins.Draw State) : ¬ G.directionCover area next (bits none) R u (opened x) := by
      intro cov
      obtain ⟨g,hg,_⟩ := cov path (DirectionalTest.of_walk walk finish (fun s => (cost s).trans (by omega)))
      have noCharges : G.charges next path = [] := no
      rw [noCharges] at hg
      exact List.not_mem_nil hg
    simp only [next] at empty
    simp [Pins.prob, Pins.mean, Pins.ind, empty]
    exact add_nonneg (mul_nonneg (by norm_num) pNonnegative) targetNonnegative
  · obtain ⟨front,key,walk,within,shore,accepted,cost,charges⟩ := hasCharge
    let prefixHit := fun x : Pins.Draw State => ∃ g ∈ G.charges next front, g ∈ opened x
    let possible := (G.charges next front).toFinset.filter (fun g => law.odds (.inl g) ≤ p)
    have prefixBound : law.prob prefixHit ≤ 2 * p := by
      have force : law.prob prefixHit ≤ law.prob (fun x => ∃ g ∈ possible, law.succeeds (.inl g) (x (.inl g))) := by
        apply law.prob_mono
        rintro x ⟨g,hg,hop⟩
        exact ⟨g,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg,(hpin x g hop).2⟩,(hpin x g hop).1⟩
      apply force.trans
      apply (law.prob_union possible (fun g x => law.succeeds (.inl g) (x (.inl g)))).trans
      have each (g : V) (hg : g ∈ possible) : law.prob (fun x => law.succeeds (.inl g) (x (.inl g))) ≤ p := by
        let i : G.Pin := .inl g
        have he : law.present {i} = (fun x => law.succeeds (.inl g) (x (.inl g))) := by
          funext x
          apply propext
          simp [Pins.present, i]
        rw [← he, law.prob_present]
        simpa [Pins.weight,i] using (Finset.mem_filter.mp hg).2
      apply (Finset.sum_le_sum each).trans
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_filter_le ..).trans charges)) pNonnegative
    let localBad := fun x =>
      match plan key with
      | none => G.covers area live wide key (opened x)
      | some _ => G.covers area live longer key (opened x) ∧ G.eastHit area live key (opened x)
    have badBound : law.prob localBad ≤ target := by
      cases hp : plan key with
      | none => exact (by simpa only [localBad,hp] using light key within shore hp)
      | some D => exact (by simpa only [localBad,hp] using heavy key within shore (by simp [hp]))
    have cannot (x : Pins.Draw State) (clear : ¬prefixHit x) (good : ¬localBad x) :
        ¬ G.directionCover area next (bits none) R u (opened x) := by
      have extend {route : List (Step V)} {last : V} {b : ℕ} (hw : G.Walk area key route last)
          (ends : G.Ends area (bits none) last) (hc : ∀ s, G.cost s route ≤ b)
          (total : 5 + b ≤ R) (hn : ∀ g ∈ G.charges next route, g ∉ opened x) :
          ¬ G.directionCover area next (bits none) R u (opened x) := by
        intro cover
        have test := DirectionalTest.of_walk (walk.append hw) ends (e := R) (by
          intro s
          rw [cost_append]
          exact (Nat.add_le_add (cost s) (hc s)).trans total)
        obtain ⟨g,hg,ho⟩ := cover _ test
        rw [charges_append] at hg
        rcases List.mem_append.mp hg with hbefore | htail
        · exact clear ⟨g,hbefore,ho⟩
        · exact hn g htail ho
      cases hp : plan key with
      | none =>
        have coin : bits none = false := by simpa only [retain,hp] using accepted
        obtain ⟨route,last,hw,ends,cost,miss⟩ := light_route plan bits (by simpa only [localBad,hp] using good)
        exact extend hw (coin.symm ▸ ends) cost hwest miss
      | some D =>
        have coin : bits none = true := (show bits none = true ∧ D.accepts bits from by
          simpa only [retain,hp] using accepted).1
        obtain ⟨route,last,hw,ends,cost,miss⟩ := heavy_route plan bits within hp accepted
          (by simpa only [localBad,hp] using good)
        exact extend hw (coin.symm ▸ ends) cost heast miss
    calc
      _ ≤ law.prob (fun x => prefixHit x ∨ localBad x) := by
        apply law.prob_mono
        intro x cover
        by_contra! no
        exact cannot x no.1 no.2 cover
      _ ≤ _ := (law.prob_or prefixHit localBad).trans (add_le_add prefixBound badBound)

end HirschJournal.Marking.Board
