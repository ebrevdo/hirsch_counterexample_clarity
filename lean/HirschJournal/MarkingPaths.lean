import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Appendix A.1–A.2. Paths and redirection on a board

The board has three consecutive layers per site. Charges are recorded on
moves. A jump can charge a key other than its destination. Tests count moves
by source site and permit an initial east spine without budget cost.
-/

noncomputable section
open Classical

namespace HirschJournal.Marking

/-- `true` is east and `false` is west. A site's layers list its west keys,
its interiors and its east keys in that order. -/
structure Board (V : Type) (slots : ℕ) where
  layer : V → ℕ
  rank : V → ℕ
  basic : V → Bool → Option V
  candidate : V → Bool → Fin slots → Option V
  east : ∀ {u v}, basic u true = some v → layer v = layer u + 1
  west : ∀ {u v}, basic u false = some v → layer v + 1 = layer u
  basic_rank : ∀ {u d v}, basic u d = some v → rank u < rank v
  candidate_shape : ∀ {u d k v}, candidate u d k = some v →
    layer u % 3 = 1 ∧ layer v = layer u ∧ basic v d = basic u d
  candidate_rank : ∀ {u d k v}, candidate u d k = some v → v ≠ u → rank u < rank v
  both_or_neither : ∀ u, (basic u true).isSome ↔ (basic u false).isSome

structure Step (V : Type) where
  source : V
  direction : Bool
  destination : V

namespace Board

variable {V : Type} {slots : ℕ} (G : Board V slots)

abbrev site (v : V) : ℕ := G.layer v / 3

def interior (v : V) : Prop := G.layer v % 3 = 1

def shore (d : Bool) (v : V) : Prop := G.layer v % 3 = if d then 2 else 0

def leaf (v : V) : Prop := G.basic v true = none

/-- The graph includes all jumps in the fixed lists. -/
def valid (m : Step V) : Prop :=
  G.basic m.source m.direction = some m.destination ∨
    m.destination ≠ m.source ∧ ∃ k, G.candidate m.source m.direction k = some m.destination

/-- Only a live candidate can certify a flag. Self candidates certify flags
and do not add moves. -/
def flagged (live : V → Prop) (u : V) (d : Bool) : Prop :=
  ∃ k v, G.candidate u d k = some v ∧ live v

def charge (live : V → Prop) (m : Step V) : Option V :=
  if G.flagged live m.source m.direction then G.basic m.source m.direction else none

def charges (live : V → Prop) (moves : List (Step V)) : List V := moves.filterMap (G.charge live)

def cost (s : ℕ) (moves : List (Step V)) : ℕ := (moves.filter fun m => G.site m.source = s).length

@[simp] theorem charges_append (live : V → Prop) (a b : List (Step V)) :
    G.charges live (a ++ b) = G.charges live a ++ G.charges live b := List.filterMap_append

@[simp] theorem cost_append (s : ℕ) (a b : List (Step V)) :
    G.cost s (a ++ b) = G.cost s a + G.cost s b := by simp [cost]

theorem charge_basic {live : V → Prop} {m : Step V} {g : V} (h : G.charge live m = some g) :
    G.basic m.source m.direction = some g := by
  unfold charge at h
  split at h
  · exact h
  · simp at h

/-- Each charge is to a key at the source's site, even on a jump. -/
theorem charge_site {live : V → Prop} {m : Step V} {g : V} (h : G.charge live m = some g) :
    G.site g = G.site m.source := by
  have hf : G.flagged live m.source m.direction := by
    by_contra hn
    simp [charge, hn] at h
  obtain ⟨k, v, hv, _⟩ := hf
  have shape := (G.candidate_shape hv).1
  cases hd : m.direction with
  | false =>
    have step := G.west (hd ▸ G.charge_basic h)
    change G.layer g / 3 = G.layer m.source / 3
    omega
  | true =>
    have step := G.east (hd ▸ G.charge_basic h)
    change G.layer g / 3 = G.layer m.source / 3
    omega

inductive Walk (area : Set ℕ) : V → List (Step V) → V → Prop
  | stop (u : V) : Walk area u [] u
  | next {m : Step V} {moves : List (Step V)} {last : V}
      (inside : G.site m.source ∈ area) (valid : G.valid m)
      (tail : Walk area m.destination moves last) : Walk area m.source (m :: moves) last

inductive Spine (area : Set ℕ) (d : Bool) : V → List (Step V) → V → Prop
  | stop (u : V) : Spine area d u [] u
  | next {m : Step V} {moves : List (Step V)} {last : V}
      (inside : G.site m.source ∈ area) (direction : m.direction = d)
      (basic : G.basic m.source d = some m.destination)
      (tail : Spine area d m.destination moves last) : Spine area d m.source (m :: moves) last

variable {G} {area : Set ℕ} {d : Bool} {u v w : V} {a b : List (Step V)}

theorem Walk.append (first : G.Walk area u a v) (last : G.Walk area v b w) :
    G.Walk area u (a ++ b) w := by
  induction first with
  | stop => exact last
  | next h₁ h₂ _ ih => exact .next h₁ h₂ (ih last)

theorem Walk.split (h : G.Walk area u (a ++ b) w) :
    ∃ v, G.Walk area u a v ∧ G.Walk area v b w := by
  induction a generalizing u with
  | nil => exact ⟨u, .stop u, h⟩
  | cons first rest ih =>
    cases h with
    | next h₁ h₂ ht =>
      obtain ⟨p, hp, hrest⟩ := ih ht
      exact ⟨p, .next h₁ h₂ hp, hrest⟩

theorem Spine.walk (h : G.Spine area d u a v) : G.Walk area u a v := by
  induction h with
  | stop => exact .stop _
  | next hi hd hb _ ih => exact .next hi (Or.inl (hd.symm ▸ hb)) ih

theorem Spine.split (h : G.Spine area d u (a ++ b) w) :
    ∃ v, G.Spine area d u a v ∧ G.Spine area d v b w := by
  induction a generalizing u with
  | nil => exact ⟨u, .stop u, h⟩
  | cons first rest ih =>
    cases h with
    | next hi hd hb ht =>
      obtain ⟨p, hp, hrest⟩ := ih ht
      exact ⟨p, .next hi hd hb hp, hrest⟩

private theorem Spine.east_layers (h : G.Spine area true u a v) :
    a.map (fun m => G.layer m.source) = List.range' (G.layer u) a.length := by
  induction h with
  | stop => simp
  | @next m moves last hi hd hb ht ih =>
    have he := G.east hb
    simp only [List.map_cons, List.length_cons, List.range'_succ, ih, he]

/-- An east spine has at most three moves from any site. -/
theorem Spine.east_cost (h : G.Spine area true u a v) (s : ℕ) : G.cost s a ≤ 3 := by
  let t := (a.filter fun m => G.site m.source = s).map (fun m => G.layer m.source)
  have sub : t ⊆ a.map (fun m => G.layer m.source) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    exact List.mem_map.mpr ⟨m, List.mem_of_mem_filter hm, rfl⟩
  have sorted : (a.map (fun m => G.layer m.source)).Nodup := by
    rw [h.east_layers]
    exact List.nodup_range'
  have sublist : t.Sublist (a.map (fun m => G.layer m.source)) :=
    List.Sublist.map _ List.filter_sublist
  have distinct : t.Nodup := sublist.nodup sorted
  have siteBounds : t.toFinset ⊆ Finset.Ico (3*s) (3*s+3) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    have hx := (List.mem_filter.mp hm).2
    have he : G.layer m.source / 3 = s := of_decide_eq_true hx
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  calc
    G.cost s a = t.length := by simp [cost, t]
    _ = t.toFinset.card := (List.toFinset_card_of_nodup distinct).symm
    _ ≤ (Finset.Ico (3*s) (3*s+3)).card := Finset.card_le_card siteBounds
    _ = 3 := by simp

def Ends (G : Board V slots) (area : Set ℕ) (d : Bool) (v : V) : Prop :=
  (G.site v ∈ area ∧ G.leaf v) ∨ (G.site v ∉ area ∧ G.shore (!d) v)

/-- Appendix A.1, a west test of budget `e` includes an initial east spine. -/
def WestTest (G : Board V slots) (area : Set ℕ) (e : ℕ) (u : V) (moves : List (Step V)) : Prop :=
  ∃ middle last pre paid, moves = pre ++ paid ∧ G.Spine area true u pre middle ∧
    G.Walk area middle paid last ∧ G.Ends area false last ∧ ∀ s, G.cost s paid ≤ e

theorem WestTest.cost (he : G.WestTest area (e := e) u a) (s : ℕ) : G.cost s a ≤ e + 3 := by
  obtain ⟨_, _, pre, paid, rfl, hp, _, _, hpaid⟩ := he
  rw [cost_append]
  exact (Nat.add_le_add (hp.east_cost s) (hpaid s)).trans_eq (Nat.add_comm 3 e)


theorem Spine.append (first : G.Spine area d u a v) (last : G.Spine area d v b w) :
    G.Spine area d u (a ++ b) w := by
  induction first with
  | stop => exact last
  | next hi hd hb _ ih => exact .next hi hd hb (ih last)

theorem WestTest.walk {e : ℕ} (he : G.WestTest area e u a) : ∃ last, G.Walk area u a last ∧ G.Ends area false last := by
  obtain ⟨_, last, pre, paid, rfl, hp, ht, he, _⟩ := he
  exact ⟨last, hp.walk.append ht, he⟩

private theorem redirect_paid {live : V → Prop} {e b₀ : ℕ} {m : Step V} {g : V}
    {free pre rest continuation : List (Step V)}
    (hp : G.Spine area true u free v) (ht : G.Walk area v (pre ++ m :: rest) w)
    (he : ∀ s, G.cost s (pre ++ m :: rest) ≤ e)
    (hz : G.charge live m = some g) (hc : G.WestTest area b₀ g continuation) :
    ∃ path, G.WestTest area (e + (b₀ + 3)) u path ∧
      G.charges live path = G.charges live (free ++ pre ++ [m]) ++ G.charges live continuation := by
  obtain ⟨endpoint, hw, ends⟩ := hc.walk
  obtain ⟨p, hpre, hrest⟩ := ht.split
  cases hrest with
  | next hi _ tail =>
    let redirected := { m with destination := g }
    have newStep : G.valid redirected := Or.inl (G.charge_basic hz)
    have walk : G.Walk area v (pre ++ redirected :: continuation) endpoint := hpre.append (.next (m := redirected) hi newStep hw)
    refine ⟨free ++ (pre ++ redirected :: continuation), ⟨v, endpoint, free, _, rfl, hp, walk, ends, ?_⟩, ?_⟩
    · intro s
      have eq : G.cost s [redirected] = G.cost s [m] := by
        simp only [cost, redirected, List.filter_cons, List.filter_nil]
        split <;> rfl
      have hprefix : G.cost s pre + G.cost s [m] ≤ e := by
        have h := he s
        rw [show pre ++ m :: rest = pre ++ ([m] ++ rest) from rfl, cost_append, cost_append] at h
        omega
      rw [show pre ++ redirected :: continuation = pre ++ ([redirected] ++ continuation) from rfl,
        cost_append, cost_append, eq, ← Nat.add_assoc]
      exact Nat.add_le_add hprefix (hc.cost s)
    · have eq : G.charges live [redirected] = G.charges live [m] := by
        simp only [charges, List.filterMap_cons, List.filterMap_nil]
        rfl
      simp only [show pre ++ redirected :: continuation = pre ++ ([redirected] ++ continuation) from rfl,
        charges_append, eq, List.append_assoc]

private theorem redirect_free {live : V → Prop} {e b₀ : ℕ} {m : Step V} {g : V}
    {pre rest continuation : List (Step V)} (hp : G.Spine area true u (pre ++ m :: rest) v)
    (hz : G.charge live m = some g) (hc : G.WestTest area b₀ g continuation) :
    ∃ path, G.WestTest area (e + (b₀ + 3)) u path ∧
      G.charges live path = G.charges live (pre ++ [m]) ++ G.charges live continuation := by
  obtain ⟨endpoint, hw, ends⟩ := hc.walk
  obtain ⟨p, hpre, hrest⟩ := hp.split
  cases hrest with
  | next hi hdir hstep tail =>
    have same : m.destination = g := Option.some.inj (hstep.symm.trans (hdir ▸ G.charge_basic hz))
    have prefixSpine : G.Spine area true u (pre ++ [m]) g :=
      same ▸ hpre.append (.next hi hdir hstep (.stop m.destination))
    exact ⟨(pre ++ [m]) ++ continuation, ⟨g, endpoint, pre ++ [m], continuation, rfl,
      prefixSpine, hw, ends, fun s => (hc.cost s).trans (Nat.le_add_left ..)⟩, G.charges_append ..⟩

/-- Appendix A.2. Redirect any charge to its charged key and concatenate a
budget-`b₀` west test there. The prefix keeps its original free spine and
moves. The appended test contributes at most `b₀+3` moves in each site. -/
theorem splice_at_charge {live : V → Prop} {e b₀ : ℕ} {m : Step V} {g : V}
    {pre rest continuation : List (Step V)} (hp : G.WestTest area e u (pre ++ m :: rest))
    (hz : G.charge live m = some g) (hc : G.WestTest area b₀ g continuation) :
    ∃ path, G.WestTest area (e + (b₀ + 3)) u path ∧
      G.charges live path = G.charges live (pre ++ [m]) ++ G.charges live continuation := by
  obtain ⟨middle, last, free, paid, eq, hfree, hpaid, _, cost⟩ := hp
  rcases List.append_eq_append_iff.mp eq with ⟨extra, hleft, hright⟩ | ⟨extra, hleft, hright⟩
  · cases extra with
    | nil =>
      rw [List.append_nil] at hleft
      rw [List.nil_append] at hright
      subst free paid
      simpa only [List.append_nil] using redirect_paid (pre := []) hfree hpaid cost hz hc
    | cons nxt remaining =>
      have same : m = nxt := (List.cons.inj hright).1
      subst nxt
      rw [hleft] at hfree
      exact redirect_free hfree hz hc
  · subst pre paid
    exact redirect_paid hfree hpaid cost hz hc


/-- Test coverage is about charged keys, which can differ from the visited vertices. -/
def covers (G : Board V slots) (area : Set ℕ) (live : V → Prop) (e : ℕ) (u : V) (cut : Finset V) : Prop :=
  ∀ path, G.WestTest area e u path → ∃ g ∈ G.charges live path, g ∈ cut

theorem WestTest.more {e f : ℕ} (he : G.WestTest area e u a) (h : e ≤ f) : G.WestTest area f u a := by
  obtain ⟨middle, last, pre, paid, eq, hp, hw, hend, cost⟩ := he
  exact ⟨middle, last, pre, paid, eq, hp, hw, hend, fun s => (cost s).trans h⟩

private theorem first_satisfying {α : Type} (P : α → Prop) (l : List α) (found : ∃ x ∈ l, P x) :
    ∃ left x right, l = left ++ x :: right ∧ P x ∧ ∀ y ∈ left, ¬ P y := by
  induction l with
  | nil => simp at found
  | cons a l ih =>
    by_cases h : P a
    · exact ⟨[], a, l, rfl, h, by simp⟩
    · have later : ∃ x ∈ l, P x := by
        obtain ⟨x, hmem, hx⟩ := found
        exact ⟨x, (List.mem_cons.mp hmem).resolve_left (fun eq => h (eq ▸ hx)), hx⟩
      obtain ⟨p, x, r, eq, hx, prior⟩ := ih later
      refine ⟨a :: p, x, r, by rw [eq]; rfl, hx, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with he | ht
      · exact he.symm ▸ h
      · exact prior y ht

/-- Split through the first eligible charge outside the current sites. -/
theorem first_eligible {live : V → Prop} (eligible : Finset V) (Z : Finset ℕ)
    (found : ∃ g ∈ G.charges live a, g ∈ eligible ∧ G.site g ∉ Z) :
    ∃ pre m rest g, a = pre ++ m :: rest ∧ G.charge live m = some g ∧ g ∈ eligible ∧ G.site g ∉ Z ∧
      ∀ y ∈ G.charges live pre, y ∈ eligible → G.site y ∈ Z := by
  let qualifies := fun m : Step V => ∃ g, G.charge live m = some g ∧ g ∈ eligible ∧ G.site g ∉ Z
  obtain ⟨g, hg, he, hZ⟩ := found
  obtain ⟨m, hm, hcharge⟩ := List.mem_filterMap.mp hg
  obtain ⟨pre, nxt, rest, eq, ⟨v, hc, hv, hsite⟩, first⟩ := first_satisfying qualifies a
    ⟨m, hm, g, hcharge, he, hZ⟩
  refine ⟨pre, nxt, rest, v, eq, hc, hv, hsite, ?_⟩
  intro y hy hye
  by_contra hf
  obtain ⟨prev, hm, hcharge⟩ := List.mem_filterMap.mp hy
  exact first prev hm ⟨y, hcharge, hye, hf⟩

def offered (G : Board V slots) (live : V → Prop) (eligible : Finset V) (path : List (Step V)) : Finset V :=
  ((G.charges live path).filter (· ∈ eligible)).toFinset

@[simp] theorem mem_offered {live : V → Prop} {eligible : Finset V} {g : V} {path : List (Step V)} :
    g ∈ G.offered live eligible path ↔ g ∈ G.charges live path ∧ g ∈ eligible := by
  simp [offered]

private theorem cost_cons (s : ℕ) (m : Step V) (rest : List (Step V)) :
    G.cost s (m :: rest) = G.cost s rest + if G.site m.source = s then 1 else 0 := by
  by_cases h : G.site m.source = s <;> simp [cost, h]

private theorem total_cost_cons (Z : Finset ℕ) (m : Step V) (rest : List (Step V)) :
    (∑ s ∈ Z, G.cost s (m :: rest)) = (∑ s ∈ Z, G.cost s rest) + if G.site m.source ∈ Z then 1 else 0 := by
  simp_rw [cost_cons, Finset.sum_add_distrib]
  simp_rw [eq_comm (a := G.site m.source)]
  rw [Finset.sum_ite_eq' Z (G.site m.source)]

private theorem charge_cons (live : V → Prop) (m : Step V) (rest : List (Step V)) :
    G.charges live (m :: rest) = (G.charge live m).toList ++ G.charges live rest := by
  unfold charges
  cases h : G.charge live m <;> simp [h]

private theorem offer_length {live : V → Prop} {eligible : Finset V} {Z : Finset ℕ}
    (hZ : ∀ g ∈ G.charges live a, g ∈ eligible → G.site g ∈ Z) :
    ((G.charges live a).filter (· ∈ eligible)).length ≤ ∑ s ∈ Z, G.cost s a := by
  induction a with
  | nil => simp [charges]
  | cons m rest ih =>
    have tail (g : V) (hg : g ∈ G.charges live rest) (he : g ∈ eligible) : G.site g ∈ Z :=
      hZ _ (by rw [charge_cons]; exact List.mem_append_right _ hg) he
    have ht := ih tail
    rw [total_cost_cons, charge_cons]
    cases h : G.charge live m with
    | none =>
      simp only [Option.toList_none, List.nil_append]
      exact ht.trans (Nat.le_add_right _ _)
    | some g =>
      by_cases he : g ∈ eligible
      · have hZ' : G.site g ∈ Z := hZ g (by rw [charge_cons, h]; simp) he
        have hs : G.site m.source ∈ Z := (G.charge_site h) ▸ hZ'
        simpa [he, hs] using Nat.add_le_add_right ht 1
      · simp only [Option.toList_some, List.singleton_append]
        simp only [List.filter_cons, decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
        exact ht.trans (Nat.le_add_right _ _)

theorem offered_card_le {live : V → Prop} {eligible : Finset V} {Z : Finset ℕ} {budget : ℕ}
    (hZ : ∀ g ∈ G.charges live a, g ∈ eligible → G.site g ∈ Z)
    (hcost : ∀ s, G.cost s a ≤ budget) : (G.offered live eligible a).card ≤ Z.card * budget := by
  unfold offered
  refine (List.toFinset_card_le _).trans ?_
  apply (offer_length hZ).trans
  exact (Finset.sum_le_sum fun s _ => hcost s).trans_eq (by simp)


/-- Appendix A.2. The branching rule offers only fresh eligible keys. Its
list meets every eligible cut covering at the larger budget, and its size
is bounded by the budget and the number of previously represented sites. -/
theorem branching_offers {live : V → Prop} {e b₀ : ℕ} {eligible prior : Finset V} {Z : Finset ℕ}
    (path : G.WestTest area e u a)
    (oldSites : ∀ g ∈ prior, G.site g ∈ Z)
    (missed : ∀ g ∈ G.charges live a, g ∉ prior)
    (available : ∀ g ∈ eligible, ∃ escape, G.WestTest area b₀ g escape ∧
      ∀ k ∈ G.charges live escape, k ∈ eligible → G.site k = G.site g) :
    ∃ offers ⊆ eligible, Disjoint offers prior ∧ offers.card ≤ Z.card * (e + 3) + 1 + (b₀ + 3) ∧
      ∀ cut ⊆ eligible, G.covers area live (e + (b₀ + 3)) u cut → ∃ g ∈ offers, g ∈ cut := by
  by_cases found : ∃ g ∈ G.charges live a, g ∈ eligible ∧ G.site g ∉ Z
  · obtain ⟨pre, m, rest, g, eq, hg, hE, hZ, hbefore⟩ := first_eligible eligible Z found
    have heach : ∀ s, G.cost s pre ≤ e + 3 := by
      intro s
      have hb := path.cost s
      rw [eq, cost_append] at hb
      exact (Nat.le_add_right ..).trans hb
    have firstCharge : G.charges live [m] = [g] := by rw [charge_cons, hg]; simp [charges]
    have orig : ∀ k ∈ G.charges live pre ++ [g], k ∈ G.charges live a := by
      intro k hk
      rw [eq, charges_append, charge_cons, hg]
      exact (List.mem_append.mp hk).elim
        (List.mem_append_left _) (fun h => List.mem_append_right _ (List.mem_append_left _ h))
    obtain ⟨escape, hesc, hsite⟩ := available g hE
    let before := G.offered live eligible pre
    let same := eligible.filter fun k => G.site k = G.site g
    let later := G.offered live same escape
    have before_bound : before.card ≤ Z.card * (e + 3) := offered_card_le hbefore heach
    have later_bound : later.card ≤ b₀ + 3 := by
      have hc : ∀ k ∈ G.charges live escape, k ∈ same → G.site k ∈ ({G.site g} : Finset ℕ) := by
        intro k _ hk
        exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hk).2
      simpa using (offered_card_le hc (fun s => hesc.cost s))
    let offers := insert g (before ∪ later)
    have origin {k : V} (hk : k ∈ offers) : k = g ∨ k ∈ before ∨ k ∈ later := by
      simp only [offers, Finset.mem_insert, Finset.mem_union] at hk
      exact hk
    refine ⟨offers, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rcases origin hk with rfl | hb | hl
      · exact hE
      · exact (mem_offered.mp hb).2
      · exact (Finset.mem_filter.mp (mem_offered.mp hl).2).1
    · apply Finset.disjoint_left.mpr
      intro k hk hp
      rcases origin hk with rfl | hb | hl
      · exact missed k (orig k (List.mem_append_right _ (by simp))) hp
      · exact missed k (orig k (List.mem_append_left _ (mem_offered.mp hb).1)) hp
      · exact hZ ((Finset.mem_filter.mp (mem_offered.mp hl).2).2 ▸ oldSites k hp)
    · have hi := (Finset.card_insert_le g (before ∪ later)).trans
        (Nat.add_le_add_right (Finset.card_union_le before later) 1)
      dsimp only [offers]
      omega
    · intro cut hcut hcov
      have htest := eq ▸ path
      obtain ⟨combined, hcomb, hc⟩ := splice_at_charge htest hg hesc
      obtain ⟨k, hk, hmem⟩ := hcov combined hcomb
      rw [hc, charges_append, firstCharge] at hk
      refine ⟨k, ?_, hmem⟩
      rcases List.mem_append.mp hk with hb | ht
      · rcases List.mem_append.mp hb with hp | hh
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_offered.mpr ⟨hp, hcut hmem⟩))
        · exact Finset.mem_insert.mpr (Or.inl (List.mem_singleton.mp hh))
      · have hm : k ∈ same := Finset.mem_filter.mpr ⟨hcut hmem, hsite k ht (hcut hmem)⟩
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_offered.mpr ⟨ht, hm⟩))
  · let offers := G.offered live eligible a
    have hs : ∀ g ∈ G.charges live a, g ∈ eligible → G.site g ∈ Z := by
      intro g hg he
      by_contra h
      exact found ⟨g, hg, he, h⟩
    have hc : offers.card ≤ Z.card * (e + 3) := offered_card_le hs (fun s => path.cost s)
    refine ⟨offers, fun _ hg => (mem_offered.mp hg).2,
      Finset.disjoint_left.mpr (fun g hg => missed g (mem_offered.mp hg).1), by omega, ?_⟩
    intro cut hcut hcov
    obtain ⟨g, hg, hm⟩ := hcov a (path.more (Nat.le_add_right ..))
    exact ⟨g, mem_offered.mpr ⟨hg, hcut hm⟩, hm⟩


/-- The budget grows by the cost of one appended screened escape for each
additional key. -/
def cutBudget (base escape count : ℕ) : ℕ := base + count * (escape + 3)

theorem cutBudget_mono {base escape j k : ℕ} (h : j ≤ k) : cutBudget base escape j ≤ cutBudget base escape k :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

private theorem cutBudget_next {base escape j : ℕ} :
    cutBudget base escape j + (escape + 3) = cutBudget base escape (j + 1) := by
  simp [cutBudget, Nat.succ_mul, Nat.add_assoc]

private def searchLayer (offers : Finset V → Finset V) : ℕ → Finset (Finset V)
  | 0 => {∅}
  | n + 1 => (searchLayer offers n).biUnion (fun S => (offers S).image (fun g => insert g S))

private theorem searchLayer_card {offers : Finset V → Finset V} {bound : ℕ}
    (cap : ∀ S, (offers S).card ≤ bound) (n : ℕ) : (searchLayer offers n).card ≤ bound ^ n := by
  induction n with
  | zero => simp [searchLayer]
  | succ n ih =>
    rw [searchLayer, pow_succ]
    calc
      _ ≤ ∑ S ∈ searchLayer offers n, ((offers S).image (fun g => insert g S)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ searchLayer offers n, bound := Finset.sum_le_sum fun S _ => Finset.card_image_le.trans (cap S)
      _ = (searchLayer offers n).card * bound := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ih

/-- A minimal cut for the increasing budgets in Appendix A.2. Eligibility
comes from the current screened set. -/
def minimalCut (G : Board V slots) (area : Set ℕ) (live : V → Prop)
    (base escape : ℕ) (start : V) (B : Finset V) : Prop :=
  G.covers area live (cutBudget base escape B.card) start B ∧
    ∀ S ⊂ B, ¬G.covers area live (cutBudget base escape S.card) start S

/-- Appendix A.2. A bounded search counts every passing minimal cut. If an
eligible subset covers all tests at the final budget, the same search either
finds a minimal covering subset or selects `K` of its keys. -/
theorem bounded_search {live : V → Prop} (eligible : Finset V) (base escape K : ℕ)
    (available : ∀ g ∈ eligible, ∃ a, G.WestTest area escape g a ∧
      ∀ k ∈ G.charges live a, k ∈ eligible → G.site k = G.site g) :
    let branch := K * (cutBudget base escape K + 3) + 1 + (escape + 3)
    ∃ nodes : Finset (Finset V),
      nodes.card ≤ ∑ n ∈ Finset.range (K + 1), branch ^ n ∧
      (∀ B ⊆ eligible, B.card ≤ K → G.minimalCut area live base escape u B → B ∈ nodes) ∧
      (∀ T ⊆ eligible, G.covers area live (cutBudget base escape K) u T →
        (∃ B ∈ nodes, B ⊆ T ∧ B.card ≤ K ∧ G.minimalCut area live base escape u B) ∨
        ∃ S ∈ nodes, S ⊆ T ∧ S.card = K) := by
  intro branch
  let C := fun e (B : Finset V) => G.covers area live (cutBudget base escape e) u B
  have cm {j k : ℕ} (h : j ≤ k) (B : Finset V) : C k B → C j B :=
    fun hc p hp => hc p (hp.more (cutBudget_mono h))
  let active := fun S : Finset V => S ⊆ eligible ∧ S.card < K ∧ ¬C S.card S
  have offerExists (S : Finset V) : ∃ offers : Finset V, offers.card ≤ branch ∧
      Disjoint offers S ∧ (active S → ∀ T ⊆ eligible, C (S.card + 1) T → ∃ g ∈ offers, g ∈ T) := by
    by_cases ha : active S
    · obtain ⟨hs, hk, hf⟩ := ha
      have hmiss : ∃ p, G.WestTest area (cutBudget base escape S.card) u p ∧
          ∀ g ∈ G.charges live p, g ∉ S := by
        by_contra! hall
        exact hf (fun p hp => hall p hp)
      obtain ⟨p, hp, hno⟩ := hmiss
      obtain ⟨offers, _, hd, hbound, hf⟩ := branching_offers (Z := S.image G.site) hp
        (fun g hg => Finset.mem_image.mpr ⟨g, hg, rfl⟩) hno available
      have hbig : (S.image G.site).card * (cutBudget base escape S.card + 3) ≤
          K * (cutBudget base escape K + 3) := Nat.mul_le_mul (Finset.card_image_le.trans hk.le)
            (Nat.add_le_add_right (cutBudget_mono hk.le) _)
      refine ⟨offers, hbound.trans (Nat.add_le_add_right (Nat.add_le_add_right hbig _) _), hd, ?_⟩
      intro _ T ht hc
      exact hf T ht (cutBudget_next ▸ hc)
    · exact ⟨∅, Nat.zero_le _, by simp, fun h => (ha h).elim⟩
  choose offers cap dis hit using offerExists
  let all := (Finset.range (K + 1)).biUnion (searchLayer offers)
  have inside {j : ℕ} (hj : j ≤ K) {B : Finset V} (hB : B ∈ searchLayer offers j) : B ∈ all :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hB⟩
  have follow (T : Finset V) (hT : T ⊆ eligible) (m : ℕ) (hm : m ≤ K) (cov : C m T) :
      (∃ S ∈ all, S ⊆ T ∧ S.card ≤ m ∧ C S.card S) ∨
      ∃ S ∈ searchLayer offers m, S ⊆ T ∧ S.card = m := by
    induction m with
    | zero => exact Or.inr ⟨∅, Finset.mem_singleton_self _, Finset.empty_subset _, Finset.card_empty⟩
    | succ m ih =>
      rcases ih (Nat.le_of_succ_le hm) (cm (Nat.le_succ _) T cov) with hstop | hcontinue
      · obtain ⟨S, hS, hs, hcard, hcov⟩ := hstop
        exact Or.inl ⟨S, hS, hs, hcard.trans (Nat.le_succ _), hcov⟩
      · obtain ⟨S, hS, sub, size⟩ := hcontinue
        by_cases hcov : C S.card S
        · exact Or.inl ⟨S, inside (Nat.le_of_succ_le hm) hS, sub, size.le.trans (Nat.le_succ _), hcov⟩
        · have ready : active S := ⟨sub.trans hT, size ▸ hm, hcov⟩
          obtain ⟨g, hg, hgT⟩ := hit S ready T hT (size ▸ cov)
          have fresh : g ∉ S := fun h => Finset.disjoint_left.mp (dis S) hg h
          refine Or.inr ⟨insert g S, ?_, Finset.insert_subset hgT sub, ?_⟩
          · apply Finset.mem_biUnion.mpr
            exact ⟨S, hS, Finset.mem_image.mpr ⟨g, hg, rfl⟩⟩
          · rw [Finset.card_insert_of_notMem fresh, size]
  refine ⟨all, ?_, ?_, ?_⟩
  · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun n _ => searchLayer_card cap n)
  · intro B hB size min
    rcases follow B hB B.card size min.1 with early | final
    · obtain ⟨S, hS, sub, _, cov⟩ := early
      have eq : S = B := by
        by_contra! ne
        exact min.2 _ (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩) cov
      exact eq ▸ hS
    · obtain ⟨S, hS, sub, eq⟩ := final
      have he := Finset.eq_of_subset_of_card_le sub eq.ge
      exact he ▸ inside size hS
  · intro T hT cov
    rcases follow T hT K le_rfl cov with early | final
    · obtain ⟨S, _, hS, hs, hcov⟩ := early
      let covering := S.powerset.filter (fun B => C B.card B)
      have nonempty : covering.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hcov⟩⟩
      obtain ⟨B, hB, hmin⟩ := covering.exists_min_image Finset.card nonempty
      obtain ⟨hb, hbC⟩ := Finset.mem_filter.mp hB
      have sub : B ⊆ S := Finset.mem_powerset.mp hb
      have eligibleB := sub.trans (hS.trans hT)
      have sizeB := (Finset.card_le_card sub).trans hs
      have min : G.minimalCut area live base escape u B := by
        refine ⟨hbC, ?_⟩
        intro D hd hdc
        have hmem : D ∈ covering := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hd.subset.trans sub), hdc⟩
        exact (Finset.card_lt_card hd).not_ge (hmin D hmem)
      have hnode : B ∈ all := by
        rcases follow B eligibleB B.card sizeB hbC with earlyB | finalB
        · obtain ⟨D,hD,hd,_ ,hcD⟩ := earlyB
          by_cases he : D = B
          · exact he ▸ hD
          · exact (min.2 D (Finset.ssubset_iff_subset_ne.mpr ⟨hd,he⟩) hcD).elim
        · obtain ⟨D,hD,hd,he⟩ := finalB
          exact (Finset.eq_of_subset_of_card_le hd he.ge) ▸ inside sizeB hD
      exact Or.inl ⟨B, hnode, sub.trans hS, sizeB, min⟩
    · obtain ⟨S, hS, sub, size⟩ := final
      exact Or.inr ⟨S, inside le_rfl hS, sub, size⟩


/-- Appendix A.2, equation `journal-extensions`. The path and first fresh
charge are selected before the draws. An eligible cut passing in an outcome
must hit a recorded prefix rank, or the first fresh site's permission must
pass, or the escape from the first fresh key is blocked. -/
theorem extension_triggers {live : V → Prop} {e b₀ : ℕ} {eligible prior : Finset V} {Z : Finset ℕ}
    (path : G.WestTest area e u a) (missed : ∀ g ∈ G.charges live a, g ∉ prior) :
    ∃ prefixKeys : Finset V, Disjoint prefixKeys prior ∧ prefixKeys.card ≤ Z.card * (e + 3) ∧
      ∃ first : Option V,
        (∀ g ∈ first.toList, g ∈ eligible ∧ G.site g ∉ Z) ∧
        ∀ (cut passing : Finset V) (blocked : V → Prop), cut ⊆ eligible → cut ⊆ passing →
          G.covers area live (e + (b₀ + 3)) u cut →
          (∀ g ∈ first.toList, ¬blocked g → ∃ escape, G.WestTest area b₀ g escape ∧
            ∀ k ∈ G.charges live escape, k ∈ passing → G.site k = G.site g) →
          (∃ g ∈ prefixKeys, g ∈ cut) ∨
            ∃ firstKey ∈ first.toList, blocked firstKey ∨ ∃ g ∈ cut, G.site g = G.site firstKey := by
  by_cases found : ∃ g ∈ G.charges live a, g ∈ eligible ∧ G.site g ∉ Z
  · obtain ⟨pre, m, rest, g, eq, hg, hE, hZ, before⟩ := first_eligible eligible Z found
    let prefixKeys := G.offered live eligible pre
    have hp : G.WestTest area e u (pre ++ m :: rest) := eq ▸ path
    have hpre : ∀ s, G.cost s pre ≤ e + 3 := by
      intro s
      have full := hp.cost s
      rw [cost_append] at full
      exact (Nat.le_add_right ..).trans full
    refine ⟨prefixKeys, ?_, offered_card_le before hpre, some g, ?_, ?_⟩
    · apply Finset.disjoint_left.mpr
      intro y hy
      have hy' : y ∈ G.charges live a := by
        rw [eq, charges_append]
        exact List.mem_append_left _ (mem_offered.mp hy).1
      exact missed y hy'
    · intro y hy
      have he : y = g := by simpa using hy
      exact he.symm ▸ ⟨hE, hZ⟩
    · intro cut passing blocked hE' hpass hc hav
      have hm : g ∈ (some g).toList := by simp
      by_cases hb : blocked g
      · exact Or.inr ⟨g, hm, Or.inl hb⟩
      obtain ⟨escape, hesc, hsame⟩ := hav g hm hb
      obtain ⟨combined, hcomb, charges_eq⟩ := splice_at_charge hp hg hesc
      obtain ⟨k, hk, hkC⟩ := hc combined hcomb
      have single : G.charges live [m] = [g] := by rw [charge_cons, hg]; simp [charges]
      rw [charges_eq, charges_append, single] at hk
      rcases List.mem_append.mp hk with hpre | htail
      · rcases List.mem_append.mp hpre with hbefore | hfirst
        · exact Or.inl ⟨k, mem_offered.mpr ⟨hbefore, hE' hkC⟩, hkC⟩
        · exact Or.inr ⟨g, hm, Or.inr ⟨k, hkC, congrArg G.site (List.mem_singleton.mp hfirst)⟩⟩
      · exact Or.inr ⟨g, hm, Or.inr ⟨k, hkC, hsame k htail (hpass hkC)⟩⟩
  · have limited : ∀ g ∈ G.charges live a, g ∈ eligible → G.site g ∈ Z := by
      intro g hg hgE
      by_contra h
      exact found ⟨g, hg, hgE, h⟩
    refine ⟨G.offered live eligible a, Finset.disjoint_left.mpr (fun _ hg => missed _ (mem_offered.mp hg).1),
      offered_card_le limited path.cost, none, by simp, ?_⟩
    intro cut passing blocked hE hp hc hav
    obtain ⟨g, hg, hcut⟩ := hc a (path.more (Nat.le_add_right ..))
    exact Or.inl ⟨g, mem_offered.mpr ⟨hg, hE hcut⟩, hcut⟩

end Board
end HirschJournal.Marking
