import HirschJournal.OneChord
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Scheduler locations and requests

This is the recursive list routing in §4.5. A price letter changes the
physical attachment and height. Common and color letters change only the
corresponding scheduler list keys. The color letters advance every color
in parallel.
-/

noncomputable section

open Set

namespace HirschJournal.Scheduler.Layout

inductive Slot (Label Color : Type)
  | common (i : Label) (pricePart : Bool)
  | color (i : Label) (gPart : Bool) (c : Color)
  | leaf (c : Color)
  deriving Fintype

abbrev Coordinate (Client Label Color : Type) := Client × Slot Label Color

/-- Exactly the price, common-position/letter and color-position/letter options. -/
inductive Letter (Label Alpha : Type)
  | price (i : Label)
  | common (i : Label) (pricePart : Bool) (a : Alpha)
  | color (i : Label) (gPart : Bool) (a : Alpha)
  deriving Fintype

/-- A list is either the root list or the particular letter list of a
particular existing scheduler coordinate. -/
inductive ListKey (Client Label Color Alpha : Type)
  | root
  | child (atCoord : Coordinate Client Label Color) (a : Alpha)

/-- Price descent changes the attachment. All modules at a common
attachment share the geometric invariant under list descent. -/
structure Placement (Client Label Color Alpha : Type) where
  height : ℕ
  commonDepth : ℕ
  colorDepth : ℕ
  parent : Option (Client × Label)
  commonList : ListKey Client Label Color Alpha
  colorList : Color → ListKey Client Label Color Alpha

variable {Client Label Color Alpha : Type}

namespace Placement

def initial (h H : ℕ) : Placement Client Label Color Alpha :=
  ⟨h, H, H, none, .root, fun _ => .root⟩

def cost (p : Placement Client Label Color Alpha) : ℕ :=
  p.height + p.commonDepth + p.colorDepth

def down (p : Placement Client Label Color Alpha) (client : Client) (i : Label) :
    Placement Client Label Color Alpha :=
  {p with height := p.height - 1, parent := some (client, i)}

def advanceCommon (p : Placement Client Label Color Alpha) (client : Client)
    (i : Label) (part : Bool) (a : Alpha) : Placement Client Label Color Alpha :=
  {p with commonDepth := p.commonDepth - 1, commonList := .child (client, .common i part) a}

def colorSlot (p : Placement Client Label Color Alpha) (i : Label) (part : Bool) (c : Color) :
    Slot Label Color :=
  if p.height = 0 then .leaf c else .color i part c

def advanceColor (p : Placement Client Label Color Alpha) (client : Client)
    (i : Label) (part : Bool) (a : Alpha) : Placement Client Label Color Alpha :=
  { p with
    colorDepth := p.colorDepth - 1
    colorList := fun c => .child (client, p.colorSlot i part c) a }

/-- At height zero there is one color position per color, encoded by the
fixed first label and first part of the resource color alphabet. -/
def route [DecidableEq Label] (first : Label) (p : Placement Client Label Color Alpha)
    (client : Client) : Letter Label Alpha → Option (Placement Client Label Color Alpha)
  | .price i => if 0 < p.height then some (p.down client i) else none
  | .common i part a => if 0 < p.height ∧ 0 < p.commonDepth
      then some (p.advanceCommon client i part a) else none
  | .color i part a => if 0 < p.colorDepth ∧ (0 < p.height ∨ i = first ∧ part = false)
      then some (p.advanceColor client i part a) else none

theorem route_cost [DecidableEq Label] {first : Label}
    {p next : Placement Client Label Color Alpha} {client : Client}
    {letter : Letter Label Alpha} (h : p.route first client letter = some next) :
    next.cost + 1 = p.cost := by
  cases letter with
  | price i =>
    by_cases hh : 0 < p.height
    · simp [route, hh] at h
      subst next
      simp [cost, down]
      omega
    · simp [route, hh] at h
  | common i part a =>
    by_cases hh : 0 < p.height ∧ 0 < p.commonDepth
    · simp [route, hh] at h
      subst next
      simp [cost, advanceCommon]
      omega
    · simp [route, hh] at h
  | color i part a =>
    by_cases hh : 0 < p.colorDepth ∧ (0 < p.height ∨ i = first ∧ part = false)
    · simp [route, hh] at h
      subst next
      simp [cost, advanceColor]
      omega
    · simp [route, hh] at h

/-- At its height the client contributes exactly the §4.5 coordinate
positions. Each position is inserted in the currently selected list. -/
def slotKey (p : Placement Client Label Color Alpha) :
    Slot Label Color → Option (ListKey Client Label Color Alpha)
  | .common _ _ => if 0 < p.height then some p.commonList else none
  | .color _ _ c => if 0 < p.height then some (p.colorList c) else none
  | .leaf c => if p.height = 0 then some (p.colorList c) else none

end Placement

abbrev ResourceRequest (Client Label Alpha : Type) (depth : ℕ) :=
  Request Client (Letter Label Alpha) depth

def clientOf : (depth : ℕ) → ResourceRequest Client Label Alpha depth → Client
  | 0, i => i
  | _ + 1, i => i.1

abbrev ModulePlacement (Client Label Color Alpha : Type) :=
  Client × Placement Client Label Color Alpha

/-- Create one module for each read resource request, recursively reading
all designated lists. Unused options add no modules. -/
def modules [DecidableEq Label] [Fintype Label] [Fintype Alpha] (first : Label) :
    (depth : ℕ) → List (ResourceRequest Client Label Alpha depth) →
      Placement Client Label Color Alpha → List (ModulePlacement Client Label Color Alpha)
  | 0, roots, p => roots.map fun i => (i, p)
  | depth + 1, roots, p => roots.flatMap fun node =>
      (node.1, p) :: Finset.univ.toList.flatMap fun letter =>
        match p.route first node.1 letter with
        | none => []
        | some next => modules first depth (node.2 letter) next

variable [DecidableEq Label] [Fintype Label] [Fintype Alpha]

theorem mem_modules {first : Label} {depth : ℕ}
    {roots : List (ResourceRequest Client Label Alpha depth)}
    {p : Placement Client Label Color Alpha} {node : ResourceRequest Client Label Alpha depth}
    (hn : node ∈ roots) : (clientOf depth node, p) ∈ modules first depth roots p := by
  cases depth with
  | zero => exact List.mem_map.mpr ⟨node, hn, rfl⟩
  | succ depth => exact List.mem_flatMap.mpr ⟨node, hn, List.mem_cons_self⟩

theorem modules_child_subset {first : Label} {depth : ℕ}
    {roots : List (ResourceRequest Client Label Alpha (depth + 1))}
    {p next : Placement Client Label Color Alpha}
    {node : ResourceRequest Client Label Alpha (depth + 1)} (hn : node ∈ roots)
    {letter : Letter Label Alpha} (hroute : p.route first node.1 letter = some next) :
    ∀ m ∈ modules first depth (node.2 letter) next, m ∈ modules first (depth + 1) roots p := by
  intro m hm
  refine List.mem_flatMap.mpr ⟨node, hn, List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨letter, by simp, ?_⟩)⟩
  rwa [hroute]

abbrev Entry (Client Label Color Alpha : Type) :=
  Coordinate Client Label Color × ListKey Client Label Color Alpha

/-- Group the declared coordinate requests by their scheduler list keys. -/
def entries [Fintype Color] (ms : List (ModulePlacement Client Label Color Alpha)) :
    List (Entry Client Label Color Alpha) :=
  ms.flatMap fun (i, p) => Finset.univ.toList.filterMap fun slot =>
    (p.slotKey slot).map fun key => ((i, slot), key)

omit [DecidableEq Label] [Fintype Alpha] in
theorem entry_of_module [Fintype Color]
    {ms : List (ModulePlacement Client Label Color Alpha)}
    {i : Client} {p : Placement Client Label Color Alpha} (hm : (i, p) ∈ ms)
    {slot : Slot Label Color} {key : ListKey Client Label Color Alpha}
    (hk : p.slotKey slot = some key) : ((i, slot), key) ∈ entries ms := by
  refine List.mem_flatMap.mpr ⟨(i, p), hm, List.mem_filterMap.mpr ⟨slot, by simp, ?_⟩⟩
  simp [hk]

variable [Fintype Color]

/-- Build the scheduler request lists. Coordinates in the same list keep
their own keys for each letter. -/
def schedulerList (e : List (Entry Client Label Color Alpha)) :
    (depth : ℕ) → ListKey Client Label Color Alpha →
      List (Request (Coordinate Client Label Color) Alpha depth)
  | 0, key => by
    classical
    exact (e.filter (fun item => item.2 = key)).map Prod.fst
  | d + 1, key => by
    classical
    exact (e.filter (fun item => item.2 = key)).map fun item =>
      (item.1, fun a => schedulerList e d (.child item.1 a))

omit [DecidableEq Label] [Fintype Label] [Fintype Alpha] [Fintype Color] in
theorem coordinate_of_viable_list {e : List (Entry Client Label Color Alpha)}
    {U : Set (Coordinate Client Label Color)} {key : ListKey Client Label Color Alpha}
    {coord : Coordinate Client Label Color} (hentry : (coord, key) ∈ e)
    (hv : Viable (schedulerList e 0 key) U) : coord ∈ U := by
  classical
  apply hv coord
  exact List.mem_map.mpr ⟨(coord, key), List.mem_filter.mpr ⟨hentry, by simp⟩, rfl⟩

omit [DecidableEq Label] [Fintype Label] [Fintype Alpha] [Fintype Color] in
theorem advance_of_viable_list {e : List (Entry Client Label Color Alpha)}
    {U : Set (Coordinate Client Label Color)} {key : ListKey Client Label Color Alpha}
    {coord : Coordinate Client Label Color} (hentry : (coord, key) ∈ e)
    {d : ℕ} (hv : Viable (schedulerList e (d + 1) key) U) (hmiss : coord ∉ U) :
    ∃ a : Alpha, Viable (schedulerList e d (.child coord a)) U := by
  classical
  have he : (coord, fun a => schedulerList e d (.child coord a)) ∈ schedulerList e (d + 1) key :=
    List.mem_map.mpr ⟨(coord, key), List.mem_filter.mpr ⟨hentry, by simp⟩, rfl⟩
  rcases hv _ he with h | h
  · exact False.elim (hmiss h)
  · exact h

end HirschJournal.Scheduler.Layout
