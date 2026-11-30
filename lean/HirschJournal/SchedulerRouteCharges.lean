import HirschJournal.LayoutUniqueness
import HirschJournal.RequestFootprints

/-!
# Ancestors of scheduler coordinates along routed module calls (§6)

Price descent keeps both scheduler lists. Advancing a list adds exactly
the parent coordinate named by that resource letter. These traces expose
the ancestor charge already associated with the resource route.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

open SupportCount

variable {Client L C A : Type}
variable [Fintype L] [Fintype A] [Fintype C] [DecidableEq L]

abbrev Key := ListKey Client L C A
abbrev Step := ResourceStep Client L C A

/-- Common-list keys in order from the scheduler's root list. -/
def commonRoute : List (Step (Client := Client) (L := L) (C := C) (A := A)) →
    List (Key (Client := Client) (L := L) (C := C) (A := A))
  | [] => [.root]
  | step :: tail =>
    match step.option with
    | .common i part letter => commonRoute tail ++ [.child (step.parent,.common i part) letter]
    | _ => commonRoute tail

/-- The same color-list operation was performed separately for each color. -/
def colorRoute (color : C) : List (Step (Client := Client) (L := L) (C := C) (A := A)) →
    List (Key (Client := Client) (L := L) (C := C) (A := A))
  | [] => [.root]
  | step :: tail =>
    match step.option with
    | .color i part letter => colorRoute color tail ++
        [.child (step.parent,step.placement.colorSlot i part color) letter]
    | _ => colorRoute color tail

/-- The two material scheduler list routes given by a resource trace. -/
structure HasScopes (e : Entries Client L C A)
    (p : Placement Client L C A) (trail : List (Step (Client := Client) (L := L) (C := C) (A := A))) : Prop where
  common : ListRoute e p.commonList (commonRoute trail)
  color : ∀ c, ListRoute e (p.colorList c) (colorRoute c trail)

/-- Every placed module's scheduler list keys have the ancestors charged
by its actual trace of common and color resource letters. -/
theorem traced_has_scopes (first : L) (h H : ℕ)
    (roots : List (ResourceRequest Client L A (h+2*H))) :
    let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
    let global := modules first (h+2*H) roots p
    ∀ item ∈ tracedModules first (h+2*H) roots p (fun _ => []),
      HasScopes (entries global) item.1.2 item.2 := by
  let p := Placement.initial (Client := Client) (Label := L) (Color := C) (Alpha := A) h H
  let global := modules first (h+2*H) roots p
  suffices walk : ∀ depth roots p before,
      (∀ m ∈ modules first depth roots p, m ∈ global) →
      (∀ client, HasScopes (entries global) p (before client)) →
      ∀ item ∈ tracedModules first depth roots p before,
        HasScopes (entries global) item.1.2 item.2 by
    exact walk _ _ p _ (fun _ hm => hm) (fun _ => ⟨.root,fun _ => .root⟩)
  intro depth
  induction depth with
  | zero =>
    intro roots p before sub has item hi
    obtain ⟨client, _, rfl⟩ := List.mem_map.mp hi
    exact has client
  | succ depth ih =>
    intro roots p before sub has item hi
    obtain ⟨node, hn, branch⟩ := List.mem_flatMap.mp hi
    rcases List.mem_cons.mp branch with rfl | next
    · exact has node.1
    · obtain ⟨option, _, child⟩ := List.mem_flatMap.mp next
      cases hr : p.route first node.1 option with
      | none => simp [hr] at child
      | some placed =>
        rw [hr] at child
        refine ih (node.2 option) placed _ (fun m hm => sub m (modules_child_subset hn hr m hm)) ?_ _ child
        intro client
        have current : (node.1,p) ∈ global := sub _ (mem_modules hn)
        have scopes := has node.1
        cases option with
        | price i =>
          by_cases height : 0 < p.height
          · have eq : p.down node.1 i = placed := by simpa [Placement.route,height] using hr
            subst placed
            exact ⟨scopes.common,scopes.color⟩
          · simp [Placement.route,height] at hr
        | common i part letter =>
          by_cases height : 0 < p.height ∧ 0 < p.commonDepth
          · have eq : p.advanceCommon node.1 i part letter = placed := by simpa [Placement.route,height] using hr
            subst placed
            have loc : p.slotKey (.common i part) = some p.commonList := by simp [Placement.slotKey,height.1]
            exact ⟨.extend (entry_of_module current loc) scopes.common,scopes.color⟩
          · simp [Placement.route,height] at hr
        | color i part letter =>
          by_cases permit : 0 < p.colorDepth ∧ (0 < p.height ∨ i = first ∧ part = false)
          · have eq : p.advanceColor node.1 i part letter = placed := by simpa [Placement.route,permit] using hr
            subst placed
            refine ⟨scopes.common, fun color => ?_⟩
            have entry : p.slotKey (p.colorSlot i part color) = some (p.colorList color) := by
              by_cases hzero : p.height = 0
              · simp [Placement.slotKey, Placement.colorSlot, hzero]
              · simp [Placement.slotKey, Placement.colorSlot, hzero, Nat.pos_of_ne_zero hzero]
            exact .extend (entry_of_module current entry) (scopes.color color)
          · simp [Placement.route,permit] at hr

end HirschJournal.Scheduler.Layout
