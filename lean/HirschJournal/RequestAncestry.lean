import HirschJournal.OneChord
import HirschJournal.NativeSupport

/-!
# Ancestry in a coordinate request forest (§6)

A node is an occurrence, indexed by a root-list position and the route of
letter and child-list positions from that root. Two traversals that use
the same occurrence share its coordinate charge.
-/

noncomputable section

namespace HirschJournal
namespace Request

variable {I Γ : Type}

/-- The coordinate at the indicated route. List positions distinguish
requests with identical coordinates or identical subtrees. -/
def pathEntry : {h : ℕ} → Request I Γ h → List (Γ × ℕ) → Option I
  | 0, request, [] => some request
  | 0, _, _ :: _ => none
  | _ + 1, request, [] => some request.1
  | _ + 1, request, (letter, slot) :: rest =>
    (request.2 letter)[slot]?.bind (fun child => pathEntry child rest)

theorem pathEntry_parent {h : ℕ} (request : Request I Γ h)
    (route : List (Γ × ℕ)) (edge : Γ × ℕ) :
    (pathEntry request (route ++ [edge])).isSome → (pathEntry request route).isSome := by
  induction h generalizing route with
  | zero =>
    cases route <;> simp [pathEntry]
  | succ h ih =>
    cases route with
    | nil => simp [pathEntry]
    | cons first rest =>
      obtain ⟨letter, slot⟩ := first
      rw [List.cons_append, pathEntry, pathEntry]
      generalize he : (request.2 letter)[slot]? = child
      cases child with
      | none => simp
      | some child => exact ih child rest

theorem pathEntry_length {h : ℕ} (request : Request I Γ h) (route : List (Γ × ℕ)) :
    (pathEntry request route).isSome → route.length ≤ h := by
  induction h generalizing route with
  | zero =>
    cases route <;> simp [pathEntry]
  | succ h ih =>
    cases route with
    | nil => simp
    | cons first rest =>
      obtain ⟨letter, slot⟩ := first
      rw [pathEntry]
      generalize he : (request.2 letter)[slot]? = child
      cases child with
      | none => simp
      | some child =>
        intro present
        exact Nat.succ_le_succ (ih child rest present)

variable {h : ℕ} (roots : List (Request I Γ h))

/-- Store edges from the current occurrence back toward the root, so that
taking the parent drops the first entry. -/
structure Occurrence where
  root : Fin roots.length
  route : List (Γ × ℕ)
  present : (pathEntry roots[root] route.reverse).isSome

namespace Occurrence

variable {roots}

/-- The coordinate named at this request occurrence. -/
def coordinate (node : Occurrence roots) : I :=
  (pathEntry roots[node.root] node.route.reverse).get node.present

/-- An occurrence at a root has no parent. -/
def parent (node : Occurrence roots) : Option (Occurrence roots) :=
  match hr : node.route with
  | [] => none
  | edge :: rest => some ⟨node.root, rest, pathEntry_parent _ rest.reverse edge
      (by simpa only [hr, List.reverse_cons] using node.present)⟩

theorem parent_route_drop {next node : Occurrence roots} (he : node.parent = some next) :
    next.route.length < node.route.length := by
  cases node with
  | mk root route present =>
    cases route with
    | nil => simp [parent] at he
    | cons edge rest =>
      simp only [parent, Option.some.injEq] at he
      subst next
      exact Nat.lt_succ_self _

/-- The geometric ancestry bounds apply to this actual forest, even when
the letter lists contain several children. -/
def forest (roots : List (Request I Γ h)) : SupportCount.RequestForest (Occurrence roots) where
  parent := parent
  rank node := node.route.length
  drops := parent_route_drop

theorem rank_le (node : Occurrence roots) : (forest roots).rank node ≤ h := by
  change node.route.length ≤ h
  rw [← List.length_reverse]
  exact pathEntry_length _ _ node.present

/-- The ancestor list of a request can use no more than one occurrence per
remaining depth, together with the root. -/
theorem lineage_length (node : Occurrence roots) : ((forest roots).lineage node).length ≤ h + 1 :=
  ((forest roots).lineage_length_le_rank node).trans (Nat.add_le_add_right node.rank_le 1)

/-- The section 6 idle-entry bound holds for clock requests of arbitrary shape. -/
theorem idle_support {Clock : Type} [Fintype Clock] [DecidableEq Clock] (embed : I → Clock)
    (node : Occurrence roots) :
    ∃ charge : Finset Clock,
      SupportCount.support (SupportCount.projection (embed node.coordinate)) ⊆ charge ∧
      charge.card ≤ h + 1 := by
  let : DecidableEq (Occurrence roots) := Classical.decEq _
  exact ⟨SupportCount.idleCharge (forest roots) (embed ∘ coordinate) node,
    SupportCount.idle_support_charged (forest roots) (embed ∘ coordinate) node,
    SupportCount.idle_charge_count (forest roots) (embed ∘ coordinate) node node.rank_le⟩

end Occurrence
end Request
end HirschJournal
