import HirschJournal.NativeMultiscale

/-!
# Compressing the straight legs of an actual term (Appendix A.5)

A leg stops at the first blank. Reaching a genuine micro leaf supplies a
temporary shore key. The list of visited micro terms includes that leaf,
so its mark is tested even though its shore is temporary. Witness lists
are formed from the shore inward and retain all entries from shorter legs.
-/

noncomputable section

namespace HirschJournal.NativeStates.TermLegs

/-- A subterm together with its physical layer. -/
structure Node (n : ℕ) where
  layer : ℕ
  term : Term n layer

/-- A temporary shore belongs to a genuine micro leaf on its given layer. -/
inductive Tip (n : ℕ) where
  | real (node : Node n)
  | shore (leafLayer : ℕ) (direction : Bool)

structure Leg (n : ℕ) where
  visited : List (Node n)
  key : Tip n

variable {n : ℕ} (micro : ℕ → Prop) [DecidablePred micro]

/-- Compress a leg, including every intervening micro term. -/
def straight (d : Bool) : {j : ℕ} → (t : Term n j) → Leg n
  | j, .leaf _ =>
    if micro j then ⟨[⟨j,.leaf j⟩],.shore j d⟩ else ⟨[],.real ⟨j,.leaf j⟩⟩
  | _, .fork (j := j) h l r =>
    if micro (j+1) then
      let rest := if d then straight d r else straight d l
      ⟨⟨j+1,.fork h l r⟩ :: rest.visited,rest.key⟩
    else ⟨[],.real ⟨j+1,.fork h l r⟩⟩

/-- The same shore key is read at each micro term on a straight leg. The
entire remaining leg there is a suffix of the current leg. -/
theorem key_and_suffix (d : Bool) {j : ℕ} (t : Term n j) (v : Node n)
    (onLeg : v ∈ (straight micro d t).visited) :
    (straight micro d v.term).key = (straight micro d t).key ∧
      (straight micro d v.term).visited <:+ (straight micro d t).visited := by
  induction t with
  | leaf j =>
    by_cases m : micro j
    · simp only [straight,m,ite_true,List.mem_singleton] at onLeg
      subst v; exact ⟨rfl,by simp⟩
    · simp [straight,m] at onLeg
  | @fork j inside l r ihl ihr =>
    by_cases m : micro (j+1)
    · cases d <;> simp only [straight,m,ite_true,Bool.false_eq_true,ite_false,List.mem_cons] at onLeg ⊢
      · rcases onLeg with rfl|hv
        · exact ⟨by simp [straight,m], by simp [straight,m]⟩
        · obtain ⟨key,suffix⟩ := ihl hv
          exact ⟨key,suffix.trans (List.suffix_cons ..)⟩
      · rcases onLeg with rfl|hv
        · exact ⟨by simp [straight,m], by simp [straight,m]⟩
        · obtain ⟨key,suffix⟩ := ihr hv
          exact ⟨key,suffix.trans (List.suffix_cons ..)⟩
    · simp [straight,m] at onLeg

/-- The greedy law determines whether to retain the current term. Filtering
the actual leg records the result of those individual retention decisions. -/
def witnesses (keep : Bool → Node n → Bool) (d : Bool) (v : Node n) :=
  (straight micro d v.term).visited.filter (keep d)

theorem witnesses_inherit (keep : Bool → Node n → Bool) (d : Bool) {j : ℕ} (t : Term n j)
    {u v : Node n} (onLeg : u ∈ (straight micro d t).visited) (member : v ∈ witnesses micro keep d u) :
    v ∈ witnesses micro keep d ⟨j,t⟩ := by
  obtain ⟨earlier,retained⟩ := List.mem_filter.mp member
  have suffix := (key_and_suffix micro d t u onLeg).2
  exact List.mem_filter.mpr ⟨suffix.sublist.subset earlier,retained⟩

/-- A path beginning at a temporary shore has no physical step left to take.
The genuine leaf was included in the leg that entered that shore. -/
def Continuation (valid : Node n → Prop) (endpt : Tip n) (dirs : List Bool) : Prop :=
  match endpt with
  | .real v => Path (fun i t => valid ⟨i,t⟩) v.term dirs
  | .shore _ _ => dirs = []

/-- Expand a basic move to the first blank, or stop at the genuine leaf
whose temporary shore was reached. Exactly one constant-direction string
is prefixed to the continuation. -/
theorem expand_leg (valid : Node n → Prop) (d : Bool) {j : ℕ} (t : Term n j) (tail : List Bool)
    (clear : ∀ v ∈ (straight micro d t).visited, valid v)
    (rest : Continuation valid (straight micro d t).key tail) :
    ∃ k, Path (fun i t => valid ⟨i,t⟩) t (List.replicate k d ++ tail) := by
  induction t with
  | leaf j =>
    by_cases m : micro j
    · have eq : tail = [] := by simpa [straight,m,Continuation] using rest
      subst tail
      exact ⟨0,.leaf _ (clear _ (by simp [straight,m]))⟩
    · exact ⟨0,by simpa [straight,m,Continuation] using rest⟩
  | @fork j inside l r ihl ihr =>
    by_cases m : micro (j+1)
    · have root := clear ⟨_,.fork inside l r⟩ (by simp [straight,m])
      cases d
      · simp only [straight,m,ite_true,Bool.false_eq_true,ite_false] at clear rest
        obtain ⟨k,part⟩ := ihl (fun v hv => clear v (List.mem_cons_of_mem _ hv)) rest
        exact ⟨k+1,by simpa only [List.replicate_succ,List.cons_append] using Path.west root part⟩
      · simp only [straight,m,ite_true] at clear rest
        obtain ⟨k,part⟩ := ihr (fun v hv => clear v (List.mem_cons_of_mem _ hv)) rest
        exact ⟨k+1,by simpa only [List.replicate_succ,List.cons_append] using Path.east root part⟩
    · exact ⟨0,by simpa [straight,m,Continuation] using rest⟩

/-- A jump ends at a listed micro term on the same physical leg. Expanding
it therefore prefixes a (possibly shorter) string in the same direction. -/
theorem expand_jump (valid : Node n → Prop) (d : Bool) {j : ℕ} (t : Term n j) {v : Node n}
    (target : v ∈ (straight micro d t).visited) (tail : List Bool)
    (clear : ∀ u ∈ (straight micro d t).visited, valid u)
    (rest : Path (fun i t => valid ⟨i,t⟩) v.term tail) :
    ∃ k, Path (fun i t => valid ⟨i,t⟩) t (List.replicate k d ++ tail) := by
  induction t with
  | leaf j =>
    by_cases m : micro j
    · simp only [straight,m,ite_true,List.mem_singleton] at target
      subst v; exact ⟨0,rest⟩
    · simp [straight,m] at target
  | @fork j inside l r ihl ihr =>
    by_cases m : micro (j+1)
    · have root := clear ⟨_,.fork inside l r⟩ (by simp [straight,m])
      cases d
      · simp only [straight,m,ite_true,Bool.false_eq_true,ite_false,List.mem_cons] at target
        rcases target with rfl|later
        · exact ⟨0,rest⟩
        · obtain ⟨k,part⟩ := ihl later (fun u hu => clear u (by simp [straight,m,hu]))
          exact ⟨k+1,by simpa only [List.replicate_succ,List.cons_append] using Path.west root part⟩
      · simp only [straight,m,ite_true,List.mem_cons] at target
        rcases target with rfl|later
        · exact ⟨0,rest⟩
        · obtain ⟨k,part⟩ := ihr later (fun u hu => clear u (by simp [straight,m,hu]))
          exact ⟨k+1,by simpa only [List.replicate_succ,List.cons_append] using Path.east root part⟩
    · simp [straight,m] at target

end HirschJournal.NativeStates.TermLegs
