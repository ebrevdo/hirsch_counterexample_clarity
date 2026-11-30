import HirschJournal.TermEscape
import HirschJournal.NativeOrderedGrid

/-!
# The outward path from a blank (Appendix A.5)

Follow a single physical direction until the first mark. From that mark
continue to its directional key and take the certified escape. The first
part contributes at most one turn at its junction with the escape.
-/

noncomputable section

namespace HirschJournal.NativeStates.TermLegs.Representation

open HirschJournal.Marking

variable {n slots children : ℕ} {V : Type} {G : Board V slots} {micro : ℕ → Prop}
  [DecidablePred micro] {keep : Bool → Node n → Bool} (R : Representation micro G keep)

/-- The terms along the entire physical spine in one direction. -/
def spine (d : Bool) : {i : ℕ} → (t : Term n i) → List (Node n)
  | j,.leaf _ => [⟨j,.leaf j⟩]
  | _,.fork h l r => ⟨_,.fork h l r⟩ :: (if d then spine d r else spine d l)

/-- The directional spine meets a foreign site before encountering its first
mark. The hypothesis concerns ordinary site addresses on this spine. -/
theorem blank_escape (sites : Finset ℕ) (enumerated : ∀ u, G.site u ∈ sites)
    {home : ℕ → Fin children} (located : R.KeysAtSite (fun v => (home v.layer).val))
    {live : V → Prop} {old : Finset V} {orientation : Bool} {E i : ℕ}
    (t : Term n i) (outward : Bool)
    (foreign : ∀ v ∈ spine outward t, micro v.layer → home v.layer ≠ home i) :
    let keys := G.finalOpen Set.univ live old orientation E
    ∃ bad : Option (Fin children), bad ≠ some (home i) ∧
      ∃ dirs, turns dirs ≤ sites.card * (E+3) + 1 ∧
        Path (fun j p => R.Marked live keys ⟨j,p⟩ → bad = some (home j)) t dirs := by
  classical
  let keys := G.finalOpen Set.univ live old orientation E
  let mark := R.Marked live keys
  let start := home i
  have follow {j : ℕ} (term : Term n j)
      (away : ∀ v ∈ spine outward term, micro v.layer → home v.layer ≠ start) :
      ∃ bad : Option (Fin children), bad ≠ some start ∧ ∃ k word,
        turns word ≤ sites.card * (E+3) ∧ Path (fun s p => mark ⟨s,p⟩ → bad = some (home s))
          term (List.replicate k outward ++ word) := by
    induction term with
    | leaf j =>
      by_cases hm : mark ⟨j,.leaf j⟩
      · exact ⟨some (home j),fun he => away ⟨j,.leaf j⟩ (by simp [spine]) hm.1
          (Option.some.inj he),0,[],Nat.zero_le _,.leaf _ (fun _ => rfl)⟩
      · exact ⟨none,by simp,0,[],Nat.zero_le _,.leaf _ (fun h => False.elim (hm h))⟩
    | @fork j inside left right ihl ihr =>
      let a : Node n := ⟨_,.fork inside left right⟩
      by_cases hm : mark a
      · obtain ⟨g,hg,look⟩ := (hm.2 outward).2
        have here := located a hm.1 outward g look
        obtain ⟨word,bound,cont⟩ := R.from_final_key (fun _ => Set.mem_univ _) sites enumerated located hg
        rw [look] at cont
        have clear (v) (hv : v ∈ (straight micro outward a.term).visited) (_ : mark v) :
            (home v.layer).val = G.site g := by
          exact (located v (visited_micro outward a.term hv) outward g
            (look.trans (key_and_suffix micro outward a.term v hv).1.symm)).symm
        obtain ⟨k,part⟩ := expand_leg micro (fun v => mark v → (home v.layer).val = G.site g)
          outward a.term word clear cont
        refine ⟨some (home a.layer),fun h => away a (by simp [a,spine]) hm.1 (Option.some.inj h),
          k,word,bound,part.weaken ?_⟩
        intro s v ok h
        exact congrArg some (Fin.ext (here.symm.trans (ok h).symm))
      · have root : ∀ {bad : Option (Fin children)}, mark a → bad = some (home a.layer) :=
          fun h => False.elim (hm h)
        cases outward
        · obtain ⟨bad,neq,k,word,bound,path⟩ := ihl (fun v hv => away v (by simp [spine,hv]))
          exact ⟨bad,neq,k+1,word,bound,by simpa [List.replicate_succ] using Path.west root path⟩
        · obtain ⟨bad,neq,k,word,bound,path⟩ := ihr (fun v hv => away v (by simp [spine,hv]))
          exact ⟨bad,neq,k+1,word,bound,by simpa [List.replicate_succ] using Path.east root path⟩
  obtain ⟨bad,neq,k,word,bound,path⟩ := follow t foreign
  refine ⟨bad,neq,_,?_,path⟩
  have joined := turns_append_le (List.replicate k outward) word
  rw [straight_turns_zero] at joined
  omega

end HirschJournal.NativeStates.TermLegs.Representation
