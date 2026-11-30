import HirschJournal.Systems

/-!
# The physical chain (§§2 and 6)

One step produces its driver and all its physical episodes before the physical
input is chosen. The inductive step joins exactly two systems. The other
recursive calls provide full clock and resource inputs on an independent list.
-/

noncomputable section

namespace HirschJournal.System

variable {allowance : ℕ}

open Set

variable {Γ : Type} {h : ℕ}

/-- §3, the output required of one geometric step. A full-input crossing has
already paid its cost. Every other selected portion crosses a designated
physical episode, in the time coordinate that survives projection. -/
def Extracts {n m : ℕ} (driver : System Γ h) (parent : Fin n → Episode)
    (physical : Fin m → Episode) (Q fullCost : ℕ) (allowance : ℕ := 2) : Prop :=
  ∀ (i : Fin n) (p : Passage) (path : Path driver p allowance), p.Crosses path.time (parent i).passage →
    ∃ portions : Fin Q → Passage, (∀ j, (portions j).Within p) ∧
      Pairwise (fun a b => Disjoint (portions a).interior (portions b).interior) ∧
      ∀ j, fullCost ≤ (portions j).breakCount path.breaks ∨
        ∃ k, (portions j).Crosses path.time (physical k).passage

/-- §3, choosing the passages. The inactive color supplies the tangent reading.
Each guarded full window supplies a previously established lower bound, and the
physical alternatives use the two actual entries in the physical input list. -/
theorem extracts_of_windows {n m Q fullCost : ℕ} {driver : System Γ h} {parent : Fin n → Episode}
    {physical : Fin m → Episode}
    (driver_windows : ∀ (i : Fin n) (p : Passage) (path : Path driver p allowance),
      p.Crosses path.time (parent i).passage →
      ∃ (c w : ℝ) (tangent : ℝ → ℝ) (early late : Fin m),
        ContinuousOn tangent p.interval ∧
        ((tangent p.left ≤ 0 ∧ 3*(Q:ℝ)+1 ≤ tangent p.right) ∨
          (tangent p.right ≤ 0 ∧ 3*(Q:ℝ)+1 ≤ tangent p.left)) ∧
        (physical early).passage.interval ⊆ Icc (c-3*w) (c-w) ∧
        (physical late).passage.interval ⊆ Icc (c+w) (c+3*w) ∧
        ∀ (j : Fin Q) (kind : Fin 3) (part : Passage), part.Within p →
          MapsTo path.time part.interval (FixedPolygon.phase c w kind) →
          part.Crosses tangent (FixedPolygon.windowPassage (3*j+kind+1)) →
          fullCost ≤ part.breakCount path.breaks) :
    driver.Extracts parent physical Q fullCost allowance := by
  intro i p path cross
  obtain ⟨c,w,tangent,early,late,cont,ends,he,hl,full⟩ := driver_windows i p path cross
  obtain ⟨portions,within,disjoint,selected⟩ := FixedPolygon.select_passages
    (continuous_fst.comp_continuousOn path.continuous) cont ends he hl
  refine ⟨portions,within,disjoint,fun j => ?_⟩
  obtain ⟨kind,phase,window⟩ | e | l := selected j
  · exact Or.inl (full j kind _ (within j) phase window)
  · exact Or.inr ⟨early,e⟩
  · exact Or.inr ⟨late,l⟩

/-- §2. With one physical system installed, Q disjoint portions multiply
its episode cost by Q unless one full input has already paid that amount. -/
theorem hard_join_of_extracts {n m Q D fullCost : ℕ} {driver physical : System Γ h}
    {parents : Fin n → Episode} {children : Fin m → Episode}
    (extract : driver.Extracts parents children Q fullCost allowance) (hard : physical.Hard children D allowance)
    (paid : Q*D ≤ fullCost) : (driver.join physical).Hard parents (Q*D) allowance := by
  intro i p path cross
  obtain ⟨parts, sub, disjoint, choices⟩ := extract i p path.driver cross
  by_cases full : ∃ j, fullCost ≤ (parts j).breakCount path.breaks
  · obtain ⟨j, enough⟩ := full
    refine (paid.trans enough).trans (Finset.card_le_card ?_)
    intro t ht
    obtain ⟨member,inside⟩ := Passage.mem_interiorBreaks.mp ht
    exact Passage.mem_interiorBreaks.mpr ⟨member,Passage.interior_subset (sub j) inside⟩
  · apply Passage.mul_le_breakCount path.breaks parts sub disjoint
    intro j
    obtain ⟨k,crossed⟩ := (choices j).resolve_left (fun fully => full ⟨j,fully⟩)
    exact hard k (parts j) (path.physical.trim (sub j)) crossed

/-- §§2 and 6. R applications use one driver per depth and one terminal input.
The geometric step supplies the actual child list within its growth bound;
the reserve is checked before requesting the terminal system on that list. -/
theorem physical_chain {Q R D P growth driverRows terminalRows : ℕ}
    (qpos : 0 < Q) (grow : 0 < growth)
    (terminal : ∀ {m : ℕ} (ep : Fin m → Episode), Episode.Separated ep → m ≤ P →
      ∃ s : System Γ h, Fintype.card s.Row ≤ terminalRows ∧ s.Hard ep D allowance)
    (step : ∀ {n : ℕ} (parent : Fin n → Episode), Episode.Separated parent → n ≤ P →
      ∃ (m : ℕ) (child : Fin m → Episode) (driver : System Γ h), Episode.Separated child ∧ m ≤ n*growth ∧
        Fintype.card driver.Row ≤ driverRows ∧ driver.Extracts parent child Q (Q^R*D) allowance)
    (depth : ℕ) (within : depth ≤ R) {n : ℕ} (parent : Fin n → Episode)
    (separated : Episode.Separated parent) (room : n * growth^depth ≤ P) :
    ∃ s : System Γ h, Fintype.card s.Row ≤ terminalRows + depth*driverRows ∧
      s.Hard parent (Q^depth*D) allowance := by
  induction depth generalizing n with
  | zero => simpa using terminal parent separated (by simpa using room)
  | succ depth ih =>
    have nroom := (Nat.le_mul_of_pos_right n (pow_pos grow (depth+1))).trans room
    obtain ⟨m,children,driver,childsep,count,rows,extract⟩ := step parent separated nroom
    have childroom : m*growth^depth ≤ P := calc
      _ ≤ (n*growth)*growth^depth := Nat.mul_le_mul_right _ count
      _ = n*growth^(depth+1) := by rw [pow_succ', Nat.mul_assoc]
      _ ≤ P := room
    obtain ⟨physical,childrows,hard⟩ := ih (by omega) children childsep childroom
    refine ⟨driver.join physical, ?_, ?_⟩
    · rw [(join_counts driver physical).1, Nat.succ_mul]
      omega
    · rw [pow_succ', Nat.mul_assoc]
      apply hard_join_of_extracts extract hard
      calc
        _ = Q^(depth+1)*D := by rw [pow_succ',Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_right D (Nat.pow_le_pow_right qpos within)

/-- §2. Traversing the full input visits all its disjoint episodes, also if
the path reverses direction in between. -/
theorem charge_full {N D : ℕ} {s : System Γ h} {episodes : Fin N → Episode}
    (hard : s.Hard episodes D allowance)
    (sep : Pairwise fun i j => (episodes i).right ≤ (episodes j).left ∨
      (episodes j).right ≤ (episodes i).left)
    {p : Passage} (path : Path s p allowance)
    (ends : path.time p.left = 0 ∧ path.time p.right = 1 ∨
      path.time p.left = 1 ∧ path.time p.right = 0) : N*D ≤ p.breakCount path.breaks := by
  apply traversalCost (τ := path.time) (continuous_fst.comp_continuousOn path.continuous) (fun i => (episodes i).passage)
  · intro i j ne
    rcases sep ne with left | right
    · left; dsimp [Episode.passage]; exact_mod_cast left
    · right; dsimp [Episode.passage]; exact_mod_cast right
  · have bounds (i : Fin N) : 0 ≤ (episodes i).passage.left ∧ (episodes i).passage.right ≤ 1 :=
      ⟨by dsimp [Episode.passage]; exact_mod_cast (episodes i).positive.le,
       by dsimp [Episode.passage]; exact_mod_cast (episodes i).interior.le⟩
    rcases ends with ⟨l,r⟩ | ⟨l,r⟩
    · exact Or.inl ⟨fun i => l.symm ▸ (bounds i).1,fun i => r.symm ▸ (bounds i).2⟩
    · exact Or.inr ⟨fun i => r.symm ▸ (bounds i).1,fun i => l.symm ▸ (bounds i).2⟩
  · intro i part sub range ends
    exact hard i part (path.trim sub) ⟨range,ends⟩

end HirschJournal.System
