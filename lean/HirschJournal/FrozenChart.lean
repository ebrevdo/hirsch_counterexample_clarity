import HirschJournal.HeightPanel

/-!
# Exact cutoff dependence of a native module chart

Changing the local data of an unbuilt higher level leaves every row,
coordinate name and right side of each lower module intact. This permits
constructing the panel bottom-up with actual child shifts.
-/

noncomputable section

namespace HirschJournal.Scheduler.Layout

variable {Client L C Alpha T S : Type} [DecidableEq Client]
variable [Fintype L] [Fintype C] [Fintype T] [Fintype S]
variable (fallback : L) (ms : List (ModulePlacement Client L C Alpha))
variable (time slope : ℝ) (probes : C → ℝ)
variable (load load' : ModulePlacement Client L C Alpha → LevelSlice L C T S)

/-- The data needed to recognize an authored row in physical coordinates. -/
structure FrozenChart (Client L C : Type) where
  slice : ChildSlice C
  names : slice.Coord → Coordinate Client L C
  owns : slice.Row → Prop

private def chartAt (height : ℕ) (m : ModulePlacement Client L C Alpha) : FrozenChart Client L C :=
  ⟨nativeSlice fallback ms time slope probes load height m,
    coordinateNames fallback ms time slope probes load height m,
    introduced fallback ms time slope probes load height m⟩

private def combine {n : ℕ} (m : ModulePlacement Client L C Alpha)
    (attached : Fin n → L) (localData : LevelSlice L C T S) (child : Fin n → FrozenChart Client L C) :
    FrozenChart Client L C where
  slice := localData.data.toChildSlice (fun j => (child j).slice) attached
    (fun _ _ => 0) (fun _ _ => le_rfl) localData.epsNonnegative
    localData.priceNonnegative localData.signalNonnegative
  names
    | .inl i => (m.1,.common i false)
    | .inr (.inl i) => (m.1,.common i true)
    | .inr (.inr (.inl (i,c))) => (m.1,.color i false c)
    | .inr (.inr (.inr (.inl (i,c)))) => (m.1,.color i true c)
    | .inr (.inr (.inr (.inr ⟨j,k⟩))) => (child j).names k
  owns
    | .child _ => False
    | .fFloor _ _ | .gFloor _ _ | .yFloor _ _ => m.2.parent ≠ none
    | _ => True

private theorem chartAt_succ (height : ℕ) (m : ModulePlacement Client L C Alpha) :
    chartAt fallback ms time slope probes load (height+1) m =
      combine m (fun j => (((children ms m.1 height).get j).2.parent.map Prod.snd).getD fallback)
        (load m) (fun j => chartAt fallback ms time slope probes load height ((children ms m.1 height).get j)) :=
  by
    unfold chartAt combine
    congr 1
    · funext i
      rcases i with i | (i | (⟨i,c⟩ | (⟨i,c⟩ | ⟨j,k⟩))) <;> rfl
    · funext r
      cases r <;> rfl

private theorem chartAt_eq (height : ℕ) (m : ModulePlacement Client L C Alpha) (hm : m ∈ ms)
    (sameHeight : m.2.height = height)
    (agreement : ∀ n ∈ ms, n.2.height ≤ height → load n = load' n) :
    chartAt fallback ms time slope probes load height m = chartAt fallback ms time slope probes load' height m := by
  induction height generalizing m with
  | zero => rfl
  | succ height ih =>
    have he := agreement m hm sameHeight.le
    have kids : (fun j : Fin (children ms m.1 height).length =>
          chartAt fallback ms time slope probes load height ((children ms m.1 height).get j)) =
        (fun j : Fin (children ms m.1 height).length =>
          chartAt fallback ms time slope probes load' height ((children ms m.1 height).get j)) := by
      funext j
      have hChild := mem_children_iff.mp (List.get_mem (children ms m.1 height) j)
      exact ih _ hChild.1 hChild.2.1 (fun n hn ht => agreement n hn (Nat.le_succ_of_le ht))
    rw [chartAt_succ, chartAt_succ, he, kids]

/-- Future data do not affect even the full dependent native slice of
any existing subtree, independently of its later attachment. -/
theorem freeze_nativeSlice (height : ℕ) (m : ModulePlacement Client L C Alpha) (hm : m ∈ ms)
    (hh : m.2.height = height) (agreement : ∀ n ∈ ms, n.2.height ≤ height → load n = load' n) :
    nativeSlice fallback ms time slope probes load height m =
      nativeSlice fallback ms time slope probes load' height m :=
  congrArg FrozenChart.slice (chartAt_eq fallback ms time slope probes load load' height m hm hh agreement)

namespace FrozenChart

variable (c : FrozenChart Client L C)

def Row := {r : c.slice.Row // c.owns r}

def normal (r : c.Row) (y : Coordinate Client L C → ℝ) : ℝ :=
  c.slice.normal r.val (y ∘ c.names)

def bound (r : c.Row) : ℝ := c.slice.bound r.val

omit [DecidableEq Client] [Fintype L] [Fintype C] in
private theorem cast_eval (c' : FrozenChart Client L C) (e : c = c') (r : c.Row) :
    c.bound r = c'.bound (Equiv.cast (congrArg FrozenChart.Row e) r) ∧
    ∀ y, c.normal r y = c'.normal (Equiv.cast (congrArg FrozenChart.Row e) r) y := by
  subst c'
  exact ⟨rfl,fun _ => rfl⟩

end FrozenChart

/-- The correspondence of the local author labels preserves their exact
bounds and their normal on the declared physical coordinates. -/
theorem freeze_local (height : ℕ) (m : ModulePlacement Client L C Alpha) (hm : m ∈ ms)
    (hh : m.2.height = height) (agreement : ∀ n ∈ ms, n.2.height ≤ height → load n = load' n) :
    ∃ equiv :
      (FrozenChart.Row (chartAt fallback ms time slope probes load height m)) ≃
        (FrozenChart.Row (chartAt fallback ms time slope probes load' height m)),
      ∀ r, (chartAt fallback ms time slope probes load height m).bound r =
          (chartAt fallback ms time slope probes load' height m).bound (equiv r) ∧
        physicalNormal fallback ms time slope probes load hm hh r.val =
          physicalNormal fallback ms time slope probes load' hm hh (equiv r).val := by
  let c := chartAt fallback ms time slope probes load height m
  let c' := chartAt fallback ms time slope probes load' height m
  have e : c = c' := chartAt_eq fallback ms time slope probes load load' height m hm hh agreement
  let equiv : c.Row ≃ c'.Row := Equiv.cast (congrArg FrozenChart.Row e)
  refine ⟨equiv,fun r => ?_⟩
  have recast := FrozenChart.cast_eval c c' e r
  refine ⟨recast.1, LinearMap.ext fun y => ?_⟩
  let full := Coordinate.extend (declaredIn (entries ms)) y
  have eq₁ : full ∘ coordinateNames fallback ms time slope probes load height m =
      y ∘ declaredNames fallback ms time slope probes load hm hh :=
    funext fun j => Coordinate.extend_at (declaredIn (entries ms)) y
      (declaredNames fallback ms time slope probes load hm hh j)
  have eq₂ : full ∘ coordinateNames fallback ms time slope probes load' height m =
      y ∘ declaredNames fallback ms time slope probes load' hm hh :=
    funext fun j => Coordinate.extend_at (declaredIn (entries ms)) y
      (declaredNames fallback ms time slope probes load' hm hh j)
  change (nativeSlice fallback ms time slope probes load height m).normal r.val
      (y ∘ declaredNames fallback ms time slope probes load hm hh) =
    (nativeSlice fallback ms time slope probes load' height m).normal (equiv r).val
      (y ∘ declaredNames fallback ms time slope probes load' hm hh)
  rw [← eq₁, ← eq₂]
  exact recast.2 full

end HirschJournal.Scheduler.Layout
