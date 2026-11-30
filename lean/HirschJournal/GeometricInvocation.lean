import HirschJournal.GroupedRaises
import HirschJournal.StageConstruction

/-!
# From a scheduler on physical probes to one recursive invocation (§§3–6)

The scheduler has two geometric obligations: service at its slice vertices
for small positive raises, and a pair gap at ordinary feasible points.
These conditions and its actual finite row and support counts build the
single invocation used by the stage recursion. The grouped generic raises,
polygon tolerances, and physical overlap list are constructed here.
-/

noncomputable section

open Set

namespace HirschJournal.Driver.Data

variable {Γ Δ : Type} {h d : ℕ} {scheduler clock : System Γ h} {resource : System Δ d}
variable {C I J : Type} [Fintype I] (seed : Data scheduler clock resource C I J)

theorem raised_slack (ρ : C × I → ℝ) (i : I) (k : seed.Class i) (c : C) (p : Point scheduler.Coord) :
    ((seed.raiseBy ρ).red i k c).slack p = (seed.red i k c).slack p - ρ (c,i) := by
  change (seed.red i k c).normal p.2-((seed.red i k c).bound p.1 + ρ (c,i)) =
    (seed.red i k c).normal p.2-(seed.red i k c).bound p.1-ρ (c,i)
  ring

end HirschJournal.Driver.Data

namespace HirschJournal.StageBudget

variable {allowance : ℕ}

open Driver.Data

variable {Γ Δ C I : Type} [Fintype Γ] [Fintype C] [Fintype I] [Nonempty I]
variable {h d P Q V htime extra signal ordinary : ℕ}
variable {scheduler clock : System Γ h} {resource : System Δ d}
variable (seed : Driver.Data scheduler clock.normalized resource.normalized C I (Fin P × Bool))

/-- §3. The normalized inputs, a scheduler with actual finite charges, and
its two geometric properties give precisely the recursive invocation of §6. -/
theorem invocation_of_scheduler {n N D : ℕ} {clockShape shape : Shape}
    (qpos : 0 < Q) (charge : DriverCharge seed V htime extra signal ordinary Q shape)
    (parents : Fin n → Episode) (separated : Episode.Separated parents) (capacity : n ≤ P)
    (probe : Fin n × C → ℚ) (distinct : Function.Injective probe)
    (inside : ∀ z : Fin n × C, (parents z.1).left < probe z ∧ probe z < (parents z.1).right)
    {old : Fin N → Episode} (full : Episode.Separated old) (clockHard : clock.Hard old D allowance)
    (resHard : resource.Hard old D allowance) (many : clock.MoreThan allowance)
    (enough : 2*Fintype.card (Σ i, seed.Class i) < Fintype.card C)
    {gap θ : ℝ} (gapPos : 0 < gap) (θpos : 0 < θ)
    (pair : ∀ p, Feasible scheduler.rows p → ∀ (k : Σ i, seed.Class i) (a b : C), a ≠ b →
      gap ≤ (seed.red k.1 k.2 a).slack p + (seed.red k.1 k.2 b).slack p)
    (vertices : ∀ ρ : C × I → ℝ, (∀ g, 0 < ρ g ∧ ρ g < θ) → ∀ i c,
      (seed.raiseBy ρ).ServesVertices (probe (i,c)) c)
    (ancestry : ∀ (ρ : C × I → ℝ) floors cap ε (pos : 0 < ε) cs rs,
      let driver := (seed.raiseBy ρ).setPolygon floors cap ε pos Q cs rs
      ∀ r, (driver.system.rowAncestry r).card ≤
        max (clockShape.support htime extra) (5 * shape.support htime extra) + 2*htime + 6*h + extra) :
    Nonempty (Invocation (P := P) (Q := Q) (V := V) (h := htime) (extra := extra)
      (signal := signal) (ordinary := ordinary) (fullCost := N*D) clock resource clockShape shape parents allowance) := by
  let limit := min θ (gap/8)
  have positive : 0 < limit := lt_min θpos (by positivity)
  let allowed : Set (C × I → ℝ) := ⋂ g, {v | 0 < v g ∧ v g < limit}
  have openBox : IsOpen allowed := isOpen_iInter_of_finite fun g =>
    (isOpen_lt continuous_const (continuous_apply g)).inter (isOpen_lt (continuous_apply g) continuous_const)
  have has : allowed.Nonempty := by
    refine ⟨fun _ => limit/2,mem_iInter.mpr (fun _ => ⟨half_pos positive,half_lt_self positive⟩)⟩
  obtain ⟨q,within,services⟩ := seed.choose_serving_raises probe Prod.snd allowed openBox has (fun ρ box g =>
    vertices ρ (fun i => ⟨(mem_iInter.mp box i).1,((mem_iInter.mp box i).2).trans_le (min_le_left ..)⟩) g.1 g.2)
  let ρ (g) : ℝ := q g
  let raised := seed.raiseBy ρ
  have pairRaised (p) (feasible : Feasible scheduler.rows p) (k : Σ i, seed.Class i) (a b : C) (ab : a ≠ b) :
      2*(gap/8) < (raised.red k.1 k.2 a).slack p + (raised.red k.1 k.2 b).slack p := by
    have small (g) : ρ g < gap/8 := ((mem_iInter.mp within g).2).trans_le (min_le_right ..)
    dsimp only [raised]
    rw [seed.raised_slack,seed.raised_slack]
    linarith [small (a,k.1),small (b,k.1),pair p feasible k a b ab]
  obtain ⟨floors,cap,ε,pos,cs,rs,children,apart,extracts⟩ :=
    raised.extracting_polygon qpos parents separated capacity probe distinct inside ρ
      (fun i c => services (i,c)) (show 0 < gap/8 by positivity) pairRaised enough full full
      (clock.normalized_hard clockHard) (resource.normalized_hard resHard) many
      clock.normalized_weights resource.normalized_weights (fun i => ⟨.inr i,rfl⟩) (fun i => ⟨.inr i,rfl⟩)
  let driver := raised.setPolygon floors cap ε pos Q cs rs
  have budget : DriverCharge driver V htime extra signal ordinary Q shape :=
    ⟨charge.schedulerUnique,rfl,charge.colors,charge.coordinates,charge.schedulerRows,charge.localClasses,
      charge.allClasses,charge.used⟩
  exact ⟨{
    Color := C
    Client := I
    scheduler := scheduler
    driver := driver
    charge := budget
    ancestry := ancestry ρ floors cap ε pos cs rs
    m := Fintype.card (Fin n × C)*2
    children := children
    separated := apart
    growth := by rw [Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc,Nat.mul_comm (Fintype.card C) 2]
    extracts := extracts }⟩

end HirschJournal.StageBudget
