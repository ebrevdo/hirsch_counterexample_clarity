import HirschJournal.PhysicalExperiment

/-!
# Good depths for a fixed physical root (Appendix A.5)

The same inspection radius and the same bound on the number of words
work for all term widths. At a good depth the two keys and all the paths
used by the final test occur in a single realized neighborhood.
-/

noncomputable section
open Classical

namespace HirschJournal.NativeStates.TermLegs

open HirschJournal.Marking Board HirschJournal.FiniteNames

variable {n L slots h : ℕ} {w : Block n L} (B : Boundaries w) (S : GateSettings h)
  (last : Fin h) (E : ℕ) (a : Node n) (fit : B.panel.Fits a.term) (full : Bool → Node n → Bool)

/-- The graph and root inspected at this particular term. -/
abbrev source := actualBoard B.panel a.term fit full slots

abbrev sourceRoot : Vertices a.term := ⟨.real a,root_mem_pool _⟩

local notation "ρ" => inspectionRadius S L last E
local notation "κ" => inspectionSize S L slots last E
local notation "Γ" => source (slots:=slots) B a fit full
local notation "u₀" => sourceRoot a
local notation "Lbound" => actual_layers (slots:=slots) B a.term fit full

def GoodAt (d : Fin (4*κ)) := (Γ).Stable u₀ ρ κ (d.val+1)

theorem goodAt_card : 3*κ ≤ (Finset.univ.filter (GoodAt (slots:=slots) B S last E a fit full)).card := by
  have bound := inspection_cap (step:=(Γ).testSlot) (root:=u₀) (radius:=ρ)
  have many := good_depth_count (step:=(Γ).testSlot) (root:=u₀) (radius:=ρ) ((Γ).boardLabel κ) κ bound
  have eq : (Finset.univ.filter (GoodAt (slots:=slots) B S last E a fit full)).map Fin.valEmbedding =
      (Finset.range (4*κ)).filter (fun i => GoodDepth (step:=(Γ).testSlot) (root:=u₀) (radius:=ρ)
        ((Γ).boardLabel κ) (1+i)) := by
    ext i; simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_range]
    constructor
    · rintro ⟨t,gt,rfl⟩
      refine ⟨t.isLt,?_⟩
      change (Γ).Stable u₀ ρ κ (1+t.val)
      rw [Nat.add_comm 1]; exact gt
    · rintro ⟨ok,gd⟩
      exact ⟨⟨i,ok⟩,by simpa only [GoodAt,Nat.add_comm 1] using gd,rfl⟩
  rwa [←eq,Finset.card_map] at many

/-- The table chosen from a single good depth, independent of all rank
and structural coin draws. -/
abbrev goodTable (d : Fin (4*κ)) (good : GoodAt (slots:=slots) B S last E a fit full d) :=
  (Γ).interpretation u₀ ρ κ Lbound d good (inspection_cap (step:=(Γ).testSlot) (root:=u₀) (radius:=ρ))

abbrev sourceName (d : Fin (4*κ)) := (Γ).tag κ Lbound d

theorem good_observes (d : Fin (4*κ)) (good : GoodAt (slots:=slots) B S last E a fit full d) :
    (Γ).Realizes (sourceName (slots:=slots) B S last E a fit full d) u₀ (1+L*(E+3)+(1+S.room (sites:=L) last.val))
      (goodTable (slots:=slots) B S last E a fit full d good) :=
  (Γ).realizes_good u₀ ρ κ Lbound d good
    (inspection_cap (step:=(Γ).testSlot) (root:=u₀) (radius:=ρ)) (actual_keys B a.term fit full) le_rfl

theorem good_keys (d : Fin (4*κ)) (good : GoodAt (slots:=slots) B S last E a fit full d) (mid : Boundaries.micro w a.layer) :
    let T := goodTable (slots:=slots) B S last E a fit full d good
    let name := sourceName (slots:=slots) B S last E a fit full d
    T.board.interior (name u₀) ∧ ∀ dir, T.board.basic (name u₀) dir = some (name (physicalKey (w:=w) a dir)) := by
  intro T name
  constructor
  · change tableLayer (name u₀) % 3 = 1
    rw [tag_layer Γ Lbound d]
    exact (B.level_interior (fit.root)).mp mid
  · intro dir
    have slot := good_observes (slots:=slots) B S last E a fit full d good _ (.here _ _) (.inl dir)
    change T.board.basic (name u₀) dir = ((Γ).basic u₀ dir).map name at slot
    rw [slot,physicalKey_basic B a fit mid full dir]; rfl

end HirschJournal.NativeStates.TermLegs
