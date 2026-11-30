import HirschJournal.PacketCost
import HirschJournal.RepresentedRows
import HirschJournal.ActualMinima

/-!
# Paying the full resource cost from a projected packet (§3)

The scheduler reads exactly the represented clients. On a compact outer
passage one common value fills the omitted clients. Supported row slacks
are unchanged, and all unrepresented rows are strict. The retained set can
vary from one outer piece to the next.
-/

noncomputable section

open Set AffineMap

namespace HirschJournal

namespace FixedPolygon.Packet

variable {I Y : Type} [Fintype I] [Fintype Y] (packet : Packet I Y)

/-- A packet reading is continuous, including at changes of the minimizing class. -/
theorem continuous_read (target : Target) (Q j : ℕ) (ε : ℝ) :
    Continuous (fun p => target.read Q j (packet.minima p) (fun i => packet.minimum (.inl i) p) ε) := by
  have h (k) := packet.continuous_minimum k
  cases target <;> simp only [Target.read,Target.lower,Target.displacement,Target.sign,
    Target.value,Minima.horizontal,Minima.vertical,minima,tangent] <;> fun_prop (disch := positivity)

/-- The time and client readings in a resource window of the polygon. -/
def resourceReading (Q j : ℕ) (ε : ℝ) (v : Point Y) : Point I :=
  Target.resource.read Q j (packet.minima v) (fun i => packet.minimum (.inl i) v) ε

end FixedPolygon.Packet

namespace Represented

variable {I J : Type} [Fintype I] [Fintype J]

/-- Embed a resource reading by filling missing coordinates with zero. -/
def pad (e : J ↪ I) : Point J →ₗ[ℝ] Point I where
  toFun p := (p.1,Coordinate.extend e p.2)
  map_add' _ _ := Prod.ext rfl (map_add ..)
  map_smul' _ _ := Prod.ext rfl (map_smul ..)

/-- The coordinates of an extended reading agree exactly with the projected
ones, even after the common raise of the omitted coordinates. -/
theorem restrict_pad {Γ : Type} {h : ℕ} (s : System Γ h) {J : Type} [Fintype J]
    (e : J ↪ s.Coord) (a : ℝ) (p : Point J) :
    let q := s.raise (range e) a (pad e p)
    (q.1,q.2 ∘ e) = p := by
  apply Prod.ext
  · exact add_zero _
  · funext i
    change Coordinate.extend e p.2 (e i) + a*s.omitted (range e) (e i) = p.2 i
    simp [System.omitted]

end Represented

namespace System

variable {allowance : ℕ}

open FixedPolygon

variable {Γ Δ : Type} {h d : ℕ}

/-- §3, resource window. The hypotheses on the retained clients are stated
on the actual projected rows. The resulting lower bound comes from the full
resource system and its original requests. -/
theorem charge_represented_resource {outer : System Γ h} {inner : System Δ d}
    {J : Type} [Fintype J] (e : J ↪ inner.Coord) (packet : Packet J outer.Coord)
    {Q j n D : ℕ} (start : 0 < j) (stop : j ≤ 3*Q) {ε : ℝ} (eps : 0 < ε)
    (norm : ∀ r, (inner.rows r).totalWeight = 1)
    (small : ∀ r, |4*ε*(inner.rows r).bound.linear 1| ≤ 1/8)
    {ep : Fin n → Episode} (hard : inner.Hard ep D allowance) (sep : Episode.Separated ep)
    {p : Passage} (path : outer.Path p allowance)
    (installed : ∀ r (sup : (inner.rows r).SupportedOn (range e)) c, ∃ k, outer.rows k =
      packet.row .resource start stop ε ((inner.rows r).onRepresented e sup) (small r) c)
    (clientCert : ∀ t ∈ p.interval, ∃ (U : Set J) (_ : Fintype U), Viable inner.roots (e '' U) ∧
      Module.finrank ℝ (restrictedKernel (fun r : {r // (inner.rows r).SupportedOn (range e)} =>
        (inner.rows r.val).onRepresented e r.property) U (packet.resourceReading Q j ε (path.point t))) ≤ allowance)
    (ends : ((packet.resourceReading Q j ε (path.point p.left)).1 ≤ 0 ∧ 1 ≤ (packet.resourceReading Q j ε (path.point p.right)).1) ∨
      ((packet.resourceReading Q j ε (path.point p.right)).1 ≤ 0 ∧ 1 ≤ (packet.resourceReading Q j ε (path.point p.left)).1)) :
    n*D ≤ p.breakCount path.breaks := by
  classical
  let read := packet.resourceReading Q j ε
  let I := range e
  let zero (v) := Represented.pad e (read v)
  have cont : ContinuousOn (zero ∘ path.point) p.interval := by
    apply (Represented.pad e).continuous_of_finiteDimensional.comp_continuousOn
    exact (packet.continuous_read .resource Q j ε).comp_continuousOn path.continuous
  obtain ⟨a,strictRaise⟩ := inner.exists_strict_raise I p (zero ∘ path.point) cont
  let full (v) := inner.raise I a (zero v)
  have keep (v) : ((full v).1,(full v).2 ∘ e) = read v := Represented.restrict_pad inner e a _
  have time (v) : (full v).1 = (read v).1 := congrArg Prod.fst (keep v)
  let expansions (r : inner.Row) : Set (Point outer.Coord →ᵃ[ℝ] ℝ) :=
    if supported : (inner.rows r).SupportedOn I then
      range (fun c => EntryList.rowSlack (packet.row .resource start stop ε
        ((inner.rows r).onRepresented e supported) (small r) c)) else ∅
  have least (v) (r : inner.Row) (sup : (inner.rows r).SupportedOn I) :
      IsLeast ((fun f : Point outer.Coord →ᵃ[ℝ] ℝ => f v) '' expansions r) (ε*(inner.rows r).slack (full v)) := by
    have right := (inner.rows r).onRepresented_slack e sup (full v)
    rw [keep] at right
    rw [← right,show expansions r = _ from dite_eq_left sup,← range_comp']
    exact packet.scaled_reading_is_least .resource start stop eps _ (((inner.rows r).onRepresented_weight e sup).trans
      (norm r)) (small r) v
  have feasible (t) (ht : t ∈ p.interval) : Feasible inner.rows (full (path.point t)) := by
    intro r
    by_cases sup : (inner.rows r).SupportedOn I
    · obtain ⟨f,hf,eq⟩ := (least (path.point t) r sup).1
      rw [show expansions r = _ from dite_eq_left sup] at hf
      obtain ⟨c,rfl⟩ := hf
      obtain ⟨k,installedRow⟩ := installed r sup c
      obtain ⟨_,_,rows,_,_⟩ := path.qualifying t ht
      have bound := rows k
      rw [installedRow] at bound
      exact nonneg_of_mul_nonneg_right (eq ▸ bound) eps
    · exact (strictRaise t ht r sup).le
  apply charge_reading hard sep path full (by simpa only [time] using ends)
  intro sub inside free
  obtain ⟨f,agrees⟩ := path.affine sub inside free
  have included := Icc_subset_Icc inside.1 inside.2
  have l : sub.left ∈ sub.interval := ⟨le_rfl,sub.left_lt_right.le⟩
  have r : sub.right ∈ sub.interval := ⟨sub.left_lt_right.le,le_rfl⟩
  let m := lineMap sub.left sub.right (1/2 : ℝ)
  have hm : m ∈ sub.interval := by
    rw [Passage.interval,← segment_eq_Icc sub.left_lt_right.le]
    exact lineMap_mem_segment ℝ _ _ (by constructor <;> norm_num)
  let v := path.point m
  have mid : lineMap (path.point sub.left) (path.point sub.right) (1/2 : ℝ) = v := by
    rw [agrees l,agrees r,← f.apply_lineMap]
    exact (agrees hm).symm
  obtain ⟨U,instU,viable,dim⟩ := clientCert m (included hm)
  let _ := instU
  have kernel := kernel_on_represented e inner.rows U (full v)
  rw [keep] at kernel
  have cert : CertifiesAt allowance inner.roots inner.rows (e '' U) (full v) :=
    ⟨feasible m (included hm),viable,kernel.trans dim⟩
  rw [segment_eq_image_lineMap]
  rintro _ ⟨b,hb,rfl⟩
  refine ⟨e '' U,inferInstance,certifies_chord (e '' U) full (feasible _ (included l)) (feasible _ (included r))
    eps expansions ?_ ?_ (mid.symm ▸ cert) hb⟩
  · intro row f hf
    by_cases sup : (inner.rows row).SupportedOn I
    · exact ⟨(least _ row sup).2 (mem_image_of_mem _ hf),(least _ row sup).2 (mem_image_of_mem _ hf)⟩
    · simp [expansions,sup] at hf
  · intro row active
    rw [mid] at active ⊢
    have sup : (inner.rows row).SupportedOn I := fun i hi => by
      obtain ⟨c,_,eq⟩ := active.1 i hi
      exact ⟨c,eq⟩
    obtain ⟨f,hf,eq⟩ := (least v row sup).1
    exact ⟨f,hf,by simpa only [active.2,mul_zero] using eq⟩

end System
end HirschJournal
