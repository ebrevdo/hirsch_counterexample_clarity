import HirschJournal.BaseStage
import HirschJournal.UniformBudget
import HirschJournal.Crossings

/-!
# Bottom-up row budgets for the stage tree (§6)

There are three subcalls in an application. The clock and resource each use
a full preceding-stage system, while only one system occupies the physical
chain. The resource call alone increases the signature.
-/

noncomputable section

namespace HirschJournal.StageBudget

open SupportCount

structure Signature where
  height : ℕ
  alphabet : ℕ

def Signature.advance (sig : Signature) (h V : ℕ) : Signature :=
  ⟨h + 2 * sig.height, V + 4 * V * sig.alphabet⟩

def Signature.Within (sig : Signature) (h V a : ℕ) : Prop :=
  sig.height + h ≤ 2^a * h ∧ 1 ≤ sig.alphabet ∧ sig.alphabet ≤ (5*V)^a

theorem Signature.initial_within (h V : ℕ) : (Signature.mk 0 1).Within h V 0 := by
  simp [Within]

theorem Signature.Within.weaken {sig : Signature} {h V a b : ℕ} (hV : 1 ≤ V)
    (fit : sig.Within h V a) (more : a ≤ b) : sig.Within h V b := by
  rcases fit with ⟨hh, hpos, hg⟩
  exact ⟨hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) more)), hpos,
    hg.trans (Nat.pow_le_pow_right (by omega) more)⟩

theorem Signature.Within.advance {sig : Signature} {h V a : ℕ} (hV : 1 ≤ V)
    (fit : sig.Within h V a) : (sig.advance h V).Within h V (a + 1) := by
  rcases fit with ⟨hh, hpos, hg⟩
  constructor
  · calc
      (sig.advance h V).height + h = 2 * (sig.height + h) := by simp [Signature.advance]; ring
      _ ≤ 2 * (2^a*h) := Nat.mul_le_mul_left _ hh
      _ = _ := by rw [pow_succ']; ring
  · constructor
    · change 1 ≤ V + 4*V*sig.alphabet
      exact hV.trans (Nat.le_add_right ..)
    · calc
        (sig.advance h V).alphabet = V + 4*V*sig.alphabet := rfl
        _ ≤ V*sig.alphabet + 4*V*sig.alphabet :=
          Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left V hpos) _
        _ = 5*V*sig.alphabet := by ring
        _ ≤ 5*V*(5*V)^a := Nat.mul_le_mul_left _ hg
        _ = _ := by rw [pow_succ']

/-- All three input shapes are shared types. Recurring row counts charge only
one copy of the physical child. Full-input use is counted by the polygon
window labels of the parent. -/
inductive Shape
  | base (signature : Signature)
  | application (signature : Signature) (clock resource physical : Shape)

def Shape.split (h V : ℕ) (sig : Signature) (clock resource : Shape) : ℕ → Shape
  | 0 => clock
  | length + 1 => .application sig clock resource (split h V sig clock resource length)

def stage (R h V : ℕ) : ℕ → Signature → Shape
  | 0, sig => .base sig
  | k + 1, sig => Shape.split h V sig (stage R h V k sig) (stage R h V k (sig.advance h V)) R

/-- Every subtree has at most the budgeted number of applications on a
branch, and every base request signature is within the common cap. -/
inductive Shape.Fits (h V t : ℕ) : ℕ → Shape → Prop
  | base {fuel sig} (fit : sig.Within h V t) : Fits h V t fuel (.base sig)
  | app {fuel sig a b c} (fit : sig.Within h V t)
      (clk : Fits h V t fuel a) (res : Fits h V t fuel b) (phys : Fits h V t fuel c) :
      Fits h V t (fuel + 1) (.application sig a b c)

theorem Shape.Fits.more {h V t fuel n : ℕ} {shape : Shape} (fit : shape.Fits h V t fuel)
    (extra : fuel ≤ n) : shape.Fits h V t n := by
  induction fit generalizing n with
  | base fit => exact .base fit
  | @app fuel sig a b c fit clk res phys ihc ihr ihp =>
    cases n with
    | zero => omega
    | succ n =>
      have hb : fuel ≤ n := by omega
      exact .app fit (ihc hb) (ihr hb) (ihp hb)

theorem Shape.split_fits {h V t f : ℕ} {sig : Signature} {clock resource : Shape}
    (hs : sig.Within h V t) (hc : clock.Fits h V t f) (hr : resource.Fits h V t f)
    (n : ℕ) : (Shape.split h V sig clock resource n).Fits h V t (f + n) := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    exact .app hs (hc.more (Nat.le_add_right ..)) (hr.more (Nat.le_add_right ..)) ih

/-- The actual stage arrangement needs at most R applications per stage on
a branch. A resource signature increment can spend one such application. -/
theorem stage_fits {h V R t : ℕ} (hV : 1 ≤ V) (hR : 0 < R) :
    ∀ k a sig, a + k*R ≤ t → sig.Within h V a → (stage R h V k sig).Fits h V t (k*R) := by
  intro k
  induction k with
  | zero =>
    intro a sig room fit
    exact .base (fit.weaken hV (by omega))
  | succ k ih =>
    intro a sig room fit
    have step : a + k*R + R ≤ t := by simpa [Nat.succ_mul, Nat.add_assoc] using room
    have hc := ih a sig (by omega) fit
    have hr := ih (a + 1) (sig.advance h V) (by omega) (fit.advance hV)
    simpa only [stage, Nat.succ_mul] using Shape.split_fits (fit.weaken hV (by omega)) hc hr R

def Signature.depthCap (h t : ℕ) : ℕ := (2^t - 1)*h

theorem Signature.Within.height_le {sig : Signature} {h V t : ℕ} (fit : sig.Within h V t) :
    sig.height ≤ Signature.depthCap h t := by
  have hcap : Signature.depthCap h t + h = 2^t * h := by
    unfold Signature.depthCap
    calc
      _ = ((2^t-1)+1)*h := by rw [Nat.add_mul, Nat.one_mul]
      _ = _ := by rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
  exact Nat.le_of_add_le_add_right (fit.1.trans_eq hcap.symm)

def Shape.coords (V : ℕ) : Shape → ℕ
  | .base sig => 3 * (sig.alphabet + 1)^sig.height
  | .application _ clk res phys =>
    let B := 4*V*(coords V res) + 1
    coords V phys + 2*B*coords V clk + 4*V*B*coords V res

def Shape.support (h overhead : ℕ) : Shape → ℕ
  | .base sig => sig.height + 1
  | .application sig clk res phys =>
    max (support h overhead phys) (max (support h overhead clk) (5 * support h overhead res)) +
      2*h + 6*sig.height + overhead

def coordExponent (h t fuel : ℕ) : ℕ := 4^fuel * ((t+1)*Signature.depthCap h t + 2)
def supportEnvelope (h overhead t fuel : ℕ) : ℕ := 6^fuel * (2*h + 7*Signature.depthCap h t + overhead + 1)

/-- Coordinates stay polynomial in the initial tree size. The degree
depends only on the number of applications along a branch. -/
theorem Shape.Fits.coords_le {h V t fuel : ℕ} {shape : Shape} (hV : 1 ≤ V)
    (fit : shape.Fits h V t fuel) : shape.coords V ≤ (20*V) ^ coordExponent h t fuel := by
  induction fit with
  | @base fuel sig fs =>
    have e : (t+1)*Signature.depthCap h t + 1 ≤ coordExponent h t fuel := by
      unfold coordExponent
      have hfour : 1 ≤ 4^fuel := Nat.one_le_pow _ _ (by decide)
      have bigger := Nat.mul_le_mul_right ((t+1)*Signature.depthCap h t+2) hfour
      omega
    have align : sig.alphabet+1 ≤ (20*V)^(t+1) := by
      calc
        _ ≤ (5*V)^t+1 := Nat.add_le_add_right fs.2.2 _
        _ ≤ (20*V)^t+1 := Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) _) _
        _ ≤ (20*V)*(20*V)^t := by
          have one : 1 ≤ (20*V)^t := Nat.one_le_pow _ _ (by omega)
          calc
            _ ≤ 2*(20*V)^t := by omega
            _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by rw [pow_succ']
    unfold Shape.coords
    calc
      _ ≤ 3 * ((20*V)^(t+1))^sig.height := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left align _)
      _ ≤ (20*V)^1 * (20*V)^((t+1)*Signature.depthCap h t) := by
        rw [pow_one, ← pow_mul]
        exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_left _ fs.height_le))
      _ ≤ _ := by rw [← pow_add, Nat.add_comm 1]; exact Nat.pow_le_pow_right (by omega) e
  | @app fuel sig a b c fs ha hb hc ia ib ic =>
    have top : 1 ≤ (20*V)^coordExponent h t fuel := Nat.one_le_pow _ _ (by omega)
    have n := application_coordinates hV top ic ia ib
    have hs : 2 + coordExponent h t fuel*2 ≤ coordExponent h t (fuel+1) := by
      have big : 1 ≤ coordExponent h t fuel := by
        unfold coordExponent
        have hl := Nat.one_le_pow fuel 4 (by decide)
        have hpos := Nat.mul_le_mul_right ((t+1)*Signature.depthCap h t+2) hl
        omega
      have expand : coordExponent h t (fuel+1) = 4 * coordExponent h t fuel := by
        simp only [coordExponent, pow_succ', Nat.mul_assoc]
      omega
    apply n.trans
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) hs

/-- Support sizes stay affine in the grid logarithm. Local bounds enter
only the constant term, which leaves the leading coefficient independent
of the numerical state parameters. -/
theorem Shape.Fits.support_le {h V t fuel overhead : ℕ} {shape : Shape}
    (fit : shape.Fits h V t fuel) : shape.support h overhead ≤ supportEnvelope h overhead t fuel := by
  induction fit with
  | @base fuel sig fs =>
    have htwo : 1 ≤ 6^fuel := Nat.one_le_pow _ _ (by decide)
    have hs := Nat.mul_le_mul_right (2*h + 7*Signature.depthCap h t + overhead+1) htwo
    have hh := fs.height_le
    unfold Shape.support supportEnvelope
    omega
  | @app fuel sig a b c fs ha hb hc ia ib ic =>
    let S := supportEnvelope h overhead t fuel
    have hb : 2*h + 6*sig.height + overhead ≤ S := by
      have hs := Nat.mul_le_mul_right (2*h + 7*Signature.depthCap h t + overhead+1) (Nat.one_le_pow fuel 6 (by decide))
      have hh := fs.height_le
      change _ ≤ 6^fuel * _
      omega
    change max (c.support h overhead) (max (a.support h overhead) (5*b.support h overhead)) +
      2*h + 6*sig.height + overhead ≤ _
    have hI := max_le (ic.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 5)))
      (max_le (ia.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 5))) (Nat.mul_le_mul_left 5 ib))
    have he : supportEnvelope h overhead t (fuel+1) = 6*S := by
      simp [supportEnvelope, S, pow_succ', Nat.mul_assoc]
    rw [he]
    omega

/-- A physical chain uses its full children only as templates and pays
every installed driver exactly once. -/
theorem split_rows {F P Q U R : ℕ} (qpos : 1 ≤ Q)
    (rows : ℕ → ℕ) (base : rows 0 ≤ F)
    (add_driver : ∀ j, rows (j+1) ≤ rows j + (U*P + U*Q*F)) :
    rows R + P ≤ (1 + R*U*Q) * (F+P) := by
  have sum : ∀ j, rows j ≤ F + j*(U*P+U*Q*F) := by
    intro j
    induction j with
    | zero => simpa using base
    | succ j ih =>
      calc
        rows (j+1) ≤ rows j + (U*P + U*Q*F) := add_driver j
        _ ≤ (F + j*(U*P + U*Q*F)) + (U*P + U*Q*F) := Nat.add_le_add_right ih _
        _ = _ := by rw [Nat.succ_mul, Nat.add_assoc]
  calc
    rows R + P ≤ F + R*(U*P+U*Q*F) + P := Nat.add_le_add_right (sum R) _
    _ = (F+P) + R*U*P + R*U*Q*F := by ring
    _ ≤ (F+P) + R*U*Q*P + R*U*Q*F := by
      exact Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right P (by simpa using Nat.mul_le_mul_left (R*U) qpos)) _) _
    _ = _ := by ring

end HirschJournal.StageBudget
