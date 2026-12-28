import SixBirdsBH.Closure.Smoothness.JTSchedule
import SixBirdsBH.Closure.Smoothness.JTLoaderDrive

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.JTCollector
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open ProtectedChartReturn HeldDiary
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

namespace FinitePlan

/-- K=k+2 is the *control* cutoff, the active block has L=2^k−1.
Its actual oscillator ladder therefore contains the control block. -/
theorem ladder (k : ℕ) (hk : 3 ≤ k) :
    k+2 ≤ 2^k-1 ∧ (k:ℝ) ≤ ((2^k-1:ℕ)+1:ℝ)^4 := by
  have hh : k+3 ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k h ih => rw [pow_succ]; omega
  have hl : (k:ℝ) ≤ ((2^k-1:ℕ)+1:ℝ) := by exact_mod_cast (show k ≤ 2^k-1+1 by omega)
  exact ⟨by omega,hl.trans (le_self_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (2^k-1)]) (by decide))⟩

/-- Total high-number leakage on the preexisting purification.
All other reference indices are already inside the vector norm. -/
theorem initial {k : ℕ} (hk : 3 ≤ k) (B : ℝ) :
    2 * Real.sqrt B / (((2^k-1:ℕ)+1:ℝ)^4) ≤ 2 * Real.sqrt B / k :=
  div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < k by omega))
    (ladder k hk).2

def loader (A gp gg M D : ℝ) (q : ℕ) (r : ℝ) (hr : |r| < 1) : Row :=
  ⟨0,A*gp*M^(1/16:ℝ)+16*A^2*gg*M^(1/8:ℝ),D,q,r,hr⟩

theorem finite_width (A gp gg M D : ℝ) (q k : ℕ) (r : ℝ) (hr : |r| < 1) :
    (A*gp*M^(1/16:ℝ)+16*A^2*gg*M^(1/8:ℝ))/k + D*((k:ℝ)^q*|r|^k) ≤
      (loader A gp gg M D q r hr).cost k :=
  add_le_add (div_le_div_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg k))
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

/-- The current and positive square terms can share a single
nonzero pump strength. The amplitude grows rather than disappearing. -/
theorem pump (a b c : ℝ) (k : ℕ) (hk : 3 ≤ k) :
    let v := 1/(k:ℝ)
    let w := 2*|c| *v^2
    0 < v ∧ v*(k:ℝ) = 1 ∧ v^2*c ≤ w/2 ∧
    a*v + b*w ≤ (|a|+2*|b| *|c|)/k := by
  have hu : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have ht : 0 < (k:ℝ) := by linarith
  intro v w
  have hv : 0 < v := by unfold v; positivity
  have hl : v ≤ 1 := (div_le_iff₀ ht).mpr (by linarith)
  refine ⟨hv,one_div_mul_cancel ht.ne',?_,?_⟩
  · unfold w
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self c) (sq_nonneg v)]
  · have hh : 0 ≤ w := by unfold w; positivity
    calc
      _ ≤ |a| *v + |b| *w := add_le_add
        (mul_le_mul_of_nonneg_right (le_abs_self _) hv.le)
        (mul_le_mul_of_nonneg_right (le_abs_self _) hh)
      _ ≤ |a| *v + |b| *(2*|c| *v) := add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by nlinarith : v^2 ≤ v) (by positivity)) (abs_nonneg _))
      _ = _ := by unfold v; ring

/-- The same sum, on the full CQ instrument, pays the *unnormalized*
record distance. Unlike a selected memory test, this returns all branches. -/
theorem branches {C O A : Type} [Fintype C] [Fintype O] [DecidableEq O] [NormedAddCommGroup A]
    {P : Rules} {s : ℕ → ℕ} {X Y : A → ℝ} (hd : 0 < d) (hs : Fits P s n d)
    (z : Trial H P s n X Y) (π : CQ C O → A) (hπ : ∀ T, probes T → ‖π T‖ ≤ 1)
    (U V : CQ C O) (hx : ∀ T, probes T → X (π T) = prob U T)
    (hy : ∀ T, probes T → Y (π T) = prob V T) :
    halfDistance U V ≤ d/2 :=
  by
    refine dual U V _ (fun T hT => ?_)
    rw [← hx T hT,← hy T hT]
    exact trial hd hs z _ (hπ T hT)
end FinitePlan

#print axioms FinitePlan.ladder
#print axioms FinitePlan.initial
#print axioms FinitePlan.loader
#print axioms FinitePlan.finite_width
#print axioms FinitePlan.pump
#print axioms FinitePlan.branches
end SixBirdsBH.Closure.Smoothness.JTCollector
