import SixBirdsBH.Closure.Smoothness.GroupedBellRecords
import SixBirdsBH.Closure.Smoothness.ProtectedChartReturn

/-! A full-state comparison is applied before restricting to the named
record algebra. Contractive tests include all joint matrix units and
all subnormalized record blocks. -/
noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator
namespace SixBirdsBH.Closure.Smoothness.NormalRecordPrices
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open CompletedFlaggedBell ProtectedSlots ProtectedChartReturn ProtectedRecovery
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

variable {A : Type*} [Norm A] {C O : Type} [Fintype C] [Fintype O] [DecidableEq O]

abbrev CQ (C O : Type) := C → CMatrix O O

def prob (X T : CQ C O) := ∑ c, ((T c * X c).trace).re
def probes (T : CQ C O) := ∀ c, ‖T c‖ ≤ 1

def Price (μ ν : A → ℝ) (e : ℝ) := ∀ a, ‖a‖ ≤ 1 → μ a - ν a ≤ 2*e

theorem chain {μ ν ρ : A → ℝ} {a b : ℝ} (h : Price μ ν a) (g : Price ν ρ b) :
    Price μ ρ (a+b) := fun T ht => by linarith [h T ht,g T ht]

theorem dual (X Y : CQ C O) (e : ℝ)
    (h : ∀ T, probes T → prob X T - prob Y T ≤ 2*e) :
    halfDistance X Y ≤ e := by
  choose T hT he using fun c => traceNorm_attained (X c - Y c)
  have heq : ∑ c, traceNorm (X c - Y c) = prob X T - prob Y T := by
    simp only [← he,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re,
      Finset.sum_sub_distrib,prob]
  rw [halfDistance,heq]
  linarith [h T hT]

theorem restrict (μ ν : A → ℝ) (e : ℝ) (h : Price μ ν e)
    (π : CQ C O → A) (hπ : ∀ T, probes T → ‖π T‖ ≤ 1)
    (X Y : CQ C O) (hx : ∀ T, μ (π T) = prob X T) (hy : ∀ T, ν (π T) = prob Y T) :
    halfDistance X Y ≤ e := by
  refine dual X Y e fun T ht => ?_
  rw [← hx,← hy]
  exact h _ (hπ T ht)

variable {F R : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R] {n : ℕ}

def labels (x : R × Input F n) := (x.1,held x.2)

/-- The pullback computed from the actual row interchange in record_test. -/
def along (X : CQ C (R × Input F n)) (T : CQ C (R × Cut F n)) :=
  ∑ c, (((T c).submatrix labels labels * X c).trace).re

theorem along_eval (X : CQ C (R × Input F n)) (T : CQ C (R × Cut F n)) :
    let W := transfer R F n
    along X T = prob (fun c => W * X c * Wᴴ) T := by
  intro W
  refine Finset.sum_congr rfl fun c _ => ?_
  have he : (T c).submatrix labels labels = Wᴴ * T c * W := by
    rw [show W = _ from transfer_basis,basisEncoding_compression]
    rfl
  rw [he,← Matrix.mul_assoc (T c) (W * X c) Wᴴ,Matrix.trace_mul_comm (T c * (W * X c)) Wᴴ]
  simp only [Matrix.mul_assoc]

/-- (1508) on the *same* train. The transfer costs zero, so the state
at the end of the ready comparison is transported in the common chart.
No comparison with a different background is used. -/
theorem train (u : Input F n)
    (X : CQ C (R × Input F n)) (Y : CQ C (R × Cut F n))
    (μ ν₁ ν₂ ν₃ ν : A → ℝ) (d c row ready exportCost : ℝ)
    (hexp : Price μ ν₃ exportCost) (hready : Price ν₃ ν₂ (c*ready))
    (hrow : Price ν₂ ν₁ (c*row)) (hload : Price ν₁ ν d)
    (π : CQ C (R × Cut F n) → A) (hπ : ∀ T, probes T → ‖π T‖ ≤ 1)
    (hreal : ∀ T, μ (π T) = prob Y T) (htransport : ∀ T, ν (π T) = along X T) :
    let W := transfer R F n
    (∀ j, recover held u (W * X j * Wᴴ) = X j) ∧
    halfDistance (fun j => recover held u (Y j)) X ≤ d + c*row + c*ready + exportCost := by
  have ht := chain hexp (chain hready (chain hrow hload))
  have hi := restrict μ ν _ ht π hπ Y (fun j => transfer R F n * X j * (transfer R F n)ᴴ)
    hreal (fun T => (htransport T).trans (along_eval X T))
  have hm := manufactured u X Y
  refine ⟨hm.1,hm.2.trans ?_⟩
  apply hi.trans_eq
  ring

/-- Exhaustion in the normal representation, with an arbitrary
truncation slack. This takes the limit before using the physical error. -/
theorem exhaustive (actual price : ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ D : ℝ, actual ≤ D + δ ∧ D ≤ price + δ) :
    actual ≤ price := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨D,h₁,h₂⟩ := h (ε/2) (by linarith)
  linarith

#print axioms chain
#print axioms dual
#print axioms restrict
#print axioms along_eval
#print axioms train
#print axioms exhaustive
end SixBirdsBH.Closure.Smoothness.NormalRecordPrices
