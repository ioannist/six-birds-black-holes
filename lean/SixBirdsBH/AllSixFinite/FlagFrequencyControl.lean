import SixBirdsBH.AllSixFinite.LateAccessC5

/-! The flag-frequency comparison on the literal five-qubit P₄ source. -/
noncomputable section
open scoped Matrix Kronecker ComplexOrder
namespace SixBirdsBH.AllSixFinite
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.P3FlaggedPortOptimum

/-- Fixing the whole pre-test ABC state and the actual two flag frequencies
allows a positive branch decomposition with unit BC Bell overlap. -/
theorem c5_unflagged_frequency_control :
    let σ := (lateABC refFormation (quantumPurifiedState 4)).matrix
    ∃ Y N : CMatrix ABC ABC, Y.PosSemidef ∧ N.PosSemidef ∧ Y+N = σ ∧
      Matrix.trace Y = Matrix.trace (P*σ*P) ∧ Matrix.trace N = Matrix.trace (Q*σ*Q) ∧
      Matrix.trace (R false*(Y+N)) = 1 := by
  intro σ
  let Y := (1/4:ℂ) • σ
  let N := (3/4:ℂ) • σ
  have hσ : σ = (1/2:ℂ) • R false := c5_late_abc_all_preparations.2.2.2
  have ht : Matrix.trace σ = 1 := (lateABC refFormation (quantumPurifiedState 4)).trace_one
  have hpos : σ.PosSemidef := (lateABC refFormation (quantumPurifiedState 4)).positive
  have hsum : Y+N = σ := by
    change (1/4:ℂ) • σ+(3/4:ℂ) • σ = σ
    rw [← add_smul,show (1/4:ℂ)+3/4 = 1 by norm_num,one_smul]
  have hP : Matrix.trace P = 2 := by
    rw [P, Matrix.trace_kronecker,(bellDensity Qubit).trace_one]
    norm_num [Qubit]
  have hPσ : Matrix.trace (P*σ*P) = 1/4 := by
    rw [hσ,Matrix.mul_smul,Matrix.smul_mul,P_R_P,smul_smul,Matrix.trace_smul,hP]
    norm_num
  have hP_sq : P*P=P := by
    have H : (1-P)*(1-P) = 1-P := Q_square
    calc P*P = (1-P)*(1-P)-1+P+P := by noncomm_ring
         _ = P := by rw [H]; abel
  have hPσ' : Matrix.trace (P*σ) = 1/4 := by
    rw [← hPσ,Matrix.trace_mul_cycle,hP_sq]
  have hQσ : Matrix.trace (Q*σ*Q) = 3/4 := by
    rw [Matrix.trace_mul_cycle,Q_square,Q,Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,ht,hPσ']
    norm_num
  refine ⟨Y,N,hpos.smul (by norm_num [Complex.le_def]),hpos.smul (by norm_num [Complex.le_def]),hsum,?_,?_,?_⟩
  · rw [show Matrix.trace Y = (1/4:ℂ)*Matrix.trace σ by simp [Y], ht,mul_one,hPσ]
  · rw [show Matrix.trace N = (3/4:ℂ)*Matrix.trace σ by simp [N], ht,mul_one,hQσ]
  · rw [hsum,hσ,Matrix.mul_smul,R_square,← hσ,ht]

#print axioms c5_unflagged_frequency_control
end SixBirdsBH.AllSixFinite
