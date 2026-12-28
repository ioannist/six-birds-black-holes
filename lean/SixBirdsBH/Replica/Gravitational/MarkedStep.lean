import SixBirdsBH.Replica.Gravitational.MarkedTape

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
open RecordKernel
variable (E : ListOf D) (B : Coupling D) (g Ω δ T : ℝ)
  (W : Writer H) (f : C(H,ℝ))

def trialHead (m k : ℕ) (z : H) (i : Fin D) :=
  readAt E B g Ω δ i (inspect T δ W f m k z)

omit [CompactSpace H] in
theorem trial_start (k : ℕ) (z : H) (i : Fin D) :
    trialHead E B g Ω δ T W f 0 k z i = if k = 0 then f z else 0 := by
  rw [trialHead,empty,inspect]

theorem depart (i : Fin D) (b : Tape (m+1) → ℝ) :
    readAt E B g Ω δ i b =
      Real.exp (-δ*bohrSimpleRate E B g Ω i) *
        readAt E B g Ω δ i (fun r : Tape m => b (Fin.cons none r)) +
      emissionTickFactor δ (bohrSimpleRate E B g Ω i) *
        ∑ j, bohrSimpleTransitionRate E B g Ω i j *
          readAt E B g Ω δ j (fun r : Tape m => b (Fin.cons (some (E i-E j)) r)) := by
  rw [peel]
  simp only [bohrTickPopulation,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [show entry E i i = none by simp [entry],Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases he : j = i
  · subst j
    simp [bohrSimpleTransitionRate,emissionBath]
  · rw [entry,if_neg he,mul_assoc]

omit [CompactSpace H] in
theorem trial_zero (m : ℕ) (z : H) (i : Fin D) :
    trialHead E B g Ω δ T W f m 0 z i =
      Real.exp (-(m*δ)*bohrSimpleRate E B g Ω i) * f z := by
  induction m with
  | zero => simp [trial_start]
  | succ m ih =>
    have hz (j : Fin D) :
        readAt E B g Ω δ j (fun r : Tape m =>
          inspect T δ W f (m+1) 0 z (Fin.cons (some (E i-E j)) r)) = 0 := by
      simp [readAt,bohrPathRecordExpectation,inspect]
    rw [trialHead,depart]
    simp only [vacuum,hz,mul_zero,Finset.sum_const_zero,add_zero]
    unfold trialHead at ih
    rw [ih,← mul_assoc,← Real.exp_add,Nat.cast_succ]
    ring_nf

omit [CompactSpace H] in
theorem trial_step (m k : ℕ) (z : H) (i : Fin D) :
    trialHead E B g Ω δ T W f (m+1) (k+1) z i =
      Real.exp (-δ*bohrSimpleRate E B g Ω i)*trialHead E B g Ω δ T W f m (k+1) z i +
      emissionTickFactor δ (bohrSimpleRate E B g Ω i) *
        ∑ j, bohrSimpleTransitionRate E B g Ω i j *
          trialHead E B g Ω δ T W f m k (W k (T-m*δ,E i-E j,z)) j := by
  rw [trialHead,depart]
  simp only [vacuum,counted,trialHead]

#print axioms trial_start
#print axioms depart
#print axioms trial_zero
#print axioms trial_step
end SixBirdsBH.Replica.Gravitational.MarkedLimit
