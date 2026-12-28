import SixBirdsBH.Replica.Gravitational.QuantumAmplitude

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
namespace Inner
variable (E : ListOf D) (B : Coupling D) (g Ω : ℝ) (i : Fin D) (T : ℝ) (W : Writer H) (f : C(H,ℝ))

def readCount (δ : ℝ) (m k : ℕ) (z : H) (A : Coupling D) :=
  run E B g Ω δ i A (inspect T δ W f m k z)

omit [CompactSpace H] in
theorem start (δ : ℝ) (k : ℕ) (z : H) (A : Coupling D) :
    readCount E B g Ω i T W f δ 0 k z A =
      ∑ j, Complex.normSq (A j i) * (if k = 0 then f z else 0) := by
  rw [readCount,empty_run]
  simp [inspect]

omit [CompactSpace H] in
theorem silent (δ : ℝ) (m : ℕ) (z : H) (A : Coupling D) :
    readCount E B g Ω i T W f δ m 0 z A =
      ∑ j, Complex.normSq ((V E B g Ω (m*δ) * A) j i) * f z := by
  induction m generalizing A with
  | zero => simp [start,V_zero]
  | succ m ih =>
    rw [readCount,first,Fintype.sum_option]
    have hz (y : EmissionFrequency E) :
        (fun r : Tape m => inspect T δ W f (m+1) 0 z
          (Fin.cons ((some y).map Subtype.val) r)) = fun _ => 0 := by
      funext r
      simp [inspect]
    have hb (C : Coupling D) : run E B g Ω δ i C (fun _ : Tape m => 0) = 0 := by
      simp [run]
    simp only [Option.map_none,vacuum,hz,hb,Finset.sum_const_zero,add_zero]
    rw [Nat.cast_succ,add_mul,one_mul,V_add,mul_assoc]
    exact ih _

omit [CompactSpace H] in
theorem step (hδ : 0 ≤ δ) (m k : ℕ) (z : H) (A : Coupling D) :
    readCount E B g Ω i T W f δ (m+1) (k+1) z A =
      readCount E B g Ω i T W f δ m (k+1) z (V E B g Ω δ * A) +
        δ * ∑ ω : EmissionFrequency E, readCount E B g Ω i T W f δ m k
          (W k (T-m*δ,ω.val,z)) (kick E B g Ω δ ω * A) := by
  rw [readCount,first,Fintype.sum_option]
  simp only [Option.map_none,Option.map_some,vacuum,counted,hit E B g Ω i hδ,
    Finset.mul_sum,V,readCount]

end Inner

#print axioms Inner.start
#print axioms Inner.silent
#print axioms Inner.step
end SixBirdsBH.Replica.Gravitational.MarkedLimit
