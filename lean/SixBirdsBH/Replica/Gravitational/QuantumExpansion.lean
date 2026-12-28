import SixBirdsBH.Replica.Gravitational.QuantumPeel
import SixBirdsBH.Replica.Gravitational.QuantumHead
import SixBirdsBH.Replica.Gravitational.QuantumRiemann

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

def slice (δ : ℝ) (m k : ℕ) (z : H) (A : Coupling D) (b : ℕ) : ℝ :=
  ∑ ω : EmissionFrequency E, readCount E B g Ω i T W f δ b k
    (W k (T-b*δ,ω.val,z)) (kick E B g Ω δ ω * (V E B g Ω (m*δ-b*δ-δ) * A))

omit [CompactSpace H] in
theorem expansion (hδ : 0 ≤ δ) (m k : ℕ) (z : H) (A : Coupling D) :
    readCount E B g Ω i T W f δ m (k+1) z A =
      ∑ b ∈ Finset.range m, δ * slice E B g Ω i T W f δ m k z A b := by
  induction m generalizing A with
  | zero => simp [start]
  | succ m ih =>
    rw [step E B g Ω i T W f hδ, ih, Finset.sum_range_succ]
    refine congrArg₂ (fun x y : ℝ => x + y) ?_ ?_
    · refine Finset.sum_congr rfl fun b _ => ?_
      have he : ((m+1 : ℕ):ℝ)*δ-b*δ-δ = m*δ-b*δ-δ+δ := by push_cast; ring
      rw [slice,slice,he,V_add]
      simp only [mul_assoc]
    · have he : ((m+1 : ℕ):ℝ)*δ-m*δ-δ = 0 := by push_cast; ring
      rw [slice,he,V_zero,one_mul]
end Inner

#print axioms Inner.expansion
end SixBirdsBH.Replica.Gravitational.MarkedLimit
