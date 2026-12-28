import SixBirdsBH.Replica.Gravitational.SoftClockMarks
import SixBirdsBH.Replica.Gravitational.SoftClockWinding
import SixBirdsBH.Replica.Gravitational.BohrNativeCouplingMoment

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

variable {D : ℕ} {l b₀ : ℝ} (μ : Measure Sample) (s : ListOf D) (A : Coupling D)

/-- The original z used inside B, retaining the hard clip. -/
def frozen (l b₀ : ℝ) (D : ℕ) (w : Sample) :=
  bohrNativeClippedSpectrum μ (readRaw D) l b₀ w

theorem frozen_unit (h : 0 < l) (w : Sample) (i : Fin D) :
    |frozen μ l b₀ D w i / bohrRawRadius l| ≤ 1 :=
  clip_unit h _

def originalBase (l b₀ : ℝ) (w : Sample) :=
  bohrMehlerBaseMatrix l (frozen μ l b₀ D w) s A

def oldB (l b₀ : ℝ) :=
  bohrNativePairCoupling μ (readRaw D) l b₀ s A (winding l b₀) ηAt (fun _ _ => 0)

def byModes (l b₀ : ℝ) :=
  bohrNativePairCoupling μ (readRaw D) l b₀ s A (winding l b₀) ηAt coeff

def extra (B : Coupling D) (w : Sample) :=
  Complex.ofReal ((D : ℝ)⁻¹) • bohrWindingSchur (field w) B

/-- Formula (7), with the pair correction multiplying the original base.
Here w.2.2 contains all field values at ordered clipped energy pairs. -/
def byValues (l b₀ : ℝ) (w : Sample) :=
  oldB μ s A l b₀ w + extra (originalBase μ s A l b₀ w) w

theorem base_meas (h : 0 < l) (hs : ∀ i, |s i / bohrRawRadius l| ≤ 1) (i j : Fin D) :
    Measurable fun w => originalBase μ s A l b₀ w i j := by
  have ht := (bohr_native_pair_coupling_measurable (b₀ := b₀) h μ (readRaw D)
    (read_meas D) s hs A (fun _ _ _ _ => 0) (fun _ _ _ => measurable_const)
    (fun _ _ => 0) (fun _ => measurable_const)
    (fun _ _ => 0) (fun _ => measurable_const)).1 i j
  have he (B : Coupling D) : bohrWindingSchur (fun _ _ => 0) B = 0 := by
    ext u v
    simp [bohrWindingSchur]
  simpa only [bohrNativePairCoupling,bohrPairCoupling,bohrPairDiagonal,
    bohrWindingIncrement,he,bohrPairSchurIncrement,Complex.ofReal_zero,
    smul_zero,zero_smul,tsum_zero,zero_mul,zero_div,diagonal_zero,add_zero] using ht

theorem modes_meas (h : 0 < l) (hs : ∀ i, |s i / bohrRawRadius l| ≤ 1) :
    ∀ i j, Measurable fun w => byModes μ s A l b₀ w i j :=
  (bohr_native_pair_coupling_measurable h μ (readRaw D) (read_meas D) s hs A
    (winding l b₀) (winding_meas h b₀) ηAt η_meas coeff coeff_meas).1

theorem values_meas (h : 0 < l) (hs : ∀ i, |s i / bohrRawRadius l| ≤ 1) (i j : Fin D) :
    Measurable fun w => byValues μ s A l b₀ w i j := by
  have hu := (bohr_native_pair_coupling_measurable (b₀ := b₀) h μ (readRaw D)
    (read_meas D) s hs A (winding l b₀) (winding_meas h b₀) ηAt η_meas
    (fun _ _ => 0) (fun _ => measurable_const)).1 i j
  have ht : Measurable (fun w : Sample => (field w i j : ℂ)) :=
    Complex.measurable_ofReal.comp (coeff_meas (i.val,j.val))
  exact hu.add ((ht.mul (base_meas (b₀ := b₀) μ s A h hs i j)).const_mul
    (Complex.ofReal ((D:ℝ)⁻¹)))

#print axioms frozen_unit
#print axioms base_meas
#print axioms modes_meas
#print axioms values_meas
end SixBirdsBH.Replica.Gravitational.SoftClock
