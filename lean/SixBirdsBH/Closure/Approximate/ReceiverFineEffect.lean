import SixBirdsBH.Closure.Approximate.ReceiverCellPulse

noncomputable section
namespace SixBirdsBH.Closure.Approximate.ReceiverClock
open Filter Set Real
open scoped Topology ContDiff
set_option maxHeartbeats 1300000
variable {M T t x y s V w u v d : ℝ}

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Prediction
open SixBirdsBH.Recovery SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Replica.Gravitational
open NativeLaw SelectedEntropy127 PolarReceiverAlignment PolarReceiverSpectrum
  PolarReceiverChannel PolarReceiverMetric PolarReceiverCalibration PolarReceiverNativeSynth ReceiverNumericCap
open scoped Matrix Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600

theorem two (a b : Qubit × Qubit) :
    fineBellYesEffect a b = if a.1=a.2 ∧ b.1=b.2 then 1/2 else 0 := by
  rw [fine_bell_readout_16_kraus_complete.2.2.2.1]
  have hh : hadamardCoefficient*hadamardCoefficient = (1/2:ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  have hc : (starRingEnd ℂ) hadamardCoefficient = hadamardCoefficient := hadamardCoefficient_star
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [bellParityProj,bellParityKet,Matrix.vecMulVec,hc,hh]

def read : CMatrix (FirstCell × Inside) (FirstCell × Inside) :=
  fun i j => if ∀ p : Hole emissionOrder 1, p ≠ interiorA → i.2 p = j.2 p then
    fineBellYesEffect (i.1 outgoingB,i.2 interiorA) (j.1 outgoingB,j.2 interiorA) else 0

/-- Attaching the untouched wires to the actual sum of the four
affirmative records gives the effect used by the polar estimate. -/
theorem entered : read = bellYesEffect := by
  ext i j
  simp only [read,two,bellYesEffect]
  exact (ite_and _ _ _ _).symm

#print axioms two
#print axioms entered
end SixBirdsBH.Closure.Approximate.ReceiverClock
