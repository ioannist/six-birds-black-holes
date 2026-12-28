import SixBirdsBH.Replica.Gravitational.SoftClockNative
import SixBirdsBH.Replica.Gravitational.BohrWardBandPrior

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardRecord
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open SoftClock BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi : ℝ} {D : ℕ}

/-- The extension at 0 and 1 is used only to index a limit over all naturals. -/
def law (h : 0 < l) (ha : 0 < a) (D : ℕ) : Measure Sample :=
  if hd : 2 ≤ D then selected h ha (diagonalVector h ha (Nat.zero_lt_two.trans_le hd))
  else Measure.dirac 0

instance law_prob (h : 0 < l) (ha : 0 < a) (D : ℕ) : IsProbabilityMeasure (law h ha D) := by
  by_cases hd : 2 ≤ D
  · rw [law,dif_pos hd]
    exact (measured_source h ha hd _).1
  · rw [law,dif_neg hd]; infer_instance

theorem raw_law (h : 0 < l) (ha : 0 < a) (hd : 2 ≤ D) :
    MeasurePreserving (readRaw D) (law h ha D) (wallLaw l D) := by
  refine ⟨read_meas D,?_⟩
  rw [law,dif_pos hd]
  exact (measured_source h ha hd _).2

def physical (h : 0 < l) (ha : 0 < a) (r e : ListOf D)
    (W : Matrix.unitaryGroup (Fin D) ℂ) (w : Sample) :=
  if 2 ≤ D then selectedBohrCoupling (canonicalHeatQ l)
    (byValues (law h ha D) (oldLevel l r) (off l e W) l a w)
  else (0 : Coupling D)

def M₂ (l a : ℝ) :=
  (‖(selectedBohrCouplingScale (canonicalHeatQ l) : ℂ)‖ * fixedM l a)^2

theorem joint_price (h : 0 < l) (ha : 0 < a) (r e : ListOf D)
    (W : Matrix.unitaryGroup (Fin D) ℂ) :
    Measurable (fun w => ‖physical h ha r e W w‖) ∧
    (∫⁻ w, ENNReal.ofReal (‖physical h ha r e W w‖^2) ∂law h ha D) ≤ ENNReal.ofReal (M₂ l a) := by
  by_cases hd : 2 ≤ D
  · let v := diagonalVector h ha (Nat.zero_lt_two.trans_le hd)
    let μ := selected h ha v
    let B := byValues μ (oldLevel l r) (off l e W) l a
    have hm : Measurable fun w => ‖B w‖ :=
      measured_norm B (values_meas μ _ _ h (reference_unit h r))
    have ht := moment h ha hd v _ _ (diagCap_nn l a) (diagonal_le h ha _)
      (reference_unit h r) (off_le l e W)
    simp only [physical,if_pos hd,law,dif_pos hd,selectedBohrCoupling,norm_smul]
    exact ⟨hm.const_mul _,scale_square μ _ hm _ _ ht⟩
  · simp [physical,hd]

def latent (l a : ℝ) {D : ℕ} (x : ListOf D) :=
  hardBohrLatentSpectrum (wallLaw l D) id (bohrRawRadius l)
    (bohrAnnularModeAmplitude l a) (bohrWardModeClipPrice l) (bohrWardMode l) x

def energy (l a C : ℝ) {D : ℕ} (x : ListOf D) := hardBohrEnergy (bohrRawRadius l) C (latent l a x)
def endpoints (l a : ℝ) {D : ℕ} (x : ListOf D) := wardClippedIndices (bohrRawRadius l) (latent l a x)

theorem hard_coordinate (h : 0 < l) (a C : ℝ) (x : ListOf D) (i : Fin D) :
    energy l a C x i = C * (1 - oldZ l a x i / bohrRawRadius l) := by
  have ha := radius_pos h
  change C * (1 - min (bohrRawRadius l) (max (-bohrRawRadius l) (latent l a x i))
    / bohrRawRadius l) = C * (1 - max (-bohrRawRadius l) (min (bohrRawRadius l) (latent l a x i))
    / bohrRawRadius l)
  rw [min_max_distrib_left,min_eq_right (by linarith : -bohrRawRadius l ≤ bohrRawRadius l)]

#print axioms law_prob
#print axioms raw_law
#print axioms joint_price
#print axioms hard_coordinate
end SixBirdsBH.Replica.Gravitational.HardRecord
