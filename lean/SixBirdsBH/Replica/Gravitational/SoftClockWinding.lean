import SixBirdsBH.Replica.Gravitational.SoftClockBand
import SixBirdsBH.Replica.Gravitational.SoftClockKernelBound
import SixBirdsBH.Replica.Gravitational.SoftClockImageSum
import SixBirdsBH.Replica.Gravitational.BohrAnnularAmplitude

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open Real

def neck (b : ℝ) := sinh (b/2)/2
def lengthAt (l : ℝ) (n : ℕ) := l*(n+1:ℝ)
def prefactor (l b₀ b : ℝ) :=
  if b₀ ≤ b then l * √(bohrEmptyScalarPartition b) / scale l * neck b else 0

def winding {D : ℕ} (l b₀ : ℝ) (n : ℕ) (z : Fin D → ℝ) (i j : Fin D) :=
  let b := lengthAt l n
  let k := fun i => effective l (z i)
  prefactor l b₀ b * kernel b (images b) (k i) (k j) *
    reciprocal l (clipAt l (z i)) (clipAt l (z j))

variable {l b₀ : ℝ} {D : ℕ}

set_option maxHeartbeats 240000 in
theorem winding_meas (h : 0 < l) (b₀ : ℝ) (n : ℕ) (i j : Fin D) :
    Measurable fun z : Fin D → ℝ => winding l b₀ n z i j := by
  let b := lengthAt l n
  have hb : 0 < b := by unfold b lengthAt; positivity
  have hk (i : Fin D) : Measurable (fun z : Fin D → ℝ => effective l (z i)) := by
    unfold effective
    fun_prop
  simp only [winding]
  refine Measurable.mul (Measurable.mul measurable_const ?_) ?_
  · exact kernel_meas (b := fun _ : Fin D → ℝ => b) (F := fun _ => images b)
      (k := fun z => effective l (z i)) (l := fun z => effective l (z j))
      measurable_const (hk i) (hk j) ((images_meas hb).comp measurable_snd)
  · let r := fun p : ℝ × ℝ => reciprocal l (clipAt l p.1) (clipAt l p.2)
    let t := fun z : Fin D → ℝ => (z i, z j)
    have ht : Measurable t := by unfold t; fun_prop
    have hr : Measurable r := reciprocal_meas h
    change Measurable (r ∘ t)
    exact hr.comp ht

def partitionCost (b₀ : ℝ) :=
  let v := ((1-canonicalHeatQ b₀)*(1-(canonicalHeatQ b₀)^2))⁻¹
  1 + |v| * exp v

theorem partition_nn (b₀ : ℝ) : 0 ≤ partitionCost b₀ := by
  unfold partitionCost
  dsimp only
  positivity

theorem partition_le {b : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b) :
    bohrEmptyScalarPartition b ≤ partitionCost b₀ := by
  let v := ((1-canonicalHeatQ b₀)*(1-(canonicalHeatQ b₀)^2))⁻¹
  have he : bohrEmptyScalarPartition b - 1 ≤ v * exp v * exp (-2*b) :=
    (bohr_empty_scalar_partition_bound hb₀ hb).2
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self v) (exp_pos v).le) (exp_pos (-2*b)).le
  have h2 := mul_le_of_le_one_right (show 0 ≤ |v| * exp v by positivity)
    (show exp (-2*b) ≤ 1 by rw [Real.exp_le_one_iff];linarith)
  change bohrEmptyScalarPartition b ≤ 1 + |v| * exp v
  linarith

theorem neck_bound {b : ℝ} (hb : 0 < b) : |neck b| ≤ exp (b/2) := by
  have hh := sinh_pos_iff.mpr (half_pos hb)
  rw [neck,abs_of_pos (by positivity),sinh_eq]
  linarith [exp_pos (-(b/2)),exp_pos (b/2)]

theorem prefactor_bound {b : ℝ} (h : 0 < l) (hb₀ : 0 < b₀) (hb : b₀ ≤ b) :
    |prefactor l b₀ b| ≤ l * √(partitionCost b₀) / scale l * exp (b/2) := by
  have hs := scale_pos h
  rw [prefactor,if_pos hb,abs_mul,abs_of_nonneg (by positivity :
      0 ≤ l * √(bohrEmptyScalarPartition b) / scale l)]
  exact mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (partition_le hb₀ hb)) h.le) hs.le)
    (neck_bound (hb₀.trans_le hb)) (abs_nonneg _) (by positivity)

#print axioms winding_meas
#print axioms partition_nn
#print axioms partition_le
#print axioms neck_bound
#print axioms prefactor_bound
end SixBirdsBH.Replica.Gravitational.SoftClock
