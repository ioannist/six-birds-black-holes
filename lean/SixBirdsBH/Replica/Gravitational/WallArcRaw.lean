import SixBirdsBH.Replica.Gravitational.WallArcFlat

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)

variable (hf : ContDiff ℝ 4 f)

include hd in
theorem delta_const (X : Fin D → ℝ) (c : ℝ) : delta hl X (fun _ => c) = 0 := by
  rw [delta,sample,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity),integral_const,probReal_univ,one_smul]
  exact sub_self c

theorem bias_sub (hD : 2 ≤ D) (hf : Continuous f) (hg : Continuous g) :
    bias hl D (fun x => f x - g x) = bias hl D f - bias hl D g := by
  simp only [bias,delta_sub hl _ hf hg]
  rw [integral_sub (wall_int hl hD (error_cont hl D hf)) (wall_int hl hD (error_cont hl D hg))]

include hf

theorem bias_balance (hD : 2 ≤ D) :
    bias hl D (defect hl f) =
    bias hl D (xi hl (potential lam) (lift lam f)) - bias hl D f := by
  unfold defect
  rw [bias_sub hl hD (scalar_reg hl hf).continuous (hf.continuous.sub continuous_const),
    bias_sub hl hD hf.continuous continuous_const]
  simp only [bias,delta_const hl (show 0 < D by omega),integral_zero,sub_zero]

include bey in
theorem raw_smooth :
    Tendsto (fun d : ℕ => (d:ℝ) * bias hl d f) atTop (𝓝 0) := by
  have ht := (scaled_score hl bey (lifted hl hf) (lift_reg hl hf)).sub
    (flat_bias hl bey (defect_reg hl hf) (solves hl bey hf))
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hD
  simp only [bias_balance hl hf hD]
  ring

#print axioms delta_const
#print axioms bias_sub
#print axioms bias_balance
#print axioms raw_smooth
end SixBirdsBH.Replica.Gravitational.WallInverse
