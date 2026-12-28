import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryLoss
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryVacuum

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalOrdinary
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
open ThermalMark ThermalWindow
variable {x y u h s a b d φ κ β C R q : ℝ}
variable {μ t T δ ε : ℝ} {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {η Ω : ℝ}

def threshold (μ : ℝ) := 1/μ^30
def rare (κ β η μ : ℝ) :=
  bad (qscale η μ) (duration κ β η μ) (threshold μ)

theorem costs (hη : 0 < η) (hm : 0 < μ) (κ β : ℝ) :
    rare κ β η μ = (8*π*candidate κ β)/μ^26 +
      ((4*η/μ^14) * (2+2*(η/μ^44)*π))^2 := by
  unfold rare bad qscale threshold duration clock qscale
  field_simp

theorem rare_zero (hη : 0 < η) (κ β : ℝ) :
    Tendsto (rare κ β η) atTop (𝓝 0) := by
  have he := (vanish (8*π*candidate κ β) 26 (by decide)).add
    (((vanish (4*η) 14 (by decide)).mul
      ((((vanish η 44 (by decide)).const_mul 2).mul_const π).const_add 2)).pow 2)
  simp only [zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero] at he
  exact he.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ hm => (costs hη hm κ β).symm)

def leakage (κ β η μ : ℝ) := 2 * √(rare κ β η μ) + (1-share μ)

theorem leakage_zero (hη : 0 < η) (κ β : ℝ) : Tendsto (leakage κ β η) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero,mul_zero,sub_self,add_zero] using
    (((rare_zero hη κ β).sqrt.const_mul 2).add (limit_share.const_sub 1))

#print axioms threshold
#print axioms rare
#print axioms costs
#print axioms rare_zero
#print axioms leakage
#print axioms leakage_zero
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
