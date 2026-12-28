import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryTrial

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

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace Trial
variable {w : Row H F q} (p : Trial w κ β μ δ)

def z (s : ℝ) := w.sigma s (p.e s)
def ξ (s : ℝ) := p.W (p.z s)
def ζ (s : ℝ) := p.W (w.sigma s (p.Z (p.z s)))

theorem normZ (hs : ‖p.e s‖ ≤ 1) : ‖p.Z (p.z s)‖ ≤ π :=
  (p.proj _).trans ((w.sigma_norm s (p.e s)).trans (mul_le_of_le_one_right pi_pos.le hs))

theorem normξ (hd : 0 < δ) (hs : ‖p.e s‖ ≤ 1) : ‖p.ξ s‖ ≤ π/δ :=
  (remote hd (p.inverse _)).trans (div_le_div_of_nonneg_right
    ((w.sigma_norm s (p.e s)).trans (mul_le_of_le_one_right pi_pos.le hs)) hd.le)

theorem normζ (hd : 0 < δ) (hs : ‖p.e s‖ ≤ 1) : ‖p.ζ s‖ ≤ π^2/δ := by
  refine (remote hd (p.inverse _)).trans (div_le_div_of_nonneg_right
    ((w.sigma_norm _ _).trans ?_) hd.le)
  rw [sq];exact mul_le_mul_of_nonneg_left (p.normZ hs) pi_pos.le

theorem normN [CompleteSpace H] (hk : 0 < κ) (hb : 0 < β) (hm : 1 ≤ μ)
    (hd : 0 < δ) (hs : ‖p.e s‖ ≤ 1) : ‖p.N (p.z s)‖ ≤ π * strip κ β μ δ := by
  have hn := weighted (w.free s (p.e s)) (w.bareCont s (w.b s (p.e s))) (w.free_norm s (p.e s))
  rw [z,Row.sigma,←p.N.integral_comp_comm hn.integrableOn]
  simp_rw [map_smul]
  exact weighted_norm (fun r => p.N (w.free s (p.e s) r))
    (fun r => short_strip hk hb hm hd ((w.bound _ _).trans hs) (p.ordered s r))

def raw (T s : ℝ) := w.M T s (p.e s)
def move (T s : ℝ) := w.D T s (p.e s) - q^2 • w.M T s (p.Z (p.z s))
def clean (T s : ℝ) := p.raw T s - q^2 • w.M T s (p.ξ s)
def slope (T s : ℝ) := p.move T s - q^2 •
    (w.D T s (p.ξ s) + w.M T s (p.z s - p.Z (p.z s) - p.N (p.z s) - q^2 • p.ζ s))

theorem raw_d (T s : ℝ) : HasDerivAt (p.raw T) (p.move T s) s := by
  have h := w.derivative T (p.diagonal s)
  rw [map_neg,ContinuousLinearMap.map_smul_of_tower,←sub_eq_add_neg] at h
  exact h

theorem clean_d (T s : ℝ) : HasDerivAt (p.clean T) (p.slope T s) s :=
  (p.raw_d T s).sub ((w.derivative T (p.generator s)).const_smul (q^2))

theorem raw_bound (T : ℝ) (hs : ‖p.e s‖ ≤ 1) : ‖p.move T s‖ ≤ q + q^2*π := by
  have hq := w.pos
  refine (norm_sub_le _ _).trans (add_le_add
    ((w.velocity _ _ _).trans (mul_le_of_le_one_right hq.le hs)) ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((w.contract _ _ _).trans (p.normZ hs)) (sq_nonneg _)

theorem cost (hd : 0 < δ) (T : ℝ) (hs : ‖p.e s‖ ≤ 1) :
    ‖p.clean T s - p.raw T s‖ ≤ q^2*(π/δ) := by
  rw [clean,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((w.contract _ _ _).trans (p.normξ hd hs)) (sq_nonneg _)

end Trial

#print axioms Trial.z
#print axioms Trial.ξ
#print axioms Trial.ζ
#print axioms Trial.normZ
#print axioms Trial.normξ
#print axioms Trial.normζ
#print axioms Trial.normN
#print axioms Trial.raw
#print axioms Trial.move
#print axioms Trial.clean
#print axioms Trial.slope
#print axioms Trial.raw_d
#print axioms Trial.clean_d
#print axioms Trial.raw_bound
#print axioms Trial.cost
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
