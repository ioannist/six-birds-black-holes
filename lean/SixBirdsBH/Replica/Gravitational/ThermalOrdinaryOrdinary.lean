import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryCoherence
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryEntropy
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryClock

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

open scoped FourierTransform
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {Ω η : ℝ}

/-- For the original half-identity logical input with the reference
traced out. The same state supplies the vacuum event, the complete
family of off-vacuum row tests and the normal density spectrum. -/
structure Ordinary (H F : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (κ β η μ : ℝ) where
  w : Row H F (qscale η μ)
  p : Trial w κ β μ (width μ)
  g : w.Graph (duration κ β η μ) (p.e 0)
  d : Split g (threshold μ)
  residual : ℝ
  event : residual ∈ Set.Icc (0:ℝ) 1
  eigen : ℕ → ℝ
  positive : ∀ i, 0 ≤ eigen i
  trace : ∑' i, ENNReal.ofReal (eigen i) = 1
  diagonal : ∀ i, ∃ (l : Probe d) (r : ℝ), r ∈ Set.Icc (0:ℝ) 1 ∧
    eigen i = share μ * ‖l.K (w.out (duration κ β η μ) (p.e 0))‖^2 + (1-share μ)*r

namespace Ordinary
variable (o : Ordinary H F κ β η μ)
def vacuum := share μ * population o.p + (1-share μ)*o.residual

def coherence (c : Cross o.d) (r : ℂ) :=
  (share μ:ℂ) * c.pairing + ((1-share μ:ℝ):ℂ)*r

theorem vacuum_bound (hm : 1 ≤ μ) :
    |o.vacuum-1/2| ≤ |population o.p-1/2| + (1-share μ) := by
  refine charge hm (sq_nonneg _) ?_ o.event.1 o.event.2
  exact pow_le_one₀ (norm_nonneg _) ((o.w.contract _ _ _).trans o.p.initial.le)

theorem cross_bound (hm : 1 ≤ μ) (ht : 0 ≤ duration κ β η μ) (c : Cross o.d)
    (r : ℂ) (hr : ‖r‖ ≤ 1) : ‖o.coherence c r‖ ≤ leakage κ β η μ := by
  have hp := one_pos.trans_le hm
  obtain ⟨hl,hu⟩ := share_unit hm
  have hΩ : 0 < threshold μ := by unfold threshold;positivity
  have hc := c.off o.p.initial ht hΩ
  unfold coherence
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hl,abs_of_nonneg (sub_nonneg.mpr hu)]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hu).trans hc)
    (mul_le_of_le_one_right (sub_nonneg.mpr hu) hr)

theorem eigen_bound (hm : 1 ≤ μ) (ht : 0 ≤ duration κ β η μ)
    (ha : |population o.p-1/2| ≤ ε) (i : ℕ) :
    o.eigen i ≤ 1/2 + ε + leakage κ β η μ := by
  have hp := one_pos.trans_le hm
  have hu := (share_unit hm).2
  have hΩ : 0 < threshold μ := by unfold threshold;positivity
  obtain ⟨l,r,hr,he⟩ := o.diagonal i
  rw [he,leakage,← add_assoc]
  exact add_le_add ((mul_le_of_le_one_left (sq_nonneg _) hu).trans
    (slice_bound l o.p.initial ht hΩ ha))
      (mul_le_of_le_one_right (sub_nonneg.mpr hu) hr.2)
end Ordinary

#print axioms Ordinary
#print axioms Ordinary.vacuum
#print axioms Ordinary.coherence
#print axioms Ordinary.vacuum_bound
#print axioms Ordinary.cross_bound
#print axioms Ordinary.eigen_bound
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
