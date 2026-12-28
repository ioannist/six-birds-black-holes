import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryTest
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

open scoped FourierTransform
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {Ω η : ℝ}

variable {w : Row H F q} {x : H} {g : w.Graph T x} {d : Split g Ω}

theorem slice_bound (p : Probe d) (hx : ‖x‖ = 1) (ht : 0 ≤ T) (hΩ : 0 < Ω)
    (h : |‖w.M T 0 x‖^2-1/2| ≤ ε) :
    ‖p.K (w.out T x)‖^2 ≤ 1/2+ε + 2 * √(bad q T Ω) := by
  have he := squared_cost ((p.partialNorm _).trans ((w.out_norm T x).trans hx).le)
    ((p.partialNorm _).trans (d.good hx))
  rw [←map_sub] at he
  have hh := (le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_left
    ((p.partialNorm _).trans (d.discarded hx ht hΩ)) (by norm_num)))
  linarith [p.test hx hΩ h]

/-- Joint vacuum / orthogonal-mode functional. The auxiliary probe
slices by the equal superposition of vacuum and the orthogonal mode. -/
structure Cross {w : Row H F q} {x : H} {g : w.Graph T x} (d : Split g Ω) where
  joint : Probe d
  other : F →L[ℂ] H
  partialNorm : ∀ y, ‖other y‖ ≤ ‖y‖
  vac : w.P (d.vac+d.hard) = (√2:ℝ) • joint.K d.vac
  orth : other (d.vac+d.hard) = (√2:ℝ) • joint.K d.hard

namespace Cross
variable (c : Cross d)
def pairing := inner ℂ (w.P (w.out T x)) (c.other (w.out T x))

theorem off (hx : ‖x‖ = 1) (ht : 0 ≤ T) (hΩ : 0 < Ω) :
    ‖c.pairing‖ ≤ 2 * √(bad q T Ω) := by
  let y := d.vac+d.hard
  let z := w.out T x
  have h : inner ℂ (w.P y) (c.other y) = 0 := by
    unfold y;rw [c.vac,c.orth,←Complex.coe_smul,←Complex.coe_smul,inner_smul_left,
      inner_smul_right,c.joint.separate hΩ,mul_zero,mul_zero]
  have h₁ : ‖inner ℂ (w.P (z-y)) (c.other z)‖ ≤ ‖z-y‖ :=
    (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ((c.partialNorm z).trans ((w.out_norm T x).trans hx).le)).trans (w.partialNorm _))
  have h₂ : ‖inner ℂ (w.P y) (c.other (z-y))‖ ≤ ‖z-y‖ :=
    (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ((w.partialNorm y).trans (d.good hx))).trans (c.partialNorm _))
  have hv := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [map_sub,map_sub,inner_sub_left,inner_sub_right,h,sub_zero,sub_add_cancel,←two_mul] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (d.discarded hx ht hΩ) (by norm_num))
end Cross

#print axioms slice_bound
#print axioms Cross
#print axioms Cross.pairing
#print axioms Cross.off
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
