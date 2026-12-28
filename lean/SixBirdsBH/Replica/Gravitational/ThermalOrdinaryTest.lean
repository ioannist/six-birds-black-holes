import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryLoss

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

def vacuumLeak (Ω : ℝ) (z : ℝ≥0∞) := ∃ l : ℝ, |l| < Ω/4 ∧
    z = if l < -Ω/2 then 1 else 0
def hardLeak (Ω : ℝ) (z : ℝ≥0∞) := ∃ l b : ℝ, |l+b| < Ω/4 ∧ Ω ≤ b ∧
    z = if -Ω/2 ≤ l then 1 else 0

/-- Slicing the full unnormalized output by a unit radiation vector.
The two tests of the body spectral projection use the joint energies of
the corresponding *uncollapsed* vectors. -/
structure Probe {w : Row H F q} {x : H} {g : w.Graph T x} (d : Split g Ω) where
  K : F →L[ℂ] H
  partialNorm : ∀ y, ‖K y‖ ≤ ‖y‖
  a : ℝ
  b : ℝ
  unit : a^2+b^2=1
  vacSlice : ‖K d.vac‖^2 = a^2 * ‖d.vac‖^2
  hardSlice : ‖K d.hard‖^2 ≤ b^2 * ‖d.hard‖^2
  cut : H →L[ℂ] H
  adj : ∀ x y, inner ℂ (cut x) y = inner ℂ x (cut y)
  left : Disintegrates (vacuumLeak Ω) (‖d.vac‖^2) (‖cut (K d.vac)‖^2)
  right : Disintegrates (hardLeak Ω) (‖d.hard‖^2) (‖K d.hard - cut (K d.hard)‖^2)

namespace Probe
variable (p : Probe d)
theorem separate (hΩ : 0 < Ω) : inner ℂ (p.K d.vac) (p.K d.hard) = 0 := by
  have h₁ := p.left.bound (by positivity) (le_refl 0) (by
    rintro z ⟨l,hl,rfl⟩
    rw [if_neg (by linarith [(abs_lt.mp hl).1] : ¬ l < -Ω/2),ENNReal.ofReal_zero])
  have h₂ := p.right.bound (by positivity) (le_refl 0) (by
    rintro z ⟨l,b,hl,hb,rfl⟩
    rw [if_neg (by linarith [(abs_lt.mp hl).2] : ¬ -Ω/2 ≤ l),ENNReal.ofReal_zero])
  have hv : p.cut (p.K d.vac) = 0 := norm_eq_zero.mp (by nlinarith)
  have hh : p.K d.hard = p.cut (p.K d.hard) := sub_eq_zero.mp
    (norm_eq_zero.mp (by nlinarith))
  rw [hh,←p.adj,hv,inner_zero_left]

theorem test (hx : ‖x‖ = 1) (hΩ : 0 < Ω) (h : |‖w.M T 0 x‖^2-1/2| ≤ ε) :
    ‖p.K (d.vac+d.hard)‖^2 ≤ 1/2+ε := by
  rw [map_add,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (p.separate hΩ),
    ←sq,←sq,p.vacSlice]
  have hv := d.vacSub
  have hh := d.hardSub
  rw [w.out_norm,hx] at hh
  change |‖w.P (w.out T x)‖^2-1/2| ≤ ε at h
  have h₁ : ‖d.vac‖^2 ≤ 1/2+ε := by linarith [(abs_le.mp h).2]
  have h₂ : ‖d.hard‖^2 ≤ 1/2+ε := by linarith [(abs_le.mp h).1]
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (sq_nonneg p.a))
    (p.hardSlice.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg p.b)))).trans
  rw [←add_mul,p.unit,one_mul]

end Probe

#print axioms vacuumLeak
#print axioms hardLeak
#print axioms Probe
#print axioms Probe.separate
#print axioms Probe.test
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
