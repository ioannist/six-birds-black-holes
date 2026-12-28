import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryEquation
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryStrip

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


def clock (κ β μ q : ℝ) := candidate κ β * μ^4 / q^2
def law (κ β μ q t x : ℝ) := exp (-(2*q^2*t*(strength κ β μ x).re))

/-- The diagonal trial e(t) is a vector in the original tracial standard
representation. Z, N and W are the vacuum projection, resonant two-matter
projection and the reduced inverse of i(H_R-H_L) on its complement in
grade two. They act on the body only. -/
structure Trial (w : Row H F q) (κ β μ δ : ℝ) where
  e : ℝ → H
  mass : Measure ℝ
  one : mass Set.univ = 1
  support : ∀ᵐ x ∂mass, central μ x
  spectral : ∀ s, ENNReal.ofReal (‖e s‖^2) = ∫⁻ x, ENNReal.ofReal (law κ β μ q s x) ∂mass
  Z : H →L[ℂ] H
  proj : ∀ x, ‖Z x‖ ≤ ‖x‖
  N : H →L[ℂ] H
  W : H →L[ℂ] H
  inverse : ∀ x, Disintegrates (remoteAtom δ) (‖x‖^2) (‖W x‖^2)
  ordered : ∀ s r, Disintegrates (stripAtom κ β μ δ)
      (2*‖w.b s (e s)‖^2) (‖N (w.free s (e s) r)‖^2)
  diagonal : ∀ s, HasDerivAt e (-(q^2 • Z (w.sigma s (e s)))) s
  generator : ∀ s, HasDerivAt (fun t => W (w.sigma t (e t)))
    ((w.sigma s (e s) - Z (w.sigma s (e s)) - N (w.sigma s (e s))) -
      q^2 • W (w.sigma s (Z (w.sigma s (e s))))) s

namespace Trial
variable {w : Row H F q} (p : Trial w κ β μ δ)

theorem initial : ‖p.e 0‖ = 1 := by
  have he := p.spectral 0
  simp only [law,mul_zero,zero_mul,neg_zero,exp_zero,ENNReal.ofReal_one,
    lintegral_const,p.one,mul_one] at he
  have hv := (ENNReal.ofReal_eq_one).mp he
  nlinarith [norm_nonneg (p.e 0)]

theorem contraction (hk : 0 < κ) (hb : 0 < β) (hm : 1 ≤ μ) (hs : 0 ≤ s) :
    ‖p.e s‖ ≤ 1 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1^2)).mp
  rw [p.spectral]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ((1:ℝ)^2)) ?_).trans
    (by rw [lintegral_const,p.one,mul_one])
  filter_upwards [p.support] with x hx
  have hp := one_pos.trans_le hm
  have h₀ := real_pos hk hb hm ((show 0 ≤ 3*π*μ by positivity).trans hx.1)
  exact ENNReal.ofReal_le_ofReal (by rw [one_pow,law,exp_le_one_iff];exact neg_nonpos.mpr (by positivity))

theorem diagonal_mass (he : 0 < ε)
    (hy : ∀ x, central μ x → |diagProb κ β μ x - 1/2| < ε) :
    |‖p.e (clock κ β μ q)‖^2 - 1/2| ≤ ε := by
  have hq := w.pos
  have hu : ∀ x, law κ β μ q (clock κ β μ q) x = diagProb κ β μ x := by
    intro x; unfold law diagProb clock; congr 2;field_simp
  have ha := p.spectral (clock κ β μ q)
  simp_rw [hu] at ha
  have hb (a : ℝ) : ∫⁻ _ : ℝ, ENNReal.ofReal a ∂p.mass = ENNReal.ofReal a := by
    rw [lintegral_const,p.one,mul_one]
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
    rw [ha,←hb]
    apply lintegral_mono_ae
    filter_upwards [p.support] with x hx
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp (hy x hx)).1])
  rw [sub_le_iff_le_add]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ε + 1/2)).mp
  rw [ha,←hb (ε+1/2)]
  apply lintegral_mono_ae
  filter_upwards [p.support] with x hx
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp (hy x hx)).2])

end Trial

#print axioms clock
#print axioms law
#print axioms Trial
#print axioms Trial.initial
#print axioms Trial.contraction
#print axioms Trial.diagonal_mass
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
