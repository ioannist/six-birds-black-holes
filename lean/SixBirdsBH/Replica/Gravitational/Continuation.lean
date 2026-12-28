import SixBirdsQGGR.Entropy.Renyi
import SixBirdsBH.Foundation.FiniteLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The finite, intrinsically defined spectral continuation used by the
gravitational return. Zero eigenvalues are allowed. The Gaussian integration
and the gravitational source identification are separate mathematical returns;
this file does not replace either by a desired moment hypothesis. -/
noncomputable section
open scoped BigOperators Topology ComplexOrder
open Filter SixBirdsQGGR

namespace SixBirdsBH.Replica.Gravitational

private theorem hasDerivAt_nonnegative_rpow_one (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun n : ℝ => x ^ n) (x * Real.log x) 1 := by
  rcases eq_or_lt_of_le hx with hz | hp
  · subst x
    have he : (fun n : ℝ => (0 : ℝ) ^ n) =ᶠ[𝓝 1] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with n hn
      exact Real.zero_rpow (ne_of_gt hn)
    simpa using (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he
  · simpa [mul_comm] using (hasDerivAt_id (1 : ℝ)).const_rpow hp

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]

/-- The actual ordinary-trace matrix moment has unit value at replica order1. -/
theorem density_powerMoment_one (ρ : Density ι) : powerMoment 1 ρ.matrix = 1 := by
  rw [powerMoment_spectral 1 ρ.matrix ρ.positive.isHermitian]
  simpa using density_eigenvalues_sum_one ρ

/-- The spectral continuation is derived from the actual PSD matrix, including
its zero spectrum; no interpolation of desired integer replica answers is used. -/
theorem density_powerMoment_derivative_one (ρ : Density ι) :
    HasDerivAt (fun n : ℝ => powerMoment n ρ.matrix)
      (-vonNeumannEntropy ρ.matrix) 1 := by
  have h := HasDerivAt.sum (u := Finset.univ) (fun i _ =>
    hasDerivAt_nonnegative_rpow_one (ρ.positive.isHermitian.eigenvalues i)
      (ρ.positive.eigenvalues_nonneg i))
  have he : (fun n : ℝ => powerMoment n ρ.matrix) =
      (fun n : ℝ => ∑ i, (ρ.positive.isHermitian.eigenvalues i) ^ n) := by
    funext n
    exact powerMoment_spectral n ρ.matrix ρ.positive.isHermitian
  rw [he]
  convert h using 1
  · ext n
    simp only [Finset.sum_apply]
  · simp only [vonNeumannEntropy_hermitian ρ.matrix ρ.positive.isHermitian, neg_neg]

/-- Ensemble average of per-realization normalized ordinary-trace moments. -/
def annealedMoment (μ : FiniteLaw X) (ρ : X → Density ι) (n : ℝ) : ℝ :=
  ∑ x, μ.mass x * powerMoment n (ρ x).matrix

def meanEntropy (μ : FiniteLaw X) (ρ : X → Density ι) : ℝ :=
  ∑ x, μ.mass x * vonNeumannEntropy (ρ x).matrix

def quenchedLogMoment (μ : FiniteLaw X) (ρ : X → Density ι) (n : ℝ) : ℝ :=
  ∑ x, μ.mass x * Real.log (powerMoment n (ρ x).matrix)

theorem annealedMoment_one (μ : FiniteLaw X) (ρ : X → Density ι) :
    annealedMoment μ ρ 1 = 1 := by
  simp only [annealedMoment, density_powerMoment_one, mul_one, μ.total]

theorem annealedMoment_derivative_one (μ : FiniteLaw X) (ρ : X → Density ι) :
    HasDerivAt (annealedMoment μ ρ) (-meanEntropy μ ρ) 1 := by
  have h := HasDerivAt.sum (u := Finset.univ) (fun x _ =>
    (density_powerMoment_derivative_one (ρ x)).const_mul (μ.mass x))
  change HasDerivAt (fun n => ∑ x, μ.mass x * powerMoment n (ρ x).matrix) _ 1
  convert h using 1
  · ext n
    simp only [Finset.sum_apply]
  · simp [meanEntropy, Finset.sum_neg_distrib]

/-- For normalized states the two log-replica derivatives agree at1. A finite
order Jensen gap is distinct from a von Neumann continuation error. -/
theorem annealed_log_derivative_one (μ : FiniteLaw X) (ρ : X → Density ι) :
    HasDerivAt (fun n => Real.log (annealedMoment μ ρ n)) (-meanEntropy μ ρ) 1 := by
  have h := (annealedMoment_derivative_one μ ρ).log
    (by rw [annealedMoment_one]; norm_num)
  simpa only [annealedMoment_one, div_one] using h

theorem quenched_log_derivative_one (μ : FiniteLaw X) (ρ : X → Density ι) :
    HasDerivAt (quenchedLogMoment μ ρ) (-meanEntropy μ ρ) 1 := by
  have h := HasDerivAt.sum (u := Finset.univ) (fun x _ =>
    ((density_powerMoment_derivative_one (ρ x)).log
      (by rw [density_powerMoment_one]; norm_num)).const_mul (μ.mass x))
  change HasDerivAt (fun n => ∑ x, μ.mass x * Real.log (powerMoment n (ρ x).matrix)) _ 1
  convert h using 1
  · ext n
    simp only [Finset.sum_apply]
  · simp [meanEntropy, density_powerMoment_one, Finset.sum_neg_distrib]

theorem annealed_quenched_vonNeumann_derivatives_equal
    (μ : FiniteLaw X) (ρ : X → Density ι) :
    deriv (fun n => Real.log (annealedMoment μ ρ n)) 1 =
      deriv (quenchedLogMoment μ ρ) 1 := by
  rw [(annealed_log_derivative_one μ ρ).deriv,
    (quenched_log_derivative_one μ ρ).deriv]

#print axioms density_powerMoment_one
#print axioms density_powerMoment_derivative_one
#print axioms annealedMoment_one
#print axioms annealedMoment_derivative_one
#print axioms annealed_log_derivative_one
#print axioms quenched_log_derivative_one
#print axioms annealed_quenched_vonNeumann_derivatives_equal

end SixBirdsBH.Replica.Gravitational
