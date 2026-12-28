import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryShort
import Mathlib.Analysis.Fourier.LpSpace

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

def soft (Ω u : ℝ) := if u < Ω then density u else 0

theorem soft_bound (hΩ : 0 < Ω) (u : ℝ) : 0 ≤ soft Ω u ∧ soft Ω u ≤ 4*Ω := by
  by_cases hu : 0 ≤ u
  · rw [soft,density,max_eq_left hu]
    split
    · constructor
      · positivity
      exact (mul_le_of_le_one_right (by positivity)
        (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans (by linarith)
    exact ⟨le_rfl,by positivity⟩
  simp [soft,density,max_eq_right (not_le.mp hu).le,hΩ.le]

omit [CompleteSpace F] [InnerProductSpace ℂ F] in
theorem square_int (f : Lp (α := ℝ) F 2) :
    Integrable (fun r => ‖f r‖^2) := by
  have hf := Lp.memLp f
  exact (memLp_two_iff_integrable_sq_norm hf.1).mp hf

omit [CompleteSpace F] in
theorem square_eq (f : Lp (α := ℝ) F 2) :
    ∫ r, ‖f r‖^2 = ‖f‖^2 := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,←Complex.ofReal_pow,
    integral_complex_ofReal] at h
  exact Complex.ofReal_injective h.symm

def count (Ω q : ℝ) (f : Lp (α := ℝ) F 2) :=
  q^2 * (2*π * ∫ k, soft Ω (2*π*k) * ‖(𝓕⁻ f) k‖^2)

theorem low_frequency (hΩ : 0 < Ω) (q : ℝ) (f : Lp (α := ℝ) F 2) :
    count Ω q f ≤ 8*π*q^2*Ω*‖f‖^2 := by
  have ht : ‖𝓕⁻ f‖ = ‖f‖ := (Lp.fourierTransformₗᵢ ℝ F).symm.norm_map f
  have hh : (∫ k, soft Ω (2*π*k) * ‖(𝓕⁻ f) k‖^2) ≤ ∫ k, 4*Ω * ‖(𝓕⁻ f) k‖^2 := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun k =>
      mul_nonneg (soft_bound hΩ _).1 (sq_nonneg _)) ((square_int _).const_mul _) ?_
    exact Eventually.of_forall (fun k => mul_le_mul_of_nonneg_right
      (soft_bound hΩ _).2 (sq_nonneg _))
  rw [integral_const_mul,square_eq,ht] at hh
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 2*π)) (sq_nonneg q)).trans (le_of_eq (by ring))

namespace Row
variable (w : Row H F q)

def force (T : ℝ) (x : H) (t : ℝ) :=
  (Set.Ioc 0 T).indicator (fun r => w.U 0 r (w.B r (w.U r 0 (w.V x)))) t

theorem soft_count (ht : 0 ≤ T) (hΩ : 0 < Ω) {x : H} (hx : ‖x‖ = 1)
    {f : Lp (α := ℝ) F 2} (hf : ⇑f =ᵐ[volume] w.force T x) :
    count Ω q f ≤ 8*π*q^2*Ω*T := by
  refine (low_frequency hΩ q f).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [←square_eq]
  have hi : Integrable ((Set.Ioc 0 T).indicator (fun _ : ℝ => (1:ℝ))) :=
    (integrableOn_const (measure_Ioc_lt_top (a := 0) (b := T)).ne).integrable_indicator measurableSet_Ioc
  have he : (∫ t, (Set.Ioc 0 T).indicator (fun _ : ℝ => (1:ℝ)) t) = T := by
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,Measure.real,Real.volume_Ioc,
      sub_zero,ENNReal.toReal_ofReal ht,smul_eq_mul,mul_one]
  refine (integral_mono_ae (square_int f) hi ?_).trans he.le
  filter_upwards [hf] with t he'
  rw [he',force]
  by_cases hu : t ∈ Set.Ioc 0 T
  · rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu,LinearIsometryEquiv.norm_map]
    have hn := w.bounded t (w.U t 0 (w.V x))
    rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,hx] at hn
    exact pow_le_one₀ (norm_nonneg _) hn
  simp [Set.indicator_of_notMem hu]

end Row

#print axioms soft
#print axioms soft_bound
#print axioms square_int
#print axioms square_eq
#print axioms count
#print axioms low_frequency
#print axioms Row.force
#print axioms Row.soft_count
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
