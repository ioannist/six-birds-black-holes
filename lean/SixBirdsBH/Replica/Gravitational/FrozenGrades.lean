import SixBirdsBH.Replica.Gravitational.FrozenKernel

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {h : 0 < l} {R : ∀ d, Reference d} {n : ℕ → ℕ} {A : Actions l E}

def centeredProbe (h : 0 < l) (f : SingleTest l) : Probe l :=
  .minus (.times (.adj .field) (.times (.scalar f) .field)) (.scalar (averageK h (endpoint f)))

/-- The probability marginal and the two native relative Fock grades.
These properties concern only the limiting noncommutative probability space. -/
structure Native (h : 0 < l) (A : Actions l E) where
  marginal : ∀ f : SingleTest l,
    A.mass (.scalar f) = ∫ y, f y ^ 2 ∂bohrRawQProbabilityMeasure l
  first : Chart h A .field
  second : ∀ f : SingleTest l, Chart h A (centeredProbe h f)

theorem scalar_square (g : SingleTest l) (R : Reference D) (h : 0 < l) :
    squaredHS ((Probe.scalar g).eval h R) = (D : ℝ)⁻¹ * ∑ i, g (Sslot h R i) ^ 2 := by
  unfold squaredHS
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [Probe.eval]
  · intro j _ hji
    simp [Probe.eval,Matrix.diagonal_apply,hji.symm]
  · simp

theorem Native.distribution (H : Native h A) (hw : SourceWords h R n A.mass)
    (f : SingleTest l) :
    Tendsto (fun j => (n j : ℝ)⁻¹ * ∑ i, f (Sslot h (R (n j)) i)) atTop
      (𝓝 (∫ y, f y ∂bohrRawQProbabilityMeasure l)) := by
  haveI := bohr_raw_q_probability_measure_isProb h
  have hu (g : SingleTest l) := hw (.scalar g)
  simp_rw [scalar_square,H.marginal] at hu
  have ht := ((hu (f+1)).sub (hu (f-1))).div_const 4
  have hi (g : SingleTest l) : Integrable (fun y => g y^2) (bohrRawQProbabilityMeasure l) :=
    (g.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (y) : (f+1) y ^ 2 - (f-1) y ^ 2 = 4 * f y := by
    simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply]; ring
  rw [← integral_sub (hi _) (hi _)] at ht
  simp_rw [he] at ht
  rw [integral_const_mul,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] at ht
  refine ht.congr (fun j => ?_)
  dsimp only
  rw [← mul_sub,← Finset.sum_sub_distrib]
  simp_rw [he]
  rw [← Finset.mul_sum]
  ring

theorem Native.ordered (H : Native h A) (hw : SourceWords h R n A.mass)
    (hs : ∀ j, Monotone (oldGrid l R (n j))) : OrderedLaw h n (oldGrid l R) := by
  refine ⟨fun _ => reference_unit h _,hs,fun f hf => ?_⟩
  let g : SingleTest l := ⟨fun x => f x.val,hf.comp continuous_subtype_val⟩
  have ht := H.distribution hw g
  rw [← mass_identity h g] at ht
  have hh : (∫ x, g (point h x) ∂(qLaw h : Measure ℝ)) = ∫ x, f x ∂(qLaw h : Measure ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [supported h] with x hx
    dsimp only [g,ContinuousMap.coe_mk]
    rw [point,projIcc_of_mem _ (abs_le.mp hx)]
  rw [hh] at ht
  refine ht.congr (fun j => ?_)
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [g,ContinuousMap.coe_mk,Sslot]
  rw [point_eq h (reference_unit h _)]
  rfl

#print axioms scalar_square
#print axioms Native.distribution
#print axioms Native.ordered
end SixBirdsBH.Replica.Gravitational.SourceLimit
