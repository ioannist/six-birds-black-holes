import SixBirdsBH.Replica.Gravitational.FullLeadDelayIntegral

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap Real ComplexConjugate ContDiff

namespace Flow
variable {d : Gap} (p : Flow d E G)

/-- Weak field equation. The test vector in each polarization is
the actual one created on the bare outgoing vacuum row. -/
def test (i j : Atom) (a : Option Bool) (s r t : ℝ) :=
  ⟪p.born r t j true + p.born r t j false, p.line i a s r t⟫_ℂ

def integralAt (i j : Atom) (a : Option Bool) (s r t : ℝ) :=
  ∫ v in (0:ℝ)..t, d.correlation (t/r^2-v/r^2) * p.ordered i j a s r t v

/-- Exact (finite-coupling) dynamics on Fock space. The second
equation is the integrated vacuum CCR with a bounded intervening
spin. There is no energy-shell or asymptotic premise here. -/
structure Field : Prop where
  lower : p.Schrödinger
  upper : ∀ i j a s, 0 ≤ s → ∀ r > 0, ∀ t > s,
    HasDerivAt (p.amp i j a s r) ((-Complex.I / (r:ℂ)) * p.test i j a s r t) t
  pull : ∀ i j a s, 0 ≤ s → ∀ r > 0, ∀ t > s,
    p.test i j a s r t = (-Complex.I / (r:ℂ)) * p.integralAt i j a s r t

theorem retime (i j : Atom) (a : Option Bool) (s : ℝ) {r t : ℝ} (hr : 0 < r)
    (ht : 0 ≤ t) :
    (∫ u in Ioi 0, p.memory i j a s r t u) = (r^2)⁻¹ • p.integralAt i j a s r t := by
  let f := fun v => d.correlation (t/r^2-v/r^2) * p.ordered i j a s r t v
  have he (u : ℝ) :
      p.memory i j a s r t u =
        (Iio (t/r^2)).indicator (fun z => f (t-r^2*z)) u := by
    have hm : t-r^2*u ∈ Ioi (0:ℝ) ↔ u ∈ Iio (t/r^2) := by
      rw [mem_Ioi,mem_Iio,lt_div_iff₀ (by positivity),mul_comm u,sub_pos]
    by_cases h : u ∈ Iio (t/r^2)
    · rw [memory,delay,Set.indicator_of_mem (hm.mpr h),Set.indicator_of_mem h]
      unfold f
      rw [show t/r^2-(t-r^2*u)/r^2 = u by field_simp; ring]
    · rw [memory,delay,Set.indicator_of_notMem (mt hm.mp h),Set.indicator_of_notMem h,mul_zero]
  have hi := intervalIntegral.integral_comp_sub_mul (a := 0) (b := t/r^2)
    f (pow_pos hr 2).ne' t
  rw [mul_div_cancel₀ _ (pow_pos hr 2).ne',sub_self,mul_zero,sub_zero,
    intervalIntegral.integral_of_le (by positivity : 0 ≤ t/r^2),
    integral_Ioc_eq_integral_Ioo] at hi
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio]
  exact hi

theorem evolution (h : p.Field) (i j : Atom) (a : Option Bool) {s r t : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) (ht : s < t) :
    HasDerivAt (p.amp i j a s r) (-(∫ u in Ioi 0, p.memory i j a s r t u)) t := by
  have h' := h.upper i j a s hs r hr t ht
  rw [h.pull i j a s hs r hr t ht,← mul_assoc,← sq,div_pow,neg_sq,Complex.I_sq] at h'
  rw [p.retime i j a s hr (hs.trans ht.le),Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_pow,← neg_mul,← one_div,← neg_div]
  exact h'
end Flow

#print axioms Flow.Field
#print axioms Flow.retime
#print axioms Flow.evolution
end SixBirdsBH.Replica.Gravitational.FullLead
