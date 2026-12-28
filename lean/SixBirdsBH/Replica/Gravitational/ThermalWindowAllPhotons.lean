import SixBirdsBH.Replica.Gravitational.ThermalWindowExact

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Flow
variable (f : Flow H)

def first (x : H) (T : ℝ) := -(∫ s in (0:ℝ)..T, f.term x T f.W s)

omit [CompleteSpace H] in
theorem one_more {x : H} (hx : x ∈ f.vac) (hn : ‖x‖ = 1) (hs : s ∈ Set.Icc 0 T) :
    ‖f.term x T f.W s - f.term x T f.U s‖ ≤ 3 * |f.η|^2 * T := by
  let z := f.V (f.W s x)
  have he : z ∈ f.one := f.hit _ (f.sector x hx s)
  have hz : ‖z‖ ≤ 1 := (f.first_input hx s).trans_eq hn
  have hh : ∀ t, ‖f.V (f.W t z)‖ ≤ 3 := fun t =>
    (f.second_input he t).trans (by linarith)
  have hd := f.compare (.inr he) (sub_nonneg.mpr hs.2) hh
  rw [term,term,← smul_sub,norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,norm_sub_rev]
  exact (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans
    (by nlinarith [mul_nonneg (sq_nonneg |f.η|) hs.1])

theorem remainder {x : H} (hx : x ∈ f.vac) (hn : ‖x‖ = 1) (ht : 0 ≤ T) :
    ‖f.U T x - f.W T x - f.first x T‖ ≤ 3 * |f.η|^2 * T^2 := by
  have hb : ∀ s ∈ Set.uIoc 0 T, ‖f.term x T f.W s - f.term x T f.U s‖ ≤
      3 * |f.η|^2 * T := by
    rw [Set.uIoc_of_le ht]
    exact fun s hs => f.one_more hx hn (Set.Ioc_subset_Icc_self hs)
  have he := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have h1 : IntervalIntegrable (f.term x T f.W) volume 0 T := f.integrable x hx T f.W (by simp)
  have h2 : IntervalIntegrable (f.term x T f.U) volume 0 T := f.integrable x hx T f.U (by simp)
  rw [intervalIntegral.integral_sub h1 h2,f.duhamel hx,sub_zero,abs_of_nonneg ht,
    mul_assoc (3 * |f.η|^2),← sq] at he
  rw [first,show f.U T x - f.W T x - -(∫ s in (0:ℝ)..T, f.term x T f.W s) =
      (∫ s in (0:ℝ)..T, f.term x T f.W s) - (f.W T x - f.U T x) by abel]
  exact he

end Flow

#print axioms Flow.first
#print axioms Flow.one_more
#print axioms Flow.remainder
end SixBirdsBH.Replica.Gravitational.ThermalWindow
