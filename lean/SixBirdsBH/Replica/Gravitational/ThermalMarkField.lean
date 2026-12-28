import SixBirdsBH.Replica.Gravitational.ThermalMarkBody

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def weight (ω : ℝ) := 4 * ω * exp (-(2*ω))
theorem normalized : ∫ ω in Set.Ioi (0:ℝ), weight ω = 1 := by
  have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 2) (by norm_num) (by norm_num)
  rw [show (2:ℝ)-1 = 1 by norm_num] at hh
  simp only [Real.rpow_one] at hh
  simp only [weight,mul_assoc]
  rw [integral_const_mul,hh,Real.rpow_two,Real.Gamma_two]
  norm_num

/-- Kept-on evolution. The annihilator identity is tested on the physical
profile itself. The vector derivative involves the exact full propagator
on *both* sides. No number moment is assumed. -/
structure Field {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {α : ℝ} {g : Grades H} {m : Meter g α} (b : Body m)
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  q : ℝ
  vac : Submodule ℂ H
  U : ℝ → H ≃ₗᵢ[ℂ] H
  zero : ∀ x, U 0 x = x
  normB : ∀ x, ‖(b.L+b.R) x‖ ≤ ‖x‖
  packet : F
  flow : ℝ → F ≃ₗᵢ[ℂ] F
  profile : ‖packet‖^2 = ∫ ω in Set.Ioi (0:ℝ), weight ω
  a : ℝ → H → H
  create : ℝ → H → H
  ccr : ∀ x ∈ vac, ∀ t, ‖create t x‖^2 = ‖a t x‖^2 + ‖packet‖^2 * ‖U t x‖^2
  pull : ∀ x ∈ vac, ∀ t, a t x = (-Complex.I * q) •
    ∫ s in (0:ℝ)..t, inner ℂ packet (flow (s-t) packet) • U (t-s) ((b.L+b.R) (U s x))
  path : ∀ x ∈ vac, ∀ T s : ℝ,
    HasDerivAt (fun r => U (T-r) (m.T (U r x)))
      ((-Complex.I * q) • U (T-s) (bracket m.T (b.L+b.R) (a s x + create s x))) s

namespace Field
variable {α : ℝ} {g : Grades H} {x : H} {m : Meter g α} {b : Body m}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (w : Field b F)

theorem one : ‖w.packet‖ = 1 := by
  have hh := w.profile.trans normalized
  nlinarith [norm_nonneg w.packet]

theorem annihilation (hx : x ∈ w.vac) (ht : 0 ≤ t) :
    ‖w.a t x‖ ≤ |w.q| *t*‖x‖ := by
  rw [w.pull x hx,norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,mul_assoc,mul_comm t]
  conv_rhs => rw [show t = |t-0| by rw [sub_zero,abs_of_nonneg ht]]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s _
  rw [norm_smul,LinearIsometryEquiv.norm_map]
  have hi := norm_inner_le_norm (𝕜 := ℂ) w.packet (w.flow (s-t) w.packet)
  rw [LinearIsometryEquiv.norm_map,w.one,one_mul] at hi
  exact (mul_le_of_le_one_left (norm_nonneg _) hi).trans ((w.normB _).trans
    (LinearIsometryEquiv.norm_map _ _).le)

theorem noise (hx : x ∈ w.vac) (ht : 0 ≤ t) :
    ‖w.a t x + w.create t x‖ ≤ (1+2*|w.q| *t)*‖x‖ := by
  have hi := w.ccr x hx t
  rw [w.one,LinearIsometryEquiv.norm_map] at hi
  have hc : ‖w.create t x‖ ≤ ‖w.a t x‖ + ‖x‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [mul_nonneg (norm_nonneg (w.a t x)) (norm_nonneg x)]
  exact (norm_add_le _ _).trans (by linarith [w.annihilation hx ht,hc])
end Field

#print axioms weight
#print axioms normalized
#print axioms Field.one
#print axioms Field.annihilation
#print axioms Field.noise
end SixBirdsBH.Replica.Gravitational.ThermalMark
