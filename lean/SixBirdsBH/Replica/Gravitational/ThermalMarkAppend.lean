import SixBirdsBH.Replica.Gravitational.ThermalMarkHeat

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open ThermalWindow
variable {x y u h s a b d φ κ β C : ℝ}

theorem one_integral (hp : 0 < μ) (hc : 0 ≤ C) :
    (∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (C * exp (-μ⁻¹*t))) =
        ENNReal.ofReal (C*μ) := by
  have hn := neg_neg_of_pos (inv_pos.mpr hp)
  have he := (integrableOn_exp_mul_Ioi hn 0).const_mul C
  have he' : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi 0), 0 ≤ C * exp (-μ⁻¹*t) :=
    Eventually.of_forall fun _ => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal he he',integral_const_mul,
    integral_exp_mul_Ioi hn]
  simp

/-- All incoming and outgoing momenta for a distinguished append with
arbitrary old primary and arbitrary native unit phase. -/
def append (a u h κ μ : ℝ) (ψ : ℝ → ℝ → ℝ) :=
  ∫⁻ x in Set.Ioi (0:ℝ), ∫⁻ y in Set.Ioi (0:ℝ),
    ENNReal.ofReal (density2 a u h κ μ x y (ψ x y))

theorem append_le (ha : 2 ≤ a) (hk : 0 < κ) (hm : 1 ≤ μ) (u h : ℝ)
    (ψ : ℝ → ℝ → ℝ) :
    append a u h κ μ ψ ≤ ENNReal.ofReal (capPrice κ * exp (-π*(u+h)) * μ^2) := by
  have hp := one_pos.trans_le hm
  let c := capPrice κ * exp (-π*(u+h))
  have hc : 0 < c := mul_pos (C_pos hk) (exp_pos _)
  rw [show capPrice κ * exp (-π*(u+h)) * μ^2 = c * μ * μ by unfold c;ring,
    ← one_integral hp (mul_pos hc hp).le]
  refine setLIntegral_mono' measurableSet_Ioi (fun x hx => ?_)
  rw [mul_right_comm c μ,← one_integral hp (by positivity)]
  exact setLIntegral_mono' measurableSet_Ioi (fun y hy =>
    ENNReal.ofReal_le_ofReal (occupied ha hk hm (le_of_lt hx) (le_of_lt hy) u h (ψ x y)))

/-- Last integration with the true spectral measure restricted to J.
No old primary is introduced in the vacuum alternative. -/
def tagged (κ μ u : ℝ) (δ : Option ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (h : ℝ) :=
  match δ with
  | none => ENNReal.ofReal (vertex κ μ u h)
  | some a => append a u h κ μ (ψ h)

theorem tagged_le (hk : 0 < κ) (hm : 1 ≤ μ) (hu : 3*π*μ ≤ u)
    (ν : Measure ℝ) (hv : ∀ᵐ t ∂ν, 3*π*μ ≤ t) (v : ℝ) (hn : ν Set.univ = ENNReal.ofReal v)
    (d : Option ℝ) (hd : ∀ z ∈ d, 2 ≤ z) (ψ : ℝ → ℝ → ℝ → ℝ) :
    ∫⁻ h, tagged κ μ u d ψ h ∂ν ≤ ENNReal.ofReal
      (capPrice κ * exp (-(6*π^2*μ)) * μ^2 * v) := by
  have hp := one_pos.trans_le hm
  have hc := C_pos hk
  rw [ENNReal.ofReal_mul (by positivity),← hn,← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [hv] with h hh
  have he : exp (-π*(u+h)) ≤ exp (-(6*π^2*μ)) := by
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hu pi_pos.le, mul_le_mul_of_nonneg_left hh pi_pos.le]
  cases d with
  | none =>
    apply ENNReal.ofReal_le_ofReal
    apply (vacant hk hm (by nlinarith [pi_pos] : 0 ≤ u) (by nlinarith [pi_pos] : 0 ≤ h)).trans
    apply (mul_le_mul_of_nonneg_left he hc.le).trans
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm)
  | some a =>
    exact (append_le (hd a rfl) hk hm u h _).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc.le) (sq_nonneg _)))

#print axioms one_integral
#print axioms append
#print axioms append_le
#print axioms tagged
#print axioms tagged_le
end SixBirdsBH.Replica.Gravitational.ThermalMark
