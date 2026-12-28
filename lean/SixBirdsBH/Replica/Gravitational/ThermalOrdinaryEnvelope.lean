import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryKernel

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalOrdinary
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
open ThermalMark ThermalWindow
variable {x y u h s a b d φ κ β C R q : ℝ}
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def rate (κ β μ s t : ℝ) :=
  (2*β*μ*sinh (2*π*t)/π^2) * vertex κ μ s t

def envelope (κ β : ℝ) :=
  β/π^2 * ((1+2*π)^2/(16/κ^2)^2 * (8:ℕ).factorial * exp (1+8/(κ/2)))

theorem envelope_pos (hk : 0 < κ) (hb : 0 < β) : 0 < envelope κ β := by
  unfold envelope; positivity

theorem rate_nonneg (hk : 0 < κ) (hb : 0 < β) (hm : 0 < μ) (ht : 0 ≤ t) (s : ℝ) :
    0 ≤ rate κ β μ s t := by
  refine mul_nonneg ?_ (vertex_pos hk hm s t).le
  have ha := sinh_nonneg_iff.mpr (show 0 ≤ 2*π*t by positivity)
  positivity

theorem exp_pair (hs : 0 ≤ s) (ht : 0 ≤ t) :
    2*sinh (2*π*t)*quartet s t ≤ (1+2*π)^2*(1+s+t)^8 := by
  have hg : G (s-t) = G |s-t| := by
    rcases le_total s t with h|h
    · rw [abs_of_nonpos (by linarith : s-t ≤ 0),evenG]
    rw [abs_of_nonneg (by linarith : 0 ≤ s-t)]
  have he : |s-t| ≤ s+t := abs_le.mpr ⟨by linarith, by linarith⟩
  have hl := G_upper (show 0 ≤ s+t by positivity)
  have hh := G_upper (abs_nonneg (s-t))
  have hd : 2*sinh (2*π*t) ≤ exp (2*π*t) := by
    rw [sinh_eq]; linarith [exp_pos (-(2*π*t))]
  have hw : 0 ≤ quartet s t := div_nonneg (mul_nonneg (G_pos _).le (G_pos _).le) (by norm_num)
  apply (mul_le_mul_of_nonneg_right hd hw).trans
  unfold quartet
  rw [hg]
  apply (mul_le_mul_of_nonneg_left ((div_le_self (mul_nonneg (G_pos _).le
    (G_pos _).le) (by norm_num : (1:ℝ) ≤ 6)).trans
      (mul_le_mul hl hh (G_pos _).le (by positivity))) (exp_pos _).le).trans
  rw [show 1+(s+t) = 1+s+t by ring]
  calc
    _ = (1+2*π)^2*((1+s+t)^3*(1+|s-t|)^3) *
          exp (2*π*t + -π*(s+t) + -π*|s-t|) := by rw [exp_add,exp_add];ring
    _ ≤ (1+2*π)^2*((1+s+t)^3*(1+s+t)^3) := by
      have hw : 2*π*t + -π*(s+t) + -π*|s-t| ≤ 0 := by
        linarith [mul_le_mul_of_nonneg_left (neg_le_abs (s-t)) pi_pos.le]
      apply (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr hw)).trans
      gcongr (1+2*π)^2*((1+s+t)^3*?_ ^3);linarith
    _ ≤ _ := by rw [←pow_add];gcongr <;> linarith

theorem rate_bound (hk : 0 < κ) (hb : 0 < β) (hm : 1 ≤ μ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    rate κ β μ s t ≤ envelope κ β * μ * exp (heat (κ/2) μ s t) := by
  have hp := one_pos.trans_le hm
  have hc : 0 < normalizer κ μ := lt_of_lt_of_le (by positivity) (norm_lower hk hp)
  have he (z : ℝ) (hz : 0 ≤ z) : exp (-μ⁻¹*z) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hz)
  have hw := (poly (half_pos hk) hm hs ht).trans ((mul_le_of_le_one_right
    (by positivity) (he t ht)).trans (mul_le_of_le_one_right (by positivity) (he s hs)))
  have hh := div_le_div_of_nonneg_left (sq_nonneg (1+2*π))
    (show 0 < (16/κ^2*μ^4)^2 by positivity)
    (pow_le_pow_left₀ (by positivity) (norm_lower hk hp) 2)
  calc
    _ = β/π^2 * (2*sinh (2*π*t)*quartet s t / normalizer κ μ ^2 *
        exp (heat (κ/2) μ s t)) * μ * exp (heat (κ/2) μ s t) := by
      rw [rate,vertex,show heat κ μ s t = heat (κ/2) μ s t + heat (κ/2) μ s t by
        unfold heat;ring,exp_add];ring
    _ ≤ β/π^2 * ((1+2*π)^2/normalizer κ μ ^2 *
        ((1+s+t)^8 * exp (heat (κ/2) μ s t))) * μ * exp (heat (κ/2) μ s t) := by
      rw [← mul_assoc ((1+2*π)^2/normalizer κ μ ^2),div_mul_eq_mul_div ((1+2*π)^2)]
      gcongr β/π^2 * (?_ / normalizer κ μ ^2 * exp (heat (κ/2) μ s t)) * μ * exp (heat (κ/2) μ s t)
      exact exp_pair hs ht
    _ ≤ β/π^2 * _ * μ * exp (heat (κ/2) μ s t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul hh hw (by positivity) (by positivity))
          (by positivity)) hp.le) (by positivity)
    _ = _ := by unfold envelope;field_simp

theorem rate_flat (hk : 0 < κ) (hb : 0 < β) (hm : 1 ≤ μ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) : rate κ β μ s t ≤ envelope κ β * μ := by
  have hp := one_pos.trans_le hm
  have he := envelope_pos hk hb
  apply (rate_bound hk hb hm hs ht).trans
  apply mul_le_of_le_one_right (by positivity)
  rw [exp_le_one_iff,heat]
  exact neg_nonpos.mpr (by positivity)

#print axioms rate
#print axioms envelope
#print axioms envelope_pos
#print axioms rate_nonneg
#print axioms exp_pair
#print axioms rate_bound
#print axioms rate_flat
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
