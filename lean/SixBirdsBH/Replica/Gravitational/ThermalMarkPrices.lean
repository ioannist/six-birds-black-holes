import SixBirdsBH.Replica.Gravitational.ThermalMarkFibres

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
variable {κ x y s a : ℝ} {i : ℕ} {ι : Type*} {l : Filter ι} {m S X Y : ι → ℝ}
variable {z : ℝ≥0∞} {q p : ℝ}

theorem rate_pos (μ : ℝ) : 0 < rate μ := exp_pos _
theorem rate_one (h : 0 ≤ μ) : rate μ ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem poly_rate (C : ℝ) (n : ℕ) :
    Tendsto (fun μ : ℝ => C*μ^n*rate μ) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) (π^2) (by positivity)).const_mul C
  simpa only [Real.rpow_natCast,mul_zero,rate,neg_mul,mul_assoc] using ht

theorem shrink (hm : 100 ≤ μ) (hc : 0 ≤ a) (hv : a*rate μ ≤ 1) :
    vol μ * (a * exp (-(6*π^2*μ))) ≤ (rate μ)^4 := by
  apply (mul_le_mul_of_nonneg_right (vol_upper hm) (by positivity)).trans
  calc
    _ = a * rate μ * (rate μ)^4 := by
      conv_rhs => rw [rate,← Real.exp_nat_mul,mul_assoc,← exp_add]
      rw [mul_left_comm,← exp_add]; congr 2;push_cast;ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hv

theorem all_prices (κ : ℝ) (hk : 0 < κ) :
    ∀ᶠ μ in atTop, ∀ z, globalAtom κ μ z → z ≤ ENNReal.ofReal ((rate μ)^4) := by
  filter_upwards [eventually_ge_atTop (100:ℝ),
    (poly_rate (capPrice κ) 2).eventually (gt_mem_nhds zero_lt_one)] with μ hm ha
  have hc := C_pos hk
  intro z hz
  obtain ⟨u,ν,d,ψ,hu,hv,hn,hd,rfl⟩ := hz
  apply (tagged_le hk (by linarith : 1 ≤ μ) hu ν hv _ hn d hd ψ).trans
  apply ENNReal.ofReal_le_ofReal
  convert shrink hm (show 0 ≤ capPrice κ*μ^2 by positivity) (le_of_lt ha) using 1
  ring

def Cheap (μ : ℝ) :=
  ∀ a u h y x φ : ℝ, 2 ≤ a → 3*π*μ ≤ h → 3*π*μ ≤ x →
    vol μ * ‖Racah a u h y x φ‖ ≤ rate μ

theorem cheap : ∀ᶠ μ in atTop, Cheap μ := by
  filter_upwards [eventually_ge_atTop (100:ℝ),
    (rate_zero.const_mul (2*π^2)).eventually
      (gt_mem_nhds (show (2:ℝ)*π^2*0 < 1 by simp))] with μ hm hp
  intro a u h y x φ ha hh hx
  have hv := vol_pos (show 0 < μ by linarith)
  have he : exp (-π*diag u h y x) ≤ exp (-(6*π^2*μ)) := by
    apply exp_le_exp.mpr
    have hu : 6*π*μ ≤ diag u h y x := by unfold diag;linarith [le_max_right (u+y) (h+x)]
    nlinarith [mul_le_mul_of_nonneg_left hu pi_pos.le]
  have hw := (whole ha u h y x φ).2.trans (mul_le_mul_of_nonneg_left he (by positivity))
  apply (mul_le_mul_of_nonneg_left hw hv.le).trans
  apply (shrink hm (by positivity : 0 ≤ 2*π^2) (le_of_lt hp)).trans
  exact pow_le_of_le_one (rate_pos μ).le (rate_one (by linarith)) (by decide)

theorem swap_price (h : Cheap μ) (hz : swapAtom μ z) : z ≤ ENNReal.ofReal (rate μ) := by
  obtain ⟨u,v,y,x,φ,hv,hx,rfl⟩ := hz
  exact ENNReal.ofReal_le_ofReal (h 2 u v y x φ le_rfl hv hx)

theorem fresh_price (hm : 0 < μ) (h : Cheap μ) (hf : Level κ μ 1)
    (hz : localAtom κ μ z) : z ≤ ENNReal.ofReal (2*(rate μ)^2) := by
  obtain ⟨i,u,v,x,y,a,φ,hi,hu,hv,hx,hy,ha,rfl⟩ := hz
  have he := (abs_le.mp (hf i hi x hx y hy)).2
  have hv' := vol_pos hm
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (by linarith)
    (pow_le_pow_left₀ (by positivity) (h a u v y x φ ha hv (hi _ hx).1) 2) (sq_nonneg _) (by norm_num))

#print axioms rate_pos
#print axioms rate_one
#print axioms poly_rate
#print axioms shrink
#print axioms all_prices
#print axioms Cheap
#print axioms cheap
#print axioms swap_price
#print axioms fresh_price
end SixBirdsBH.Replica.Gravitational.ThermalMark
