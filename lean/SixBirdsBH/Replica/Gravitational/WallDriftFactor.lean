import SixBirdsBH.Replica.Gravitational.WallDriftResolvent

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)

variable {P Q : ℕ → ℝ} {R : ℝ}

open Polynomial.Chebyshev


include hl

theorem bg_growth : safeGrowth (oldBG lam) := by
  obtain ⟨s,hs,hb⟩ := on_seg
  have hc : Continuous (fun t : ℝ => oldWeight lam (2*π*t)) :=
    (old_weight_cont hl).comp (by fun_prop)
  obtain ⟨K,hK⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ((growth_exp (thinWall lam)).mul (growth_const K)).dominate ?_
  intro m
  rw [oldBG,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := exp (thinWall lam*(m+1:ℝ))*K) ?_).trans
    (by rw [probReal_univ,mul_one];exact le_abs_self _)
  filter_upwards [hb] with t ht
  rw [Real.norm_eq_abs,oldIntegrand]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_mul (wave_price hl m _) (hK t ht) (norm_nonneg _) (exp_pos _).le

open Polynomial in
theorem trace_factor {x : ℝ} (hx : bohrRawQProfile lam x ≠ 0) :
    deriv (bohrWardTraceMode lam m) x =
      ((m+1:ℝ)^2/4) * (bohrWardMode lam m x * bohrRawQProfile lam x) := by
  let a := bohrRawRadius lam
  have ha := (radius_pos hl).ne'
  have hn : (m+1:ℝ) ≠ 0 := by positivity
  have ht : HasDerivAt (fun z => (T ℝ ((m : ℤ)+1)).eval (z/a))
      (((T ℝ ((m : ℤ)+1)).derivative).eval (x/a)*(1/a)) x := by
    simpa only [Function.comp_def, id_eq] using
      (((T ℝ ((m : ℤ)+1)).hasDerivAt (x/a)).comp x ((hasDerivAt_id x).div_const a))
  unfold bohrWardTraceMode bohrWardMode
  unfold a at ht
  rw [ht.deriv,T_derivative_eq_U,eval_mul,eval_intCast,add_sub_cancel_right]
  push_cast
  field_simp <;> ring

theorem trace_second {x : ℝ} (hx : |x| ≤ bohrRawRadius lam) :
    deriv (deriv (bohrWardTraceMode lam m)) x = ((m+1:ℝ)^2/4) *
    (deriv (bohrWardMode lam m) x * bohrRawQProfile lam x +
     bohrWardMode lam m x * deriv (bohrRawQProfile lam) x) := by
  obtain ⟨R,C₀,C₁,CL,hr,hC₀,hC₁,hCL,hL,hφ⟩ := bohr_ward_native_envelopes hl
  have he : x ∈ Ioo (-R) R := abs_lt.mp (hx.trans_lt ((band_inside hl).trans hr))
  have hg := bohr_raw_q_profile_differentiable hl
  have hu : deriv (bohrWardTraceMode lam m) =ᶠ[𝓝 x]
      (fun z => ((m+1:ℝ)^2/4) * (bohrWardMode lam m z * bohrRawQProfile lam z)) := by
    filter_upwards [hg.continuous.continuousAt.eventually_ne
      (bohr_raw_q_profile_positive hl hx).ne'] with z hz
    exact trace_factor hl m hz
  rw [hu.deriv_eq]
  exact (((hφ m x he).1.mul (hg x).hasDerivAt).const_mul _).deriv

#print axioms bg_growth
#print axioms trace_factor
#print axioms trace_second
end SixBirdsBH.Replica.Gravitational.WallInverse
