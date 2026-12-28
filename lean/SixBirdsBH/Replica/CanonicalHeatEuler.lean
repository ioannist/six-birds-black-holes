import SixBirdsBH.Replica.CanonicalHeatSource
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! A trace Euler limit with a scalar energy shift. The moment
majorant is applied before the regulator limit. -/
noncomputable section
open Finset Filter
open scoped BigOperators Topology

namespace SixBirdsBH.Replica

def traceHeatSeries {A : Type*} [Ring A] [Algebra ℝ A] (τ : A →ₗ[ℝ] ℝ) (X : A) : ℝ :=
  ∑' k : ℕ, τ (X^k) / (k.factorial : ℝ)

/-- On every bounded realization of the same trace, the scalar moment
series equals the trace of the operator exponential. -/
theorem trace_heat_series_eq_exp {A B : Type*} [Ring A] [Algebra ℝ A]
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (τ : A →ₗ[ℝ] ℝ) (ev : A →ₐ[ℝ] B) (σ : B →L[ℝ] ℝ)
    (h : ∀ a, σ (ev a) = τ a) (X : A) :
    traceHeatSeries τ X = σ (NormedSpace.exp (ev X)) := by
  rw [NormedSpace.exp_eq_tsum ℝ, σ.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) (ev X))]
  unfold traceHeatSeries
  congr 1
  funext k
  rw [map_smul, ← map_pow, h, smul_eq_mul,div_eq_mul_inv,mul_comm]

private def heatEulerCoefficient (r : ℝ) (n k : ℕ) : ℝ :=
  (1-r/(n : ℝ))^(n-k) * (((n : ℝ)⁻¹)^k * (n.descFactorial k : ℝ))

private theorem heat_euler_coefficient_tendsto (r : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => heatEulerCoefficient r n k) atTop (𝓝 (Real.exp (-r))) := by
  let b (n : ℕ) := 1-r/(n : ℝ)
  have hc : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hc
  have hb : Tendsto b atTop (𝓝 1) := by
    simpa [b,div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hi.const_mul r)
  have h0 : ∀ᶠ n in atTop, 0 < b n := hb (lt_mem_nhds zero_lt_one)
  have he : Tendsto (fun n : ℕ => b n ^ n) atTop (𝓝 (Real.exp (-r))) := by
    simpa [b,sub_eq_add_neg,neg_div] using Real.tendsto_one_add_div_pow_exp (-r)
  have hf : Tendsto (fun n : ℕ => b n ^ (n-k)) atTop (𝓝 (Real.exp (-r))) := by
    have hg := he.div (hb.pow k) (by simp)
    simp only [one_pow,div_one] at hg
    apply hg.congr'
    filter_upwards [h0,eventually_ge_atTop k] with n hn hk
    rw [pow_sub₀ _ hn.ne' hk]
    rfl
  simpa only [heatEulerCoefficient,b,mul_one] using hf.mul (tendsto_normalized_descFactorial k)

private theorem heat_euler_coefficient_range (r : ℝ) (hr : 0 ≤ r) (n k : ℕ)
    (hn : 0 < n) (hrn : r ≤ (n : ℝ)) : heatEulerCoefficient r n k ∈ Set.Icc (0 : ℝ) 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb₀ : 0 ≤ 1-r/(n : ℝ) := sub_nonneg.mpr ((div_le_iff₀ hn').2 (by simpa using hrn))
  have hb₁ : 1-r/(n : ℝ) ≤ 1 := sub_le_self _ (div_nonneg hr hn'.le)
  have hd : (n.descFactorial k : ℝ) ≤ (n : ℝ)^k := by exact_mod_cast n.descFactorial_le_pow k
  have hc : ((n : ℝ)⁻¹)^k * (n : ℝ)^k = 1 := by rw [← mul_pow,inv_mul_cancel₀ hn'.ne',one_pow]
  have h := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ ((n : ℝ)⁻¹)^k)
  rw [hc] at h
  unfold heatEulerCoefficient
  exact ⟨by positivity, mul_le_one₀ (pow_le_one₀ hb₀ hb₁) (by positivity) h⟩

private theorem heat_euler_finite_sum {A : Type*} [Ring A] [Algebra ℝ A] (τ : A →ₗ[ℝ] ℝ)
    (X : A) (r : ℝ) (n : ℕ) :
    τ ((1+(n : ℝ)⁻¹ • (X - r • 1))^n) =
      ∑' k : ℕ, heatEulerCoefficient r n k * (τ (X^k)/(k.factorial : ℝ)) := by
  let s := 1-r/(n : ℝ)
  have h : (1 : A)+(n : ℝ)⁻¹ • (X-r • 1) = ((n : ℝ)⁻¹ • X) + algebraMap ℝ A s := by
    simp only [s,smul_sub,smul_smul,map_sub,map_one,div_eq_mul_inv,
      Algebra.algebraMap_eq_smul_one, mul_comm r ((n : ℝ)⁻¹)]
    abel
  have hc : Commute ((n : ℝ)⁻¹ • X) (algebraMap ℝ A s) :=
    (Algebra.commutes (A := A) s ((n : ℝ)⁻¹ • X)).symm
  rw [h,hc.add_pow n,map_sum,tsum_eq_sum (s := Finset.range (n+1))]
  · apply Finset.sum_congr rfl
    intro k _
    rw [smul_pow,← map_pow]
    simp only [Algebra.smul_mul_assoc]
    have he : (n.descFactorial k : ℝ) = (k.factorial : ℝ) * (n.choose k : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k
    unfold heatEulerCoefficient
    rw [he]
    have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hch : (↑(n.choose k) : A) = (n.choose k : ℝ) • (1 : A) := by
      rw [← map_natCast (algebraMap ℝ A),Algebra.algebraMap_eq_smul_one]
    rw [hch]
    simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,smul_smul,
      map_smul,smul_eq_mul]
    change (n : ℝ)⁻¹ ^ k * ((n.choose k : ℝ) * s^(n-k)) * τ (X^k) =
      s^(n-k) * (((n : ℝ)⁻¹)^k * ((k.factorial : ℝ)*(n.choose k : ℝ))) *
        (τ (X^k)/(k.factorial : ℝ))
    field_simp [hk]
  · intro k hk
    have hn : n < k := by simpa [Finset.mem_range,Nat.lt_succ_iff] using hk
    simp [heatEulerCoefficient,Nat.descFactorial_of_lt hn]

/-- At fixed regulator Euler's trace formula is valid under an
absolutely summable moment budget. The shift is taken inside the same
noncommutative generator. -/
theorem trace_heat_euler_limit {A : Type*} [Ring A] [Algebra ℝ A] (τ : A →ₗ[ℝ] ℝ)
    (X : A) (r : ℝ) (hr : 0 ≤ r) (hS : Summable (fun k : ℕ => τ (X^k)/(k.factorial : ℝ))) :
    Tendsto (fun n : ℕ => τ ((1+(n : ℝ)⁻¹ • (X-r • 1))^n)) atTop
      (𝓝 (Real.exp (-r)*traceHeatSeries τ X)) := by
  simp_rw [heat_euler_finite_sum]
  unfold traceHeatSeries
  rw [← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence hS.norm
    (fun k => (heat_euler_coefficient_tendsto r k).mul_const _) ?_
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), (tendsto_atTop.mp hcast r)] with n hn hrn k
  have hc := heat_euler_coefficient_range r hr n k hn hrn
  rw [norm_mul,Real.norm_of_nonneg hc.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hc.2

private theorem trace_power_two_tangent {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A]
    (τ : A →ₗ[ℝ] ℝ) (hτ : ∀ a, 0 ≤ τ (star a*a)) (Z : A) (hZ : IsSelfAdjoint Z) (m : ℕ) :
    τ 1 + (2 : ℝ)^m * τ Z ≤ τ ((1+Z)^(2^m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let T := (1+Z)^((2 : ℕ)^m)
    have hbase : IsSelfAdjoint (1+Z) := by
      change star (1+Z) = _
      simp [hZ.star_eq]
    have hT : IsSelfAdjoint T := hbase.pow _
    have hpos := hτ (T-1)
    rw [star_sub, hT.star_eq,star_one] at hpos
    have he : (T-1)*(T-1) = T^2-T-T+1 := by noncomm_ring
    rw [he,map_add,map_sub,map_sub] at hpos
    change τ 1 + (2 : ℝ)^m * τ Z ≤ τ T at ih
    rw [pow_succ (2 : ℕ) m,pow_mul,pow_succ (2 : ℝ) m]
    change τ 1 + (2 : ℝ)^m * 2 * τ Z ≤ τ (T^2)
    linarith

/-- A square tilt of the tracial state yields an exact exponential
lower bound through its Euler polynomials. -/
theorem trace_euler_square_tilt {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A]
    (τ : A →ₗ[ℝ] ℝ) (hτ : ∀ a, 0 ≤ τ (star a*a)) (hcyc : ∀ a b, τ (a*b) = τ (b*a))
    (W S : A) (hW : ∀ r : ℝ, IsSelfAdjoint (r • W)) (hS : IsSelfAdjoint S)
    (h₂ : τ (S^2) = 2) (h₄ : τ (S^4) ≤ 10) (hmean : 0 ≤ τ (S^2*W))
    (hscale : IsSelfAdjoint ((1/5 : ℝ) • S^2)) (m : ℕ) :
    (2/5 : ℝ) ≤ τ ((1+((2^(m+1) : ℕ) : ℝ)⁻¹ • W)^(2^(m+1))) := by
  let D : ℝ := ((2^(m+1) : ℕ) : ℝ)⁻¹
  let E := (1+D • W)^((2 : ℕ)^m)
  let ψ := τ.comp (LinearMap.mulLeftRight ℝ (star S,S))
  have hp (a : A) : 0 ≤ ψ (star a*a) := by
    change 0 ≤ τ (star S*(star a*a)*S)
    simpa [StarMul.star_mul,mul_assoc] using hτ (a*S)
  have hψ₀ : ψ 1 = 2 := by
    change τ (star S*1*S) = 2
    simpa [hS.star_eq,pow_two] using h₂
  have hψW : 0 ≤ ψ W := by
    change 0 ≤ τ (star S*W*S)
    rw [hS.star_eq,hcyc (S*W) S, ← mul_assoc,pow_two] at *
    exact hmean
  have hψD : 0 ≤ ψ (D • W) := by
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg (by dsimp [D]; positivity) hψW
  have he := trace_power_two_tangent ψ hp (D • W) (hW D) m
  have hbase : IsSelfAdjoint (1+D • W) := by
    change star (1+D • W) = _
    simp [(hW D).star_eq]
  have hE : IsSelfAdjoint E := hbase.pow _
  have hPE : 2 ≤ τ (S^2*E) := by
    have he' : ψ 1 + (2 : ℝ)^m * ψ (D • W) ≤ ψ E := he
    have hp' : ψ E = τ (S^2*E) := by
      change τ (star S*E*S) = _
      rw [hS.star_eq,hcyc (S*E) S, ← mul_assoc,pow_two]
    rw [hψ₀,hp'] at he'
    linarith [mul_nonneg (by positivity : 0 ≤ (2 : ℝ)^m) hψD]
  have hh := hτ (E-(1/5 : ℝ) • S^2)
  rw [star_sub,hE.star_eq,hscale.star_eq] at hh
  have hpoly :
      (E-(1/5 : ℝ) • S^2)*(E-(1/5 : ℝ) • S^2) =
        E^2-(1/5 : ℝ) • (E*S^2)-(1/5 : ℝ) • (S^2*E)+(1/25 : ℝ) • S^4 := by
    have hss : S^2*S^2 = S^4 := (pow_add S 2 2).symm
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_sub,mul_smul_comm,mul_smul_comm,
      smul_sub,smul_smul,hss,pow_two E]
    norm_num
    abel
  rw [hpoly,map_add,map_sub,map_sub,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    hcyc E (S^2)] at hh
  rw [pow_succ (2 : ℕ) m,pow_mul]
  change (2/5 : ℝ) ≤ τ (E^2)
  linarith

#print axioms trace_heat_euler_limit
#print axioms trace_euler_square_tilt
#print axioms trace_heat_series_eq_exp

end SixBirdsBH.Replica
