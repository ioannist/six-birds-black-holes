import SixBirdsBH.Replica.CanonicalHalfHeatWordOrder
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! The two-insertion series as the ordered Duhamel integral. The
dimensionless separation is the physical separation divided by β. -/
noncomputable section
open Finset MeasureTheory Set
open scoped BigOperators ENNReal

namespace SixBirdsBH.Replica

private def halfDuhamelFree (lam β Φ : ℝ) : SynchronizedAlgebra 3 :=
  (β*Real.sqrt (1-canonicalHeatQ lam)/(4*Φ*lam^2)) • (FreeAlgebra.ι ℝ 0+FreeAlgebra.ι ℝ 1)

private def halfDuhamelMatter (lam β : ℝ) : SynchronizedAlgebra 3 :=
  (-β*canonicalHeatInteractionScale lam (1/2)) • FreeAlgebra.ι ℝ 2

def halfDuhamelMoment (lam β Φ : ℝ) (r j : ℕ) : ℝ :=
  let U := halfDuhamelFree lam β Φ
  let V := halfDuhamelMatter lam β
  canonicalHeatTrace lam (1/2) (U^r*V*U^j*V)

theorem half_duhamel_moment_nonneg (lam β Φ : ℝ)
    (hlam : 0 < lam) (hβ : 0 < β) (hΦ : 0 < Φ) (r j : ℕ) :
    0 ≤ halfDuhamelMoment lam β Φ r j := by
  let b := β*Real.sqrt (1-canonicalHeatQ lam)/(4*Φ*lam^2)
  let c := -β*canonicalHeatInteractionScale lam (1/2)
  let Y : SynchronizedAlgebra 3 := FreeAlgebra.ι ℝ 2
  let inBank (i : Fin 2) : Fin 3 := i.castSucc
  let A (i : Fin 2) : SynchronizedAlgebra 3 := FreeAlgebra.ι ℝ (inBank i)
  let U := A 0+A 1
  let τ := canonicalHeatTrace lam (1/2)
  have he (n : ℕ) : U^n = ∑ l : Fin n → Fin 2, orderedFactors (fun k => A (l k)) := by
    have hu : U = ∑ i : Fin 2, A i := by simp [U,Fin.sum_univ_two]
    have hn : U^n = orderedFactors (fun _ : Fin n => ∑ i : Fin 2, A i) := by
      simp [orderedFactors,hu]
    rw [hn,product_of_position_sums]
  have hscalar : (b • U)^r*(c • Y)*(b • U)^j*(c • Y) =
      (b^r*b^j*c^2) • (U^r*Y*U^j*Y) := by
    simp only [smul_pow,smul_mul_assoc,mul_smul_comm,smul_smul]
    congr 1
    ring
  change 0 ≤ τ ((b • U)^r*(c • Y)*(b • U)^j*(c • Y))
  rw [hscalar,map_smul,smul_eq_mul]
  apply mul_nonneg (by dsimp [b]; positivity)
  rw [he r,he j,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,map_sum]
  apply Finset.sum_nonneg
  intro l _
  rw [Finset.mul_sum,Finset.sum_mul,map_sum]
  apply Finset.sum_nonneg
  intro m _
  have hw :
      orderedFactors (fun k => A (l k))*Y*orderedFactors (fun k => A (m k))*Y =
        synchronizedPolynomialWord ((List.ofFn (inBank ∘ l))++[2]++(List.ofFn (inBank ∘ m))++[2]) := by
    simp [synchronizedPolynomialWord,orderedFactors,List.map_append,List.prod_append,List.map_ofFn,
      A,Y,Function.comp_def,mul_assoc]
  rw [hw]
  exact synchronized_trace_word_nonneg _ (fun i j =>
    (canonical_heat_crossing_range lam (1/2) hlam (by norm_num) i j).1) _

private theorem unit_beta_polynomial (r j : ℕ) :
    (∫ u : ℝ in (0)..1, u^j*(1-u)^(r+1)) =
      (j.factorial : ℝ)*((r+1).factorial : ℝ)/((r+j+2).factorial : ℝ) := by
  have hb := Complex.betaIntegral_eq_Gamma_mul_div ((j : ℂ)+1) ((r+1 : ℕ)+1 : ℂ)
    (by simp; positivity) (by simp; positivity)
  have hv : ((r+1 : ℕ)+1 : ℂ)-1 = ((r+1 : ℕ) : ℂ) := by ring
  have hs : (j : ℂ)+1+((r+1 : ℕ)+1 : ℂ) = ((r+j+2 : ℕ) : ℂ)+1 := by push_cast; ring
  rw [hs,Complex.Gamma_nat_eq_factorial,Complex.Gamma_nat_eq_factorial,Complex.Gamma_nat_eq_factorial] at hb
  unfold Complex.betaIntegral at hb
  rw [add_sub_cancel_right,hv] at hb
  simp only [Complex.cpow_natCast] at hb
  have hcast (u : ℝ) : (u : ℂ)^j*(1-(u : ℂ))^(r+1) =
      Complex.ofReal (u^j*(1-u)^(r+1)) := by push_cast; rfl
  simp_rw [hcast,intervalIntegral.integral_ofReal] at hb
  have hr : Complex.ofReal (∫ u : ℝ in (0)..1, u^j*(1-u)^(r+1)) =
      Complex.ofReal ((j.factorial : ℝ)*((r+1).factorial : ℝ)/((r+j+2).factorial : ℝ)) := by
    simpa only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast] using hb
  exact Complex.ofReal_injective hr

def halfDuhamelTerm (lam β Φ : ℝ) (r j : ℕ) (u : ℝ) : ℝ :=
  (u^j*(1-u)^(r+1)) * (halfDuhamelMoment lam β Φ r j /
    ((r.factorial : ℝ)*(j.factorial : ℝ)))

private theorem half_duhamel_term_integral (lam β Φ : ℝ)
    (hlam : 0 < lam) (hβ : 0 < β) (hΦ : 0 < Φ) (r j : ℕ) :
    (∫⁻ u in Icc (0 : ℝ) 1, ENNReal.ofReal (halfDuhamelTerm lam β Φ r j u)) =
      ENNReal.ofReal (((r+1 : ℕ) : ℝ)*halfDuhamelMoment lam β Φ r j/((r+j+2).factorial : ℝ)) := by
  have hM := half_duhamel_moment_nonneg lam β Φ hlam hβ hΦ r j
  have hcont : Continuous (halfDuhamelTerm lam β Φ r j) := by unfold halfDuhamelTerm; fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hcont.continuousOn.integrableOn_compact isCompact_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono fun u hu => by
      unfold halfDuhamelTerm
      exact mul_nonneg (mul_nonneg (pow_nonneg hu.1 _) (pow_nonneg (sub_nonneg.mpr hu.2) _))
        (div_nonneg hM (by positivity))),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  unfold halfDuhamelTerm
  rw [intervalIntegral.integral_mul_const,unit_beta_polynomial,Nat.factorial_succ,Nat.cast_mul]
  congr 1
  field_simp [show (r.factorial : ℝ) ≠ 0 by positivity,show (j.factorial : ℝ) ≠ 0 by positivity]

private def sumPairEquiv : (ℕ × ℕ) ≃ (Σ n : ℕ, Fin (n+1)) where
  toFun p := ⟨p.1+p.2,⟨p.2,by omega⟩⟩
  invFun p := (p.1-p.2.val,p.2.val)
  left_inv p := by simp
  right_inv := by
    rintro ⟨n,j⟩
    change (⟨n-j.val+j.val,⟨j.val,_⟩⟩ : Σ n : ℕ, Fin (n+1)) = ⟨n,j⟩
    have h : n-j.val+j.val = n := by have := j.isLt; omega
    exact Sigma.ext h ((Fin.heq_ext_iff (congrArg (· + 1) h)).mpr rfl)

/-- Exact positive Duhamel coefficient on the original synchronized
source, with the original squared edge calibration. -/
theorem canonical_half_second_eq_duhamel (lam β Φ : ℝ)
    (hlam : 0 < lam) (hβ : 0 < β) (hΦ : 0 < Φ) :
    ENNReal.ofReal (canonicalHalfTwoInsertion lam β Φ) =
      ENNReal.ofReal (Real.exp (-β/(Φ*lam^2))/(canonicalHeatEdgeFactor lam)^2) *
        ∫⁻ u in Icc (0 : ℝ) 1, ∑' p : ℕ × ℕ, ENNReal.ofReal (halfDuhamelTerm lam β Φ p.1 p.2 u) := by
  let a (k : ℕ) := halfInsertionPower lam β Φ 1 k/(k.factorial : ℝ)
  have ha (k : ℕ) : 0 ≤ a k := by
    unfold a halfInsertionPower
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro l _
    exact synchronized_trace_weighted_word_nonneg _ (fun i j =>
      (canonical_heat_crossing_range lam (1/2) hlam (by norm_num) i j).1) _ _
  have hs : Summable a := canonical_half_insertion_summable lam β Φ 1 hlam
  have hscale : 0 ≤ Real.exp (-β/(Φ*lam^2))/(canonicalHeatEdgeFactor lam)^2 := by positivity
  unfold canonicalHalfTwoInsertion
  change ENNReal.ofReal ((Real.exp (-β/(Φ*lam^2))/(canonicalHeatEdgeFactor lam)^2)*∑' k, a k) = _
  rw [ENNReal.ofReal_mul hscale,ENNReal.ofReal_tsum_of_nonneg ha hs]
  congr 1
  rw [lintegral_tsum (fun p => by
    have hcont : Continuous (halfDuhamelTerm lam β Φ p.1 p.2) := by
      unfold halfDuhamelTerm
      fun_prop
    exact hcont.measurable.ennreal_ofReal.aemeasurable)]
  simp_rw [half_duhamel_term_integral lam β Φ hlam hβ hΦ]
  let F (r j : ℕ) := ENNReal.ofReal (((r+1 : ℕ) : ℝ)*halfDuhamelMoment lam β Φ r j/
    ((r+j+2).factorial : ℝ))
  change (∑' k, ENNReal.ofReal (a k)) = ∑' p : ℕ × ℕ, F p.1 p.2
  have hzero : ENNReal.ofReal (a 0) = 0 := by
    simp [a,half_insertion_power_lt_two lam β Φ 1 0 (by decide)]
  have hone : ENNReal.ofReal (a 1) = 0 := by
    simp [a,half_insertion_power_lt_two lam β Φ 1 1 (by decide)]
  have hshift : (∑' k, ENNReal.ofReal (a k)) = ∑' k : ℕ, ENNReal.ofReal (a (k+2)) := by
    rw [tsum_eq_zero_add' ENNReal.summable,tsum_eq_zero_add' ENNReal.summable]
    simp only [hzero,hone,zero_add]
  rw [hshift, ← sumPairEquiv.symm.tsum_eq (fun p : ℕ × ℕ => F p.1 p.2),ENNReal.tsum_sigma']
  congr 1
  funext n
  rw [tsum_fintype]
  change ENNReal.ofReal (a (n+2)) = ∑ j : Fin (n+1), F (n-j.val) j.val
  rw [Fin.sum_univ_eq_sum_range (fun j => F (n-j) j)]
  unfold a
  rw [canonical_half_insertion_cyclic_power lam β Φ 1 hlam,Finset.sum_div]
  simp only [mul_one]
  change ENNReal.ofReal (∑ i ∈ range (n+1), ((n-i+1 : ℕ) : ℝ) *
    halfDuhamelMoment lam β Φ (n-i) i / ((n+2).factorial : ℝ)) = _
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ =>
    div_nonneg (mul_nonneg (by positivity) (half_duhamel_moment_nonneg lam β Φ hlam hβ hΦ _ _))
      (by positivity))]
  apply Finset.sum_congr rfl
  intro j hj
  have h : n-j+j+2 = n+2 := by have := Finset.mem_range.mp hj; omega
  simp only [F,h,halfDuhamelMoment,halfDuhamelFree,halfDuhamelMatter]

#print axioms half_duhamel_moment_nonneg
#print axioms half_duhamel_term_integral
#print axioms canonical_half_second_eq_duhamel

end SixBirdsBH.Replica
