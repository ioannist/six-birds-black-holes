import SixBirdsBH.Dictionary.NumberEnergy

/-! Closed-form parameters are derived from the actual exponential law for
the fixed number Hamiltonian. Rational finite sums are kernel-decided; no
probabilities or prices are supplied as assumptions of the final examples. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Dictionary.ThermalPackaging
open SixBirdsQGGR SixBirdsBH.Evaporation
open SixBirdsBH.Thermodynamics.GibbsCore SixBirdsBH.Thermodynamics.GibbsPrice

theorem number_weight_log (n : ℕ) (r : ℚ) (hr : 0<r) (b : Basis (Fin n)) :
    Real.exp (-Real.log (r : ℝ)*numberCost n b)=(((r⁻¹)^occupationNat b : ℚ) : ℝ) := by
  unfold numberCost
  rw [mul_comm,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by exact_mod_cast hr)]
  norm_cast

theorem number_partition_log (n : ℕ) (r : ℚ) (hr : 0<r) :
    partition (numberCost n) (Real.log (r : ℝ))=
      ((∑ b : Basis (Fin n),(r⁻¹)^occupationNat b : ℚ) : ℝ) := by
  unfold partition
  simp_rw [number_weight_log n r hr]
  norm_cast

theorem number_mean_log (n : ℕ) (r : ℚ) (hr : 0<r) :
    meanCost (gibbs (numberCost n) (Real.log (r : ℝ))) (numberCost n)=
      ((∑ b : Basis (Fin n),(r⁻¹)^occupationNat b*(occupationNat b : ℚ) : ℚ) : ℝ)/
        ((∑ b : Basis (Fin n),(r⁻¹)^occupationNat b : ℚ) : ℝ) := by
  unfold meanCost
  change (∑b,(Real.exp (-Real.log (r : ℝ)*numberCost n b)/
    partition (numberCost n) (Real.log (r : ℝ)))*numberCost n b)=_
  simp_rw [number_weight_log n r hr,number_partition_log n r hr]
  simp only [div_mul_eq_mul_div,← Finset.sum_div,numberCost]
  congr 1
  push_cast
  rfl

def numberWeightNumerator (n a d : ℕ) (b : Basis (Fin n)) : ℕ :=
  a^(n-occupationNat b)*d^occupationNat b

theorem occupation_le_width {n : ℕ} (b : Basis (Fin n)) : occupationNat b≤n := by
  unfold occupationNat
  calc
    _ ≤ ∑ _i : Fin n,1 := Finset.sum_le_sum (fun i _ => by have := (b i).isLt;omega)
    _ = n := by simp

theorem number_weight_numerator (n a d : ℕ) (ha : 0<a) (hd : 0<d) (b : Basis (Fin n)) :
    Real.exp (-Real.log ((a : ℝ)/d)*numberCost n b)=
      (numberWeightNumerator n a d b : ℝ)/(a^n : ℕ) := by
  have hA : (a : ℝ)≠0 := by positivity
  have hD : (d : ℝ)≠0 := by positivity
  have hr : (0 : ℝ)<(a : ℝ)/d := by positivity
  unfold numberCost numberWeightNumerator
  rw [mul_comm,Real.exp_nat_mul,Real.exp_neg,Real.exp_log hr,inv_div,div_pow]
  push_cast
  apply (div_eq_div_iff (pow_ne_zero _ hA) (pow_ne_zero _ hA)).mpr
  have he : (a : ℝ)^(n-occupationNat b)*(a : ℝ)^occupationNat b=(a : ℝ)^n := by
    rw [← pow_add,Nat.sub_add_cancel (occupation_le_width b)]
  calc
    _ = ((a : ℝ)^(n-occupationNat b)*(a : ℝ)^occupationNat b)*(d : ℝ)^occupationNat b := by rw [he];ring
    _ = _ := by ring

theorem number_partition_numerator (n a d : ℕ) (ha : 0<a) (hd : 0<d) :
    partition (numberCost n) (Real.log ((a : ℝ)/d))=
      ((∑b : Basis (Fin n),numberWeightNumerator n a d b : ℕ) : ℝ)/(a^n : ℕ) := by
  unfold partition
  simp_rw [number_weight_numerator n a d ha hd]
  rw [← Finset.sum_div,Nat.cast_sum]

theorem number_mean_numerator (n a d : ℕ) (ha : 0<a) (hd : 0<d) :
    meanCost (gibbs (numberCost n) (Real.log ((a : ℝ)/d))) (numberCost n)=
      ((∑b : Basis (Fin n),numberWeightNumerator n a d b*occupationNat b : ℕ) : ℝ)/
        ((∑b : Basis (Fin n),numberWeightNumerator n a d b : ℕ) : ℝ) := by
  have hA : (a^n : ℝ)≠0 := by positivity
  unfold meanCost
  change (∑b,(Real.exp (-Real.log ((a : ℝ)/d)*numberCost n b)/
    partition (numberCost n) (Real.log ((a : ℝ)/d)))*numberCost n b)=_
  simp_rw [number_weight_numerator n a d ha hd,number_partition_numerator n a d ha hd]
  simp only [Nat.cast_pow,div_div_div_cancel_right₀ hA _ _,div_mul_eq_mul_div,
    ← Finset.sum_div,numberCost]
  push_cast
  rfl

theorem number_log_three_mean_four :
    meanCost (gibbs (numberCost 4) (Real.log 3)) (numberCost 4)=1 := by
  have hZ : (∑b : Basis (Fin 4),numberWeightNumerator 4 3 1 b)=256 := by decide
  have hN : (∑b : Basis (Fin 4),numberWeightNumerator 4 3 1 b*occupationNat b)=256 := by decide
  have h := number_mean_numerator 4 3 1 (by decide) (by decide)
  rw [hZ,hN] at h
  norm_num at h ⊢
  exact h

theorem number_log_four_mean_five :
    meanCost (gibbs (numberCost 5) (Real.log 4)) (numberCost 5)=1 := by
  have hZ : (∑b : Basis (Fin 5),numberWeightNumerator 5 4 1 b)=3125 := by decide
  have hN : (∑b : Basis (Fin 5),numberWeightNumerator 5 4 1 b*occupationNat b)=3125 := by decide
  have h := number_mean_numerator 5 4 1 (by decide) (by decide)
  rw [hZ,hN] at h
  norm_num at h ⊢
  exact h

theorem number_log_three_halves_mean_five :
    meanCost (gibbs (numberCost 5) (Real.log (3/2))) (numberCost 5)=2 := by
  have hZ : (∑b : Basis (Fin 5),numberWeightNumerator 5 3 2 b)=3125 := by decide
  have hN : (∑b : Basis (Fin 5),numberWeightNumerator 5 3 2 b*occupationNat b)=6250 := by decide
  have h := number_mean_numerator 5 3 2 (by decide) (by decide)
  rw [hZ,hN] at h
  norm_num at h ⊢
  exact h

theorem number_log_two_mean_six :
    meanCost (gibbs (numberCost 6) (Real.log 2)) (numberCost 6)=2 := by
  have hZ : (∑b : Basis (Fin 6),numberWeightNumerator 6 2 1 b)=729 := by decide
  have hN : (∑b : Basis (Fin 6),numberWeightNumerator 6 2 1 b*occupationNat b)=1458 := by decide
  have h := number_mean_numerator 6 2 1 (by decide) (by decide)
  rw [hZ,hN] at h
  norm_num at h ⊢
  exact h

theorem number_canonical_prices :
    inverseMean (numberCost 4) 1=Real.log 3 ∧
    inverseMean (numberCost 5) 1=Real.log 4 ∧
    inverseMean (numberCost 5) 2=Real.log (3/2) ∧
    inverseMean (numberCost 6) 2=Real.log 2 := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [number_log_three_mean_four] using price_at_mean (numberCost 4) (number_nonconstant 4 (by decide)) (Real.log 3)
  · simpa only [number_log_four_mean_five] using price_at_mean (numberCost 5) (number_nonconstant 5 (by decide)) (Real.log 4)
  · simpa only [number_log_three_halves_mean_five] using price_at_mean (numberCost 5) (number_nonconstant 5 (by decide)) (Real.log (3/2))
  · simpa only [number_log_two_mean_six] using price_at_mean (numberCost 6) (number_nonconstant 6 (by decide)) (Real.log 2)

theorem number_mass_numerator (n a d : ℕ) (ha : 0<a) (hd : 0<d) (b : Basis (Fin n)) :
    (gibbs (numberCost n) (Real.log ((a : ℝ)/d))).mass b=
      (numberWeightNumerator n a d b : ℝ)/(∑c : Basis (Fin n),numberWeightNumerator n a d c : ℕ) := by
  change Real.exp (-Real.log ((a : ℝ)/d)*numberCost n b)/
    partition (numberCost n) (Real.log ((a : ℝ)/d))=_
  rw [number_weight_numerator n a d ha hd,number_partition_numerator n a d ha hd]
  exact div_div_div_cancel_right₀ (by positivity) _ _

theorem canonical_number_mass_closed_forms :
    (∀b : Basis (Fin 4),(canonicalNumberLaw 4 1).mass b=(numberWeightNumerator 4 3 1 b : ℝ)/256) ∧
    (∀b : Basis (Fin 5),(canonicalNumberLaw 5 1).mass b=(numberWeightNumerator 5 4 1 b : ℝ)/3125) ∧
    (∀b : Basis (Fin 5),(canonicalNumberLaw 5 2).mass b=(numberWeightNumerator 5 3 2 b : ℝ)/3125) ∧
    (∀b : Basis (Fin 6),(canonicalNumberLaw 6 2).mass b=(numberWeightNumerator 6 2 1 b : ℝ)/729) := by
  have hZ4 : (∑b : Basis (Fin 4),numberWeightNumerator 4 3 1 b)=256 := by decide
  have hZ51 : (∑b : Basis (Fin 5),numberWeightNumerator 5 4 1 b)=3125 := by decide
  have hZ52 : (∑b : Basis (Fin 5),numberWeightNumerator 5 3 2 b)=3125 := by decide
  have hZ6 : (∑b : Basis (Fin 6),numberWeightNumerator 6 2 1 b)=729 := by decide
  unfold canonicalNumberLaw
  rw [number_canonical_prices.1,number_canonical_prices.2.1,
    number_canonical_prices.2.2.1,number_canonical_prices.2.2.2]
  refine ⟨?_,?_,?_,?_⟩
  · intro b
    have h := number_mass_numerator 4 3 1 (by decide) (by decide) b
    rw [hZ4] at h
    simpa using h
  · intro b
    have h := number_mass_numerator 5 4 1 (by decide) (by decide) b
    rw [hZ51] at h
    simpa using h
  · intro b
    have h := number_mass_numerator 5 3 2 (by decide) (by decide) b
    rw [hZ52] at h
    simpa using h
  · intro b
    have h := number_mass_numerator 6 2 1 (by decide) (by decide) b
    rw [hZ6] at h
    simpa using h

/-- The fixed homogeneous number cost is invariant under any wire chart.
This supplies the coordinate adapter between raw physical-wire order and
the native emission-order chart; their numerical basis indices differ. -/
theorem number_cost_wire_permutation {n : ℕ} (e : Fin n≃Fin n) (b : Basis (Fin n)) :
    numberCost n (wireBasisEquiv e b)=numberCost n b := by
  unfold numberCost occupationNat
  congr 1
  exact e.symm.sum_comp (fun i => (b i).val)

theorem canonical_number_wire_permutation {n : ℕ} (E : ℝ) (e : Fin n≃Fin n) :
    (canonicalNumberDensity n E).reindex (wireBasisEquiv e)=canonicalNumberDensity n E := by
  apply density_ext
  ext a b
  change Matrix.diagonal (fun c => ((canonicalNumberLaw n E).mass c : ℂ))
    ((wireBasisEquiv e).symm a) ((wireBasisEquiv e).symm b)=
      Matrix.diagonal (fun c => ((canonicalNumberLaw n E).mass c : ℂ)) a b
  by_cases hab : a=b
  · subst b
    simp only [Matrix.diagonal_apply_eq]
    change ((gibbs (numberCost n) (inverseMean (numberCost n) E)).mass ((wireBasisEquiv e).symm a) : ℂ)=
      ((gibbs (numberCost n) (inverseMean (numberCost n) E)).mass a : ℂ)
    have hc : numberCost n ((wireBasisEquiv e).symm a)=numberCost n a :=
      number_cost_wire_permutation e.symm a
    simp only [gibbs,hc]
  · have he : (wireBasisEquiv e).symm a≠(wireBasisEquiv e).symm b :=
      fun h => hab ((wireBasisEquiv e).symm.injective h)
    simp [lawDensity,canonicalNumberDensity,Matrix.diagonal_apply,hab,he]

end SixBirdsBH.Dictionary.ThermalPackaging
