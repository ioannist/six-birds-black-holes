import SixBirdsBH.Evaporation.StateTransport
import SixBirdsBH.Evaporation.EntropyBounds

noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]

def maximallyMixed : Density I where
  matrix := Matrix.diagonal (fun _ => (Fintype.card I : ℂ)⁻¹)
  positive := Matrix.posSemidef_diagonal_iff.mpr (fun _ => by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity))
  trace_one := by
    simp [Matrix.trace_diagonal, nsmul_eq_mul, Fintype.card_ne_zero]

def bellCoefficient : ℂ := ((Real.sqrt (Fintype.card I : ℝ) : ℝ) : ℂ)⁻¹

theorem bellCoefficient_sq : bellCoefficient I * (starRingEnd ℂ) (bellCoefficient I) =
    (Fintype.card I : ℂ)⁻¹ := by
  have hh : (((Real.sqrt (Fintype.card I : ℝ) : ℝ) : ℂ))^2 = (Fintype.card I : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ Fintype.card I by positivity)
  change bellCoefficient I * star (bellCoefficient I) = _
  simp only [bellCoefficient, map_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← pow_two, hh]

def bellKet (p : I × I) : ℂ := if p.1=p.2 then bellCoefficient I else 0

theorem bellKet_normalized : ∑ p, bellKet I p * star (bellKet I p) = 1 := by
  simp [bellKet, Fintype.sum_prod_type, mul_ite, ite_mul, bellCoefficient_sq,
    nsmul_eq_mul, Fintype.card_ne_zero]

/-- Actual normalized maximally entangled state on two copies of a finite
basis; no reduced-density or entropy property is supplied. -/
def bellDensity : Density (I × I) := Density.pure (bellKet I) (bellKet_normalized I)

theorem bellDensity_marginal : (bellDensity I).marginalRight = maximallyMixed I := by
  apply density_ext
  ext i j
  by_cases h : i=j
  · subst j
    simp [bellDensity, Density.marginalRight, Density.pure, partialTraceRight,
      Matrix.vecMulVec, bellKet, maximallyMixed, Matrix.diagonal_apply, bellCoefficient_sq]
  · simp [bellDensity, Density.marginalRight, Density.pure, partialTraceRight,
      Matrix.vecMulVec, bellKet, maximallyMixed, Matrix.diagonal_apply, h,
      mul_ite, ite_mul, Ne.symm h]

theorem bellDensity_swap : (bellDensity I).reindex (Equiv.prodComm I I) = bellDensity I := by
  apply density_ext
  ext a b
  simp [bellDensity, Density.reindex, Density.pure, Matrix.vecMulVec, bellKet, eq_comm]

theorem maximallyMixed_purity : purity (maximallyMixed I) = (Fintype.card I : ℝ)⁻¹ := by
  have hd : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : Matrix.trace ((maximallyMixed I).matrix * (maximallyMixed I).matrix) =
      (Fintype.card I : ℂ)⁻¹ := by
    simp [maximallyMixed, Matrix.diagonal_mul, Matrix.trace_diagonal, nsmul_eq_mul, hd]
  unfold purity
  rw [hc]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  rfl

theorem maximallyMixed_entropy : renyiTwoBits (maximallyMixed I) =
    Real.log (Fintype.card I) / Real.log 2 := by
  rw [renyiTwoBits_eq_purity]
  change -Real.log (purity (maximallyMixed I)) / Real.log 2 = _
  rw [maximallyMixed_purity, Real.log_inv, neg_neg]

theorem maximallyMixed_qubits_entropy (W : Type*) [Fintype W] [DecidableEq W] :
    renyiTwoBits (maximallyMixed (Basis W)) = Fintype.card W := by
  rw [maximallyMixed_entropy]
  have hd : Fintype.card (Basis W) = 2 ^ Fintype.card W := by simp [Basis, Qubit]
  rw [hd, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  simp [hlog]

def bellWireDensity (W : Type*) [Fintype W] [DecidableEq W] : Density (Basis (W ⊕ W)) :=
  (bellDensity (Basis W)).reindex (sumBasisEquiv W W).symm

end SixBirdsBH.Evaporation
