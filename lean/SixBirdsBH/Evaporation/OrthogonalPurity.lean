import SixBirdsBH.Evaporation.EntropyBounds

noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

variable {I G : Type*} [Fintype I] [DecidableEq I] [DecidableEq G]

/-- A normalized orthogonal matrix expansion determines actual density purity.
The carrying hypotheses are full entries and Hilbert--Schmidt products, not a
supplied purity/spectrum. The stabilizer construction instantiates both. -/
theorem purity_of_orthogonal_sum (ρ : Density I) (s : Finset G) (A : G → CMatrix I I)
    (he : ρ.matrix = (Fintype.card I : ℂ)⁻¹ • ∑ g ∈ s, A g)
    (ho : ∀ g ∈ s, ∀ h ∈ s, Matrix.trace ((A g)ᴴ*A h) =
      if g=h then (Fintype.card I : ℂ) else 0) :
    purity ρ = (s.card : ℝ) / Fintype.card I := by
  have hs : Matrix.trace ((∑ g ∈ s, A g)ᴴ*(∑ h ∈ s, A h)) =
      (s.card : ℂ) * Fintype.card I := by
    rw [Matrix.conjTranspose_sum]
    simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum]
    calc
      _ = ∑ g ∈ s, ∑ h ∈ s, if g=h then (Fintype.card I : ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro g hg
        apply Finset.sum_congr rfl
        intro h hh
        simpa only [eq_comm] using ho h hh g hg
      _ = _ := by simp
  have hh : ρ.matrixᴴ = ρ.matrix := ρ.positive.isHermitian
  have ht : Matrix.trace (ρ.matrix*ρ.matrix) =
      ((Fintype.card I : ℂ)⁻¹)^2 * ((s.card : ℂ) * Fintype.card I) := by
    calc
      _ = Matrix.trace (ρ.matrixᴴ*ρ.matrix) := by rw [hh]
      _ = _ := by
        rw [he,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
          Matrix.trace_smul,hs]
        simp [pow_two,mul_assoc]
  have hd : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast (density_card_pos ρ).ne'
  have hc : ((Fintype.card I : ℂ)⁻¹)^2 * ((s.card : ℂ) * Fintype.card I) =
      (s.card : ℂ) / Fintype.card I := by field_simp
  rw [hc] at ht
  unfold purity
  rw [ht]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_div]
  rfl

end SixBirdsBH.Evaporation
