import SixBirdsBH.Evaporation.FiniteBell

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {A F : Type*} [Fintype A] [DecidableEq A]
  [Fintype F] [DecidableEq F] [Nonempty F]

theorem maximallyMixed_basis_average : (maximallyMixed F).matrix =
    (Fintype.card F : ℂ)⁻¹ • ∑ f : F, (basisState f).matrix := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [maximallyMixed, basisState, Density.pure, Matrix.vecMulVec, Matrix.sum_apply]
  · simp [maximallyMixed, basisState, Density.pure, Matrix.vecMulVec,
      Matrix.sum_apply, h, Ne.symm h, mul_ite, ite_mul]

/-- Unknown formation data are an actual uniform mixture, not a selected
catalog element. A may contain a diary and its inaccessible reference. -/
def formationAverage (ρ : Density A) : Density (A × F) := ρ.tensor (maximallyMixed F)

theorem formationAverage_matrix (ρ : Density A) :
    (formationAverage (F:=F) ρ).matrix =
      (Fintype.card F : ℂ)⁻¹ • ∑ f : F, (ρ.tensor (basisState f)).matrix := by
  change (ρ.matrix ⊗ₖ (maximallyMixed F).matrix) = _
  rw [maximallyMixed_basis_average]
  ext ⟨a,f⟩ ⟨b,g⟩
  simp only [Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Density.tensor]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- E_F is the final factor and is inaccessible. Tracing it must return the
formation average; it is not identified with the conditioned formation label. -/
def formationPurified (ρ : Density A) : Density ((A × F) × F) :=
  (ρ.tensor (bellDensity F)).reindex (Equiv.prodAssoc A F F).symm

theorem formationPurified_marginal (ρ : Density A) :
    (formationPurified (F:=F) ρ).marginalRight = formationAverage ρ := by
  apply density_ext
  ext ⟨a,f⟩ ⟨b,g⟩
  change (∑ e : F, ρ.matrix a b * (bellDensity F).matrix (f,e) (g,e)) =
    ρ.matrix a b * (maximallyMixed F).matrix f g
  rw [← Finset.mul_sum]
  congr 1
  exact congrArg (fun σ : Density F => σ.matrix f g) (bellDensity_marginal F)

/-- The averaging/purification adapter survives arbitrary physical evolution
on the retained system, while E_F is untouched. It is an actual partial trace. -/
theorem formationPurified_evolved_marginal (ρ : Density A)
    (U : CMatrix (A × F) (A × F)) (hU : IsEncoding U) :
    ((formationPurified (F:=F) ρ).encode (U ⊗ₖ (1 : CMatrix F F))
      (local_product_isometry U 1 hU (by simp [IsEncoding]))).marginalRight =
      (formationAverage ρ).encode U hU := by
  apply density_ext
  change partialTraceRight ((U ⊗ₖ 1)*(formationPurified ρ).matrix*(U ⊗ₖ 1)ᴴ) = _
  rw [partialTraceRight_local_isometry U 1 (by simp [IsEncoding])]
  have h := congrArg (fun σ : Density (A × F) => σ.matrix) (formationPurified_marginal ρ)
  change (formationPurified ρ).marginalRight.matrix = (formationAverage ρ).matrix at h
  change U * (formationPurified ρ).marginalRight.matrix * Uᴴ = _
  rw [h]
  rfl

end SixBirdsBH.Evaporation
