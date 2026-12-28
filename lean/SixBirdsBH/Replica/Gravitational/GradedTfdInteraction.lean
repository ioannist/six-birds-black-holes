import SixBirdsBH.Replica.Gravitational.JtDysonAndEnsembleReturn
/-! Product decomposition for the actual imaginary hopping interaction in
the ordinary Klein representation of the two graded systems. -/
noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator
namespace SixBirdsBH.Replica.Gravitational.GradedTfdInteraction
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling JtCoupledTfdReplica JtDysonAndEnsembleReturn
variable {A B J : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
  [Nonempty B] [Fintype J]

abbrev M (S : Type*) := Matrix S S ℂ
def grade (parity : A → Bool) : M A :=
  Matrix.diagonal fun a => if parity a then -1 else 1

theorem grade_hermitian (parity : A → Bool) : (grade parity).IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  funext i
  change star (if parity i then (-1 : ℂ) else 1) = _
  split <;> simp

def gradingUnitary (parity : A → Bool) : Matrix.unitaryGroup A ℂ :=
  ⟨grade parity, Matrix.mem_unitaryGroup_iff.mpr (by
    change grade parity * (grade parity)ᴴ = 1
    rw [(grade_hermitian parity).eq, grade, Matrix.diagonal_mul_diagonal]
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      split <;> norm_num
    · simp [h])⟩

def plus (Γ : M A) (T : J → M A) (V : J → M B) :=
  ∑ j, (Γ*T j) ⊗ₖ (V j)ᴴ

def hopping (Γ : M A) (T : J → M A) (V : J → M B) (lam : ℝ) :=
  ((lam : ℂ)*Complex.I) • (plus Γ T V - (plus Γ T V)ᴴ)

/-- The directed product of the two physical fields in the Klein
representation (T ⊗ 1 and Γ ⊗ V), before taking its anti-Hermitian part. -/
theorem directed_field_product (Γ T : M A) (V : M B) (hΓ : Γ.IsHermitian) :
    (Γ ⊗ₖ V)ᴴ * (T ⊗ₖ (1 : M B)) = (Γ*T) ⊗ₖ Vᴴ := by
  rw [Matrix.conjTranspose_kronecker, hΓ.eq, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

def leftFactor (Γ : M A) (T : J → M A) (lam : ℝ) : Bool × J → M A
  | (false,j) => ((lam : ℂ)*Complex.I) • (Γ*T j)
  | (true,j) => (-((lam : ℂ)*Complex.I)) • (Γ*T j)ᴴ

def rightFactor (V : J → M B) : Bool × J → M B
  | (false,j) => (V j)ᴴ
  | (true,j) => V j

/-- On adjacent odd factors the second term is the adjoint of the first.
Taking minus the adjoint retains the physical hopping sign. -/
theorem hopping_factors (Γ : M A) (T : J → M A) (V : J → M B) (lam : ℝ) :
    productInteraction (leftFactor Γ T lam) (rightFactor V) = hopping Γ T V lam := by
  simp only [productInteraction, Fintype.sum_prod_type, Fintype.sum_bool, leftFactor, rightFactor,
    hopping, plus, Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.smul_kronecker, smul_sub,
    Finset.smul_sum]
  simp only [neg_smul, Finset.sum_neg_distrib]
  abel

theorem hopping_hermitian (Γ : M A) (T : J → M A) (V : J → M B) (lam : ℝ) :
    (hopping Γ T V lam).IsHermitian := by
  unfold Matrix.IsHermitian hopping
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_mul]
  rw [neg_smul, ← smul_neg, neg_sub, mul_comm]

/-- Supply the product-norm bill using the declared heat-regularized
coefficients. The grading is represented by its actual unitary, costing one. -/
theorem hopping_bill (Γ : Matrix.unitaryGroup A ℂ) (T : J → M A) (V : J → M B) (lam : ℝ)
    (m₁ m₂ : J → ℝ) (h₁ : ∀ j, ‖T j‖ ≤ m₁ j) (h₂ : ∀ j, ‖V j‖ ≤ m₂ j) :
    ∑ i, ‖leftFactor Γ.val T lam i‖ * ‖rightFactor V i‖ ≤
      2*(abs lam)*∑ j, m₁ j * m₂ j := by
  have ht (j : J) : ‖Γ.val*T j‖ ≤ m₁ j :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (matrix_unitary_norm_le_one Γ)).trans (h₁ j))
  have hs : ∑ j, (abs lam)*‖Γ.val*T j‖*‖V j‖ ≤ (abs lam)*∑ j, m₁ j*m₂ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ht j) (h₂ j) (norm_nonneg _) ((norm_nonneg _).trans (h₁ j))) (abs_nonneg _)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, leftFactor, rightFactor, norm_smul,
    norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    Matrix.l2_opNorm_conjTranspose]
  linarith

theorem physical_hopping_nuclear (H₁ : M A) (hH₁ : H₁.IsHermitian)
    (H₂ : M B) (hH₂ : H₂.IsHermitian)
    (Γ : Matrix.unitaryGroup A ℂ) (T : J → M A) (V : J → M B) (lam β t : ℝ)
    (m₁ m₂ : J → ℝ) (h₁ : ∀ j, ‖T j‖ ≤ m₁ j) (h₂ : ∀ j, ‖V j‖ ≤ m₂ j) :
    let H := coupledFreeHam H₁ H₂ + hopping Γ.val T V lam
    rectNuclearNorm (physicalVectorizedCut (physicalThermalAmplitude H β t)) ≤
      Real.sqrt ((NormedSpace.exp (((↑(-β) : ℂ)) • H₁)).trace.re * (NormedSpace.exp (((↑(-β) : ℂ)) • H₂)).trace.re) *
        Real.exp ((2*(abs lam)*∑ j, m₁ j*m₂ j)*‖((β/2:ℝ):ℂ)+Complex.I*(t:ℂ)‖) := by
  have hnon : 0 ≤ 2*(abs lam)*∑ j, m₁ j*m₂ j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
      mul_nonneg ((norm_nonneg _).trans (h₁ j)) ((norm_nonneg _).trans (h₂ j)))
  have hh := coupled_tfd_derived_realigned_nuclear_bound H₁ hH₁ H₂ hH₂
    (leftFactor Γ.val T lam) (rightFactor V) (by rw [hopping_factors]; exact hopping_hermitian _ _ _ _)
    β t _ hnon (hopping_bill Γ T V lam m₁ m₂ h₁ h₂)
  simpa only [hopping_factors] using hh

#print axioms grade_hermitian
#print axioms gradingUnitary
#print axioms directed_field_product
#print axioms hopping_factors
#print axioms hopping_hermitian
#print axioms hopping_bill
#print axioms physical_hopping_nuclear
end SixBirdsBH.Replica.Gravitational.GradedTfdInteraction
