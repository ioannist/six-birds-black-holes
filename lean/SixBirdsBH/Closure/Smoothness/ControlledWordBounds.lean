import SixBirdsBH.Closure.Smoothness.PeriodMatchedSelector
import SixBirdsBH.Replica.Scrambling.MomentChannels
import SixBirdsQGGR.Foundation.PartialTraceTransport

/-! Composition and reference extension of the implemented finite controls.
A uniform block estimate incurs no occupation count factor. -/
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace SixBirdsBH.Closure.Smoothness.ControlledWordBounds
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling
set_option synthInstance.maxSize 1400
set_option maxHeartbeats 1700000
variable {J R : Type} [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    {A B C D : CMatrix J J} {a b : ℝ}

structure Close (A B : CMatrix J J) (e : ℝ) : Prop where
  actual : A ∈ Matrix.unitaryGroup J ℂ
  ideal : B ∈ Matrix.unitaryGroup J ℂ
  dist : ‖A - B‖ ≤ e

theorem exact (h : A ∈ Matrix.unitaryGroup J ℂ) : Close A A 0 :=
  ⟨h,h,by simp⟩

theorem Close.nonneg (h : Close A B a) : 0 ≤ a := (norm_nonneg _).trans h.dist
theorem Close.weaken (h : Close A B a) (ha : a ≤ b) : Close A B b :=
  ⟨h.actual,h.ideal,h.dist.trans ha⟩

theorem Close.chain (h : Close A B a) (g : Close B C b) : Close A C (a+b) :=
  ⟨h.actual,g.ideal,(show ‖A-C‖ ≤ ‖A-B‖ + ‖B-C‖ by simpa using norm_add_le (A-B) (B-C)).trans (add_le_add h.dist g.dist)⟩

theorem Close.mul (h : Close A B a) (g : Close C D b) : Close (A*C) (B*D) (a+b) := by
  refine ⟨mul_mem h.actual g.actual,mul_mem h.ideal g.ideal,?_⟩
  have hc : ‖C‖ ≤ 1 := matrix_unitary_norm_le_one ⟨C,g.actual⟩
  have hb : ‖B‖ ≤ 1 := matrix_unitary_norm_le_one ⟨B,h.ideal⟩
  rw [show A*C-B*D = (A-B)*C+B*(C-D) by rw [sub_mul,mul_sub];abel]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
    ((norm_mul_le _ _).trans ?_))
  · exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans h.dist
  · exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans g.dist

def bank : (R → CMatrix J J) →⋆ₐ[ℂ] CMatrix (J × R) (J × R) where
  toFun := Matrix.blockDiagonal
  map_zero' := Matrix.blockDiagonal_zero
  map_one' := Matrix.blockDiagonal_one
  map_add' := Matrix.blockDiagonal_add
  map_mul' := Matrix.blockDiagonal_mul
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
        Matrix.blockDiagonal_smul,Matrix.blockDiagonal_one]
  map_star' X := (Matrix.blockDiagonal_conjTranspose X).symm

theorem bank_unit (M : R → CMatrix J J) (h : ∀ i, M i ∈ Matrix.unitaryGroup J ℂ) :
    Matrix.blockDiagonal M ∈ Matrix.unitaryGroup (J × R) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (Matrix.blockDiagonal M)ᴴ * Matrix.blockDiagonal M = 1
  rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
  have hu (i : R) : (M i)ᴴ * M i = 1 := Matrix.mem_unitaryGroup_iff'.mp (h i)
  simp only [hu]
  exact Matrix.blockDiagonal_one

theorem parallel (M N : R → CMatrix J J) (he : 0 ≤ a) (h : ∀ i, Close (M i) (N i) a) :
    Close (Matrix.blockDiagonal M) (Matrix.blockDiagonal N) a := by
  refine ⟨bank_unit _ (fun i => (h i).actual),bank_unit _ (fun i => (h i).ideal),?_⟩
  letI : CStarAlgebra (CMatrix J J) := {}
  letI : CStarAlgebra (CMatrix (J × R) (J × R)) := {}
  rw [← Matrix.blockDiagonal_sub]
  exact (NonUnitalStarAlgHom.norm_apply_le bank (M-N)).trans
    ((pi_norm_le_iff_of_nonneg he).mpr fun i => (h i).dist)

variable (R) in
theorem Close.ref (h : Close A B a) :
    Close ((1 : CMatrix R R) ⊗ₖ A) ((1 : CMatrix R R) ⊗ₖ B) a := by
  have hr : IsEncoding (1 : CMatrix R R) := by simp [IsEncoding]
  refine ⟨Matrix.mem_unitaryGroup_iff'.mpr (local_product_isometry _ _ hr
    (Matrix.mem_unitaryGroup_iff'.mp h.actual)),Matrix.mem_unitaryGroup_iff'.mpr
      (local_product_isometry _ _ hr (Matrix.mem_unitaryGroup_iff'.mp h.ideal)),?_⟩
  have he : (1 : CMatrix R R) ⊗ₖ A - (1 : CMatrix R R) ⊗ₖ B =
      (1 : CMatrix R R) ⊗ₖ (A-B) := by
    ext i j
    simp [Matrix.kroneckerMap_apply,mul_sub]
  rw [he]
  exact (matrix_kronecker_opNorm_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (matrix_unitary_norm_le_one
      (1 : Matrix.unitaryGroup R ℂ))).trans h.dist)

theorem Close.state (h : Close A B a) (ρ : Density J) :
    (1/2:ℝ)*traceNorm (A * ρ.matrix * Aᴴ - B * ρ.matrix * Bᴴ) ≤ a := by
  have hn : traceNorm ρ.matrix = 1 := by
    rw [traceNorm,CFC.abs_of_nonneg _ (Matrix.nonneg_iff_posSemidef.mpr ρ.positive),
      ρ.trace_one,Complex.one_re]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hd : phaseClose (a+ε) A B :=
    ⟨1,norm_one,by rw [one_smul]; linarith [h.dist]⟩
  have he := phase_aligned_conjugation_difference ⟨B,h.ideal⟩ ⟨A,h.actual⟩ ρ.matrix hd
  rw [hn] at he
  change traceNorm (A * ρ.matrix * Aᴴ - B * ρ.matrix * Bᴴ) ≤ _ at he
  linarith

#print axioms exact
#print axioms Close.nonneg
#print axioms Close.weaken
#print axioms Close.chain
#print axioms Close.mul
#print axioms bank_unit
#print axioms parallel
#print axioms Close.ref
#print axioms Close.state
