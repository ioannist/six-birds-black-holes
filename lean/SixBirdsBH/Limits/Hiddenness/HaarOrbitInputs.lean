import SixBirdsBH.Limits.Hiddenness.CatalogueIidReturn
import SixBirdsBH.Limits.IslandCriticalSource
/-! Binding of scripts/check_haar_purity_variance.py to the two conditioned
inputs. The symbolic commutant calculation treats an arbitrary normalized
projection, not just a matrix with a specified second moment. -/
noncomputable section
open scoped Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Limits.Hiddenness.HaarOrbitInputs
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open NativeMomentPurity NativeGapMomentReturn CatalogueIidReturn IslandCriticalSource

variable {I : Type} [Fintype I] [DecidableEq I]

def Orbit (ρ : Density I) (r : ℕ) : Prop :=
  ∃ P : CMatrix I I, P.IsHermitian ∧ P*P = P ∧ P.trace = (r:ℂ) ∧
    ρ.matrix = (r:ℂ)⁻¹ • P

omit [DecidableEq I] in
theorem normalized (ρ : Density I) {r : ℕ} (hr : 0 < r)
    (h : ρ.matrix * ρ.matrix = (r:ℂ)⁻¹ • ρ.matrix) : Orbit ρ r := by
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨(r:ℂ) • ρ.matrix,?_,?_,?_,?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, ρ.positive.isHermitian.eq]
    simp
  · rw [Matrix.smul_mul, Matrix.mul_smul, h, ← mul_smul (r:ℂ) (r:ℂ)⁻¹,
      mul_inv_cancel₀ hn, one_smul]
  · rw [Matrix.trace_smul,ρ.trace_one,smul_eq_mul,mul_one]
  · rw [← mul_smul,inv_mul_cancel₀ hn,one_smul]

theorem basis_square (b : I) :
    (basisState b).matrix * (basisState b).matrix = (basisState b).matrix := by
  have h : (basisState b).matrix = Matrix.single b b (1:ℂ) := by
    ext i j
    by_cases hi : i = b <;> by_cases hj : j = b <;>
      simp [basisState,Density.pure,Matrix.vecMulVec,Matrix.single,hi,hj] <;> aesop
  rw [h,Matrix.single_mul_single_same,one_mul]

variable {D F Z : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    [Fintype Z] [DecidableEq Z]

theorem classical (d : D → Bool) (f : F → Bool) :
    Orbit (classicalScheduleInitial (Z:=Z) d f).marginalRight 1 := by
  rw [classicalScheduleInitial,density_tensor_marginal, classicalConditioned]
  apply normalized _ (by decide)
  simpa using basis_square (flagWord (classicalFlags (Z:=Z) d f))

theorem quantum (f : F → Bool) :
    Orbit (quantumScheduleInitial (D:=D) (Z:=Z) f).marginalRight (2^Fintype.card D) := by
  rw [quantum_initial_physical_density]
  let a := maximallyMixed (Basis D)
  let b := basisState (flagWord (formationFlags (Z:=Z) f))
  let e := sumBasisEquiv D (F ⊕ Z)
  apply normalized _ (by positivity)
  have he : a.matrix = (Fintype.card (Basis D):ℂ)⁻¹ • (1 : CMatrix (Basis D) (Basis D)) := by
    rw [Matrix.smul_one_eq_diagonal]
    rfl
  have ha : a.matrix*a.matrix = ((↑(2^Fintype.card D : ℕ)):ℂ)⁻¹ • a.matrix := by
    conv_lhs => lhs; rw [he]
    rw [Matrix.smul_mul,Matrix.one_mul]
    simp [Basis, Qubit]
  have hb : b.matrix*b.matrix = b.matrix := basis_square _
  change (a.matrix ⊗ₖ b.matrix).submatrix e e * (a.matrix ⊗ₖ b.matrix).submatrix e e =
    _ • (a.matrix ⊗ₖ b.matrix).submatrix e e
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ha,hb]
  ext i j
  simp [Matrix.kroneckerMap_apply,Matrix.smul_apply,mul_assoc]

/-- Exact-code interface. Both moment contractions and the uniform
constant 2048/175 < 12 are checked by check_haar_purity_variance.py.
The tensor cut dimensions and projector rank vary independently. -/
def FourthMoment : Prop :=
  ∀ (W R B : Type) [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
    [Fintype B] [DecidableEq B] (cut : W ≃ R ⊕ B) (ρ : Density (Basis W)) (r : ℕ),
    4 ≤ Fintype.card (Basis W) → 0 < r → r ≤ Fintype.card (Basis W) → Orbit ρ r →
    haarCenteredPurityMoment cut ρ
      (invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis B)) r) 1 ≤
        12 / ((r:ℝ)^2 * (Fintype.card (Basis W):ℝ)^2)

variable {N : ℕ}

theorem specialize (variance : FourthMoment) (hN : 2 ≤ N)
    (order : Wires D F Z ≃ Fin N) (c : EvaporationClock N) (l : NativeRows.ClassicalCatalog D F) (f : F → Bool) :
    haarCenteredPurityMoment (physicalCut order c.val)
        (classicalScheduleInitial (Z:=Z) l.1 l.2).marginalRight (mean N 0 c.val) 1 ≤
      12/((2:ℝ)^N)^2 ∧
    haarCenteredPurityMoment (physicalCut order c.val)
        (quantumScheduleInitial (D:=D) (Z:=Z) f).marginalRight (mean N (Fintype.card D) c.val) 1 ≤
      12/(((2:ℝ)^Fintype.card D)^2*((2:ℝ)^N)^2) := by
  have hw : Fintype.card (Wires D F Z) = N :=
    (Fintype.card_congr order).trans (Fintype.card_fin _)
  have hm : Fintype.card D ≤ N := by
    dsimp [Wires,ClassicalWires] at hw
    simp only [Fintype.card_sum] at hw
    omega
  have ht : c.val ≤ N := by have := c.isLt; omega
  have hu : 2^Fintype.card D ≤ Fintype.card (Basis (Wires D F Z)) := by
    simpa [Basis,Qubit,hw] using Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hs : 4 ≤ Fintype.card (Basis (Wires D F Z)) := by
    simpa [Basis,Qubit,hw] using Nat.pow_le_pow_right (by decide : 0 < 2) hN
  have hc := variance _ _ _ (physicalCut order c.val) _ 1 hs (by decide) (by exact Fintype.card_pos)
    (classical l.1 l.2)
  have hq := variance _ _ _ (physicalCut order c.val) _ (2^Fintype.card D) hs
    (by positivity) hu (quantum f)
  constructor
  · simpa [Basis,Qubit,radiation_card order _ ht,hole_card,hw,mean] using hc
  · simpa [Basis,Qubit,radiation_card order _ ht,hole_card,hw,mean] using hq

#print axioms normalized
#print axioms basis_square
#print axioms classical
#print axioms quantum
#print axioms specialize
end SixBirdsBH.Limits.Hiddenness.HaarOrbitInputs
