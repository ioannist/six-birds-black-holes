import SixBirdsBH.Closure.Smoothness.ReadoutReplacements
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Spectrum

/-! Spectral error bound for the actual matrix exponential at a signed
area, including a scalar frame term and an accumulated area error. -/
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator Real
namespace SixBirdsBH.Closure.Smoothness.SpectralContact
open SixBirdsQGGR CalibratedPulses ReadoutReplacements
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1700000

variable {J : Type} [Fintype J] [DecidableEq J] {A : CMatrix J J} (h : A.IsHermitian)

/-- Sign in t, e.g. t = −πq/2 for the selector. -/
def run (A : CMatrix J J) (a t : ℝ) :=
  NormedSpace.exp (((t:ℂ)*Complex.I) • ((a:ℂ) • (1 : CMatrix J J) + A))

def put (w : J → ℂ) :=
  (Unitary.conjStarAlgAut ℂ (CMatrix J J) h.eigenvectorUnitary) (Matrix.diagonal w)

theorem form (a t : ℝ) :
    run A a t = put h (fun i => phase (t*(a+h.eigenvalues i))) := by
  let e := Unitary.conjStarAlgAut ℂ (CMatrix J J) h.eigenvectorUnitary
  let d : J → ℂ := fun i => (a:ℂ) + h.eigenvalues i
  letI : NormedAlgebra ℚ (CMatrix J J) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hD : (a:ℂ) • (1 : CMatrix J J) + A = e (Matrix.diagonal d) := by
    have hA : A = e (Matrix.diagonal (fun i => (h.eigenvalues i : ℂ))) := h.spectral_theorem
    have hd : Matrix.diagonal d = (a:ℂ) • (1 : CMatrix J J) +
        Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) := by
      ext i j
      by_cases he : i=j <;> simp [d,he]
    rw [hd,map_add,map_smul,map_one,← hA]
  have hc : Continuous e := by
    change Continuous (fun X => e X)
    unfold e
    simp only [Unitary.conjStarAlgAut_apply]
    fun_prop
  rw [run,hD,← map_smul e,← NormedSpace.map_exp e hc,← Matrix.diagonal_smul,
    Matrix.exp_diagonal]
  apply congrArg e
  apply congrArg Matrix.diagonal
  funext i
  rw [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,← Complex.exp_eq_exp_ℂ]
  unfold phase d
  push_cast
  ring_nf

theorem norm_compare (v w : J → ℂ) {b : ℝ} (hb : 0 ≤ b) (hvw : ∀ i, ‖v i - w i‖ ≤ b) :
    ‖put h v - put h w‖ ≤ b := by
  letI : CStarAlgebra (CMatrix J J) := {}
  let e := Unitary.conjStarAlgAut ℂ (CMatrix J J) h.eigenvectorUnitary
  change ‖e (Matrix.diagonal v) - e (Matrix.diagonal w)‖ ≤ b
  rw [← map_sub,Matrix.diagonal_sub]
  apply (NonUnitalStarAlgHom.norm_apply_le e _).trans
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hb).mpr hvw

theorem norm_one (w : J → ℂ) {b : ℝ} (hb : 0 ≤ b) (hw : ∀ i, ‖w i-1‖ ≤ b) :
    ‖put h w - 1‖ ≤ b := by
  have he : put h (fun _ => 1) = 1 := by rw [put,Matrix.diagonal_one,map_one]
  simpa only [he] using norm_compare h w (fun _ => 1) hb hw

include h in
theorem unitary (a t : ℝ) : run A a t ∈ Matrix.unitaryGroup J ℂ := by
  letI : NormedAlgebra ℚ (CMatrix J J) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hs : ((t:ℂ)*Complex.I) • ((a:ℂ) • (1 : CMatrix J J) + A) ∈ skewAdjoint (CMatrix J J) := by
    rw [skewAdjoint.mem_iff]
    simp [star_smul,show star A = A from h,add_comm,neg_smul]
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hs

def bound (a : ℝ) := ∑ i, |a + h.eigenvalues i|

theorem area (a t t' b : ℝ) (hb : 0 < b) (hu : b ≤ 1)
    (ht : |t'-t| ≤ tolerance b (bound h a)) : ‖run A a t' - run A a t‖ ≤ b := by
  rw [form h,form h]
  apply norm_compare h _ _ hb.le
  intro i
  let x := a + h.eigenvalues i
  have hM : 0 ≤ bound h a := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hx : |x| ≤ bound h a := Finset.single_le_sum (f:=fun i => |a+h.eigenvalues i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have he : phase (t'*x) = phase (t*x) * phase (x*(t'-t)) := by
    rw [show t'*x = t*x + x*(t'-t) by ring]
    simp only [phase,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [he,← mul_sub_one,norm_mul,phase_one,one_mul]
  exact timing (phase_allowance hM ht _ hx) hu

#print axioms form
#print axioms norm_compare
#print axioms norm_one
#print axioms unitary
#print axioms area
