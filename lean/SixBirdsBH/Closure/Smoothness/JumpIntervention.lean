import SixBirdsBH.Closure.Smoothness.JumpFlagSpectrum

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.GuardedJump
open Filter Set Real
open scoped Topology BigOperators
set_option maxHeartbeats 1300000
variable {x y t z p e u : ℝ}

open scoped ComplexOrder Matrix Kronecker Matrix.Norms.L2Operator
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Recovery
namespace Paired

def pre : M := (1/2:ℂ) • (1:M)
def post (x : Qubit) : M := (1/2:ℂ) • xPOVM.effect x

theorem next (x : Qubit) (Y : M) :
    let V := (MeasurementAxis.x.instrument.op x ()) ⊗ₖ (1:M)
    V * (pre ⊗ₖ Y) * Vᴴ = post x ⊗ₖ Y := by
  have hh : (xPOVM.effect x)ᴴ = xPOVM.effect x := (xPOVM.positive x).1
  dsimp only [MeasurementAxis.instrument,MeasurementAxis.povm,SixBirdsBH.Instruments.luders,pre,post]
  rw [Matrix.conjTranspose_kronecker,hh,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,xPOVM_projective,Matrix.one_mul,Matrix.mul_one]

def row (x y : Qubit) : ℂ := if y = x then 1/2 else 0
theorem rotated (x : Qubit) :
    post x = hUnitary * Matrix.diagonal (row x) * hUnitaryᴴ := by
  have hz : (1/2:ℂ) • zPOVM.effect x = Matrix.diagonal (row x) := by
    ext i j
    fin_cases x <;> fin_cases i <;> fin_cases j <;>
      norm_num [row,zPOVM,basisState,Density.pure,Matrix.vecMulVec,Matrix.diagonal_apply]
  change (1/2:ℂ) • (hUnitary*zPOVM.effect x*hUnitaryᴴ) = _
  rw [← hz,Matrix.mul_smul,Matrix.smul_mul]

def beforeOrder (e : Qubit ≃ Qubit) : Fin 4 ≃ Qubit × Qubit :=
  (finProdFinEquiv (m:=2) (n:=2)).symm.trans
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) e))
def afterOrder (x : Qubit) (e : Qubit ≃ Qubit) : Fin 4 ≃ Qubit × Qubit :=
  (finProdFinEquiv (m:=2) (n:=2)).symm.trans
    (Equiv.prodCongr (Equiv.swap 0 x) e)

theorem read_flags (Y : M) (h : Y.PosSemidef) (ht : Y.trace.re ≤ 1) :
    ∃ f : Flag, f.p = Y.trace.re ∧ Spectrum (pre ⊗ₖ Y) f.before.x ∧
    ∀ x, Spectrum (post x ⊗ₖ Y) f.after.x := by
  obtain ⟨f,U,s,e,hp,hU,hY,ha,hb⟩ := ordered Y h ht
  refine ⟨f,hp,?_,?_⟩
  · have hi : pre = (1:M)*Matrix.diagonal (fun _ => (1/2:ℂ))*(1:M)ᴴ := by
      ext i j
      simp [pre,Matrix.diagonal_apply,Matrix.one_apply]
    apply product _ _ _ _ _ _ (by simp) hU hi hY _ (beforeOrder e)
    intro i
    fin_cases i
    · change 1/2*(s (e 0):ℂ) = ((f.a/2:ℝ):ℂ)
      rw [ha]; push_cast; ring
    · change 1/2*(s (e 0):ℂ) = ((f.a/2:ℝ):ℂ)
      rw [ha]; push_cast; ring
    · change 1/2*(s (e 1):ℂ) = ((f.b/2:ℝ):ℂ)
      rw [hb]; push_cast; ring
    · change 1/2*(s (e 1):ℂ) = ((f.b/2:ℝ):ℂ)
      rw [hb]; push_cast; ring
  intro x
  apply product _ _ _ _ _ _ hUnitary_isometry hU (rotated x) hY _ (afterOrder x e)
  intro i
  have h₀ : row x (Equiv.swap 0 x 0) = 1/2 := by simp [row]
  have h₁ : row x (Equiv.swap 0 x 1) = 0 := by fin_cases x <;> simp [row,Equiv.swap_apply_def]
  fin_cases i
  · change row x (Equiv.swap 0 x 0) * (s (e 0):ℂ) = ((f.a/2:ℝ):ℂ)
    rw [h₀,ha]; push_cast; ring
  · change row x (Equiv.swap 0 x 0) * (s (e 1):ℂ) = ((f.b/2:ℝ):ℂ)
    rw [h₀,hb]; push_cast; ring
  · change row x (Equiv.swap 0 x 1) * (s (e 0):ℂ) = ((0:ℝ):ℂ)
    rw [h₁]; simp
  · change row x (Equiv.swap 0 x 1) * (s (e 1):ℂ) = ((0:ℝ):ℂ)
    rw [h₁]; simp

end Paired

#print axioms Paired.next
#print axioms Paired.rotated
#print axioms Paired.read_flags
end SixBirdsBH.Closure.Smoothness.GuardedJump
