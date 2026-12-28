import SixBirdsBH.Closure.Smoothness.LaboratoryFrame

/-! Isolated, compensated finite controls and the occupied overlap.
The handler clock is not used to estimate any internal pulse area. -/
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator Real Kronecker
namespace SixBirdsBH.Closure.Smoothness.PhysicalProcessor
open SixBirdsQGGR OccupiedContact PeriodMatchedSelector ControlledWordBounds
  SpectralContact ReadoutReplacements
open SixBirdsBH.Evaporation (Qubit)
set_option synthInstance.maxSize 1400
set_option maxHeartbeats 1400000
variable {J : Type} [Fintype J] [DecidableEq J] {A : CMatrix J J}

theorem isolated (ha : A.IsHermitian) (t : ℝ) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ t' : ℝ, |t'-t| ≤ η → Close (run A 0 t') (run A 0 t) b := by
  refine ⟨tolerance b (bound ha 0),?_,fun t' ht =>
    ⟨unitary ha 0 t',unitary ha 0 t,area ha 0 t t' b hb hu ht⟩⟩
  unfold tolerance bound
  positivity

theorem nominal (A : CMatrix J J) : run A 0 (-π/2) = fire A := by
  simp [SpectralContact.run,fire,rate]

theorem involutive (h : A*A=1) : fire (1-A) = A := by
  ext i j
  let v : J → ℂ := ket j
  let w := A *ᵥ v
  have hw : A *ᵥ w = v := by rw [show w = A *ᵥ v from rfl,Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
  have hp := inactive (1-A) (v+w) (by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_add,hw,show A *ᵥ v = w from rfl,add_comm]
    abel)
  have hn := eigen (rate • (1-A)) (v-w) (rate+rate) (by
    rw [Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_sub,hw,
      show A *ᵥ v = w from rfl, add_smul,← smul_add]
    congr 1
    abel)
  have hm : Complex.exp (rate+rate) = -1 := by
    rw [Complex.exp_add,show Complex.exp rate = -Complex.I from Complex.exp_neg_pi_div_two_mul_I,
      neg_mul_neg,Complex.I_mul_I]
  change fire (1-A) *ᵥ (v-w) = _ at hn
  rw [Matrix.mulVec_sub,hm,neg_smul,one_smul] at hn
  rw [Matrix.mulVec_add] at hp
  have hc : fire (1-A) *ᵥ v = w := by
    funext a
    have u := congrFun hp a
    have z := congrFun hn a
    simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply] at u z
    linear_combination u / 2 + z / 2
  simpa only [v,w,ket,Matrix.mulVec_single_one] using congrFun hc i

def P : CMatrix Qubit Qubit := !![0,0;0,1]
def S : CMatrix Qubit Qubit := !![1,0;0,Complex.I]
def H : CMatrix Qubit Qubit := ((√2:ℝ)⁻¹:ℂ) • !![1,1;1,-1]
def overlap := P ⊗ₖ X
def correction := S ⊗ₖ (1 : CMatrix Qubit Qubit)
def CX := (1-P) ⊗ₖ (1 : CMatrix Qubit Qubit) + P ⊗ₖ X

theorem gates : fire (1-H) = H ∧ fire (1-X) = X ∧ fire (-P) = S := by
  have hh : ((√2:ℝ):ℂ) ^ 2 = 2 := by norm_cast; norm_num
  have hr : ((√2:ℝ):ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2:ℝ) ≠ 0)
  refine ⟨involutive ?_,involutive ?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [H,Matrix.mul_apply] <;> field_simp <;>
      linear_combination -hh
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [X,Matrix.mul_apply]
  · have hs : fire (-P) *ᵥ ket 0 = ket 0 := inactive _ _ (by
      funext i; fin_cases i <;> simp [P,ket])
    have he := eigen (rate • (-P)) (ket 1) (-rate) (by
      rw [Matrix.smul_mulVec,Matrix.neg_mulVec,show P *ᵥ ket 1 = ket 1 by
        funext i; fin_cases i <;> simp [P,ket],smul_neg,neg_smul])
    rw [show Complex.exp (-rate) = Complex.I by
      rw [show -rate = (π:ℂ)/2 * Complex.I by unfold rate;ring,Complex.exp_pi_div_two_mul_I]] at he
    change fire (-P) *ᵥ ket 1 = _ at he
    simp only [ket,Matrix.mulVec_single_one] at hs he
    ext i j
    fin_cases j
    · have heq := congrFun hs i
      fin_cases i <;> simpa [S,Pi.single_apply] using heq
    · have heq := congrFun he i
      fin_cases i <;> simpa [S,Pi.single_apply] using heq

theorem hermitians : H.IsHermitian ∧ X.IsHermitian ∧ P.IsHermitian ∧ overlap.IsHermitian := by
  have hp : P.IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P,Matrix.conjTranspose_apply]
  have hx : X.IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X,Matrix.conjTranspose_apply]
  refine ⟨?_,hx,hp,?_⟩
  · unfold Matrix.IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H,Matrix.conjTranspose_apply]
  · rw [Matrix.IsHermitian,overlap,Matrix.conjTranspose_kronecker,hp.eq,hx.eq]

theorem quiet (a : Qubit) :
    fire overlap *ᵥ ket ((0:Qubit),a) = ket (0,a) := by
  apply inactive
  rw [ket,Matrix.mulVec_single_one]
  funext i
  obtain ⟨i,j⟩ := i
  fin_cases i <;> simp [overlap,P]

theorem driven (a : Qubit) :
    fire overlap *ᵥ ket ((1:Qubit),a) = -Complex.I • ket (1,1-a) := by
  apply transfer
  all_goals
    rw [ket,Matrix.mulVec_single_one]
    funext i
    obtain ⟨i,j⟩ := i
    fin_cases i <;> fin_cases j <;> fin_cases a <;> norm_num [overlap,P,X,ket,Pi.single_apply]

theorem controlled : correction * fire overlap = CX := by
  ext ⟨i,j⟩ ⟨k,l⟩
  have eq (a : Qubit) :
      (correction * fire overlap) *ᵥ ket (a,l) = correction *ᵥ (fire overlap *ᵥ ket (a,l)) :=
    (Matrix.mulVec_mulVec _ _ _).symm
  fin_cases k
  · have hh := eq 0
    rw [quiet] at hh
    simp only [ket,Matrix.mulVec_single_one] at hh
    convert congrFun hh (i,j) using 1
    fin_cases i <;> simp [CX,correction,P,S,Matrix.one_apply]
  · have hh := eq 1
    rw [driven,Matrix.mulVec_smul] at hh
    simp only [ket,Matrix.mulVec_single_one] at hh
    convert congrFun hh (i,j) using 1
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      norm_num [CX,correction,P,S,X,Matrix.one_apply,Complex.I_mul_I]

/-- At the perfect copy the target starts at zero. At an occupied
error it starts at one, keeping its actual coherent branch. -/
theorem copy (c t : Qubit) :
    (correction * fire overlap) *ᵥ ket (c,t) = ket (c,c+t) := by
  rw [controlled,ket,Matrix.mulVec_single_one]
  funext i
  obtain ⟨i,j⟩ := i
  fin_cases i <;> fin_cases j <;> fin_cases c <;> fin_cases t <;>
    norm_num [CX,ket,P,X,Matrix.one_apply,Pi.single_apply]
  decide

/-- The diagonal thermal target is *independent* at the current
contact. Its X moment, including either sign of the control, vanishes. -/
def thermalBit (δ : ℝ) : CMatrix Qubit Qubit := Matrix.diagonal ![1-δ,δ]

theorem overlap_mean (ρ : CMatrix Qubit Qubit) (δ : ℝ) :
    (overlap * (ρ ⊗ₖ thermalBit δ)).trace = 0 := by
  rw [overlap,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker]
  have h : (X * thermalBit δ).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply]
    simp [X,thermalBit]
  rw [h,mul_zero]

#print axioms quiet
#print axioms driven
#print axioms controlled
#print axioms copy
#print axioms overlap_mean

#print axioms isolated
#print axioms nominal
#print axioms involutive
#print axioms gates
#print axioms hermitians
