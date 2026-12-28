import SixBirdsBH.Decoding.PartialCut.SingleBit.Layer
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.PartialCut.SingleBit
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Instruments
variable {W : Type*} [Fintype W] [DecidableEq W]
def localAxis (x z : Bool) : Option MeasurementAxis :=
  if x then some .x else if z then some .z else none
def axes (p : Pauli W) : W → Option MeasurementAxis := fun w => localAxis (p.x w) (p.z w)
def positiveLocal (x z : Bool) : CMatrix Qubit Qubit := qubitPauli x (if x then false else z)
def positivePauli (p : Pauli W) : Pauli W := ⟨0,p.x,fun w => if p.x w then false else p.z w⟩
theorem positivePauli_matrix (p : Pauli W) :
    (positivePauli p).matrix = FiniteTensor.matrix (fun w => positiveLocal (p.x w) (p.z w)) := by
  simp [positivePauli,Pauli.matrix,phase,positiveLocal]
theorem positivePauli_hermitian (p : Pauli W) :
    (positivePauli p).matrixᴴ=(positivePauli p).matrix := by
  apply pauli_no_overlap_hermitian _ rfl
  intro w
  cases h : p.x w <;> simp [positivePauli,h]
def localRotate (x z : Bool) : CMatrix Qubit Qubit :=
  if x && z then OneGate.sdg.matrix else 1
theorem localRotate_conjugates (x z : Bool) :
    localRotate x z * qubitPauli x z * (localRotate x z)ᴴ =
      (if x && z then (-Complex.I) else 1) • positiveLocal x z := by
  cases x <;> cases z <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [localRotate,positiveLocal,qubitPauli,xMatrix,zMatrix,OneGate.matrix,
      SingleClifford.matrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,Fin.sum_univ_succ]
def rotation (p : Pauli W) := layerWordMatrix (rotationLayers p)
def signedFactor (p : Pauli W) : ℂ := phase p.phaseIndex * (-Complex.I)^(ySet p).card
theorem rotation_actual_tensor (p : Pauli W) :
    rotation p=FiniteTensor.matrix (fun w => localRotate (p.x w) (p.z w)) := by
  rw [rotation,rotationLayers_matrix,tensorSdg]
  congr 1
  funext w
  simp [localSdg,ySet,localRotate]
theorem rotation_conjugates (p : Pauli W) :
    rotation p*p.matrix*(rotation p)ᴴ=signedFactor p • (positivePauli p).matrix := by
  rw [rotation_actual_tensor,Pauli.matrix,positivePauli_matrix,Matrix.mul_smul,Matrix.smul_mul,
    ← FiniteTensor.matrix_conjTranspose,← FiniteTensor.matrix_mul,← FiniteTensor.matrix_mul]
  simp_rw [localRotate_conjugates]
  rw [tensor_matrix_smul,smul_smul]
  congr 1
  simp [signedFactor,Finset.prod_ite,ySet]
theorem signedFactor_square (p : Pauli W) (hp : p.matrixᴴ=p.matrix) :
    signedFactor p*signedFactor p=1 := by
  let U := rotation p
  let Q := (positivePauli p).matrix
  have hu : Uᴴ*U=1 := layer_word_isometry _
  have huv : U*Uᴴ=1 := mul_eq_one_comm.mp hu
  have hq : Q*Q=1 := by
    have hh : (positivePauli p).matrixᴴ*(positivePauli p).matrix=1 := (positivePauli p).isometry
    rwa [positivePauli_hermitian] at hh
  have pp : p.matrix*p.matrix=1 := by simpa only [hp] using (show p.matrixᴴ*p.matrix=1 from p.isometry)
  have hh : (signedFactor p*signedFactor p) • (1 : CMatrix (Basis W) (Basis W))=1 := by
    calc
      _=(signedFactor p • Q)*(signedFactor p • Q) := by
        rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hq]
      _=(U*p.matrix*Uᴴ)*(U*p.matrix*Uᴴ) := by rw [rotation_conjugates]
      _=U*(p.matrix*(Uᴴ*U)*p.matrix)*Uᴴ := by noncomm_ring
      _=1 := by rw [hu,Matrix.mul_one,pp,Matrix.mul_one,huv]
  have he := congrArg (fun M : CMatrix (Basis W) (Basis W) => M (fun _ => 0) (fun _ => 0)) hh
  simpa using he
theorem signedFactor_cases (p : Pauli W) (hp : p.matrixᴴ=p.matrix) :
    signedFactor p=1 ∨ signedFactor p= -1 := by
  have h := signedFactor_square p hp
  have hf : (signedFactor p-1)*(signedFactor p+1)=0 := by linear_combination h
  rcases mul_eq_zero.mp hf with he|he
  · exact Or.inl (sub_eq_zero.mp he)
  · exact Or.inr (eq_neg_iff_add_eq_zero.mpr he)
def signBit (p : Pauli W) : Bool := decide (signedFactor p= -1)
theorem signedFactor_sign (p : Pauli W) (hp : p.matrixᴴ=p.matrix) :
    signedFactor p=(if signBit p then (-1:ℂ) else 1) := by
  rcases signedFactor_cases p hp with h|h <;> simp [signBit,h]
def localBit : (a : Option MeasurementAxis) → LocalOutcome a → Bool
  | none,_ => false
  | some _,b => finTwoEquiv b
def bitSign (b : Bool) : ℂ := if b then -1 else 1
set_option maxHeartbeats 800000 in
theorem local_measurement_eigen (x z : Bool) (h : LocalOutcome (localAxis x z)) :
    (localMeasurement (localAxis x z)).op h () * positiveLocal x z =
      bitSign (localBit (localAxis x z) h) • (localMeasurement (localAxis x z)).op h () := by
  have hz (b : Qubit) : zPOVM.effect b*zMatrix=bitSign (finTwoEquiv b) • zPOVM.effect b := by
    ext a c
    fin_cases b <;> fin_cases a <;> fin_cases c <;>
      norm_num [zPOVM,bitSign,finTwoEquiv,basisState,Density.pure,Matrix.vecMulVec,zMatrix,
        Matrix.mul_apply,Fin.sum_univ_succ]
  have hh : hUnitaryᴴ*xMatrix=zMatrix*hUnitaryᴴ := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [hUnitary,OneGate.matrix,SingleClifford.matrix,xMatrix,zMatrix,
        Matrix.mul_apply,Matrix.conjTranspose_apply,hadamardCoefficient_star,Fin.sum_univ_succ]
  cases x <;> cases z <;>
    simp only [positiveLocal,qubitPauli,Bool.false_eq_true,ite_false,ite_true,Matrix.one_mul,Matrix.mul_one]
  · simp [localAxis,localMeasurement,localBit,bitSign]
  · exact hz h
  all_goals
    change (hUnitary*zPOVM.effect h*hUnitaryᴴ)*xMatrix =
      bitSign (finTwoEquiv h) • (hUnitary*zPOVM.effect h*hUnitaryᴴ)
    calc
      _=hUnitary*zPOVM.effect h*(hUnitaryᴴ*xMatrix) := by noncomm_ring
      _=hUnitary*(zPOVM.effect h*zMatrix)*hUnitaryᴴ := by rw [hh]; noncomm_ring
      _=_ := by rw [hz]; simp only [Matrix.mul_smul,Matrix.smul_mul]

def outcomeParity (p : Pauli W) (h : LayerOutcome (axes p)) : Bool :=
  decide ((Finset.univ.filter (fun w => localBit (axes p w) (h w))).card % 2=1)
def measurementKraus (p : Pauli W) (h : LayerOutcome (axes p)) := (pauliLayerUnit (axes p)).op h ()
theorem bitSign_product (b : W → Bool) :
    (∏ w,bitSign (b w)) = bitSign (decide ((Finset.univ.filter (fun w => b w)).card%2=1)) := by
  simp only [bitSign]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const,one_pow,mul_one]
  rw [neg_one_pow_eq_pow_mod_two]
  have hm : (Finset.univ.filter (fun w => b w)).card%2<2 := Nat.mod_lt _ (by omega)
  by_cases he : (Finset.univ.filter (fun w => b w)).card%2=1
  · simp [he]
  · have hz : (Finset.univ.filter (fun w => b w)).card%2=0 := by omega
    simp [he,hz]
theorem measurementKraus_eigen (p : Pauli W) (h : LayerOutcome (axes p)) :
    measurementKraus p h*(positivePauli p).matrix =
      bitSign (outcomeParity p h) • measurementKraus p h := by
  change FiniteTensor.matrix (fun w => (localMeasurement (axes p w)).op (h w) ()) * _ = _
  rw [positivePauli_matrix,← FiniteTensor.matrix_mul]
  simp_rw [axes,local_measurement_eigen]
  rw [tensor_matrix_smul,bitSign_product]
  rfl
end SixBirdsBH.Decoding.PartialCut.SingleBit
#print axioms SixBirdsBH.Decoding.PartialCut.SingleBit.rotation_conjugates
#print axioms SixBirdsBH.Decoding.PartialCut.SingleBit.signedFactor_sign
#print axioms SixBirdsBH.Decoding.PartialCut.SingleBit.local_measurement_eigen
#print axioms SixBirdsBH.Decoding.PartialCut.SingleBit.measurementKraus_eigen
