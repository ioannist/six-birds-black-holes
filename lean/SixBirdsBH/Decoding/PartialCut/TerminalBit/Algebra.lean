import SixBirdsBH.Decoding.PartialCut.TerminalBit.Layer

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.PartialCut.TerminalBit
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Instruments
open SingleBit
variable {W : Type*} [Fintype W] [DecidableEq W]

def support (p : Pauli W) (w : W) : Bool := p.x w || p.z w

theorem local_h_conjugates (x z : Bool) :
    (if x then OneGate.h.matrix else 1)*positiveLocal x z*(if x then OneGate.h.matrix else 1)ᴴ =
      qubitPauli false (x || z) := by
  cases x
  · cases z <;> simp [positiveLocal,qubitPauli]
  · simpa [OneGate.matrix,positiveLocal,SingleClifford.update,phase] using
      SingleClifford.h.conjugate_pauli hadamardCoefficient hadamardCoefficient_norm true false

theorem hTensor_conjugates (p : Pauli W) :
    hTensor p*(positivePauli p).matrix*(hTensor p)ᴴ=(zPauli (support p)).matrix := by
  rw [hTensor,positivePauli_matrix,zPauli_matrix,← FiniteTensor.matrix_conjTranspose,
    ← FiniteTensor.matrix_mul,← FiniteTensor.matrix_mul]
  congr 1
  funext w
  exact local_h_conjugates (p.x w) (p.z w)

theorem terminalLayers_conjugates (p : Pauli W) :
    layerWordMatrix (terminalLayers p)*p.matrix*(layerWordMatrix (terminalLayers p))ᴴ=
      signedFactor p • (zPauli (support p)).matrix := by
  rw [terminalLayers_matrix,Matrix.conjTranspose_mul]
  calc
    _=hTensor p*(rotation p*p.matrix*(rotation p)ᴴ)*(hTensor p)ᴴ := by noncomm_ring
    _=_ := by rw [rotation_conjugates,Matrix.mul_smul,Matrix.smul_mul,hTensor_conjugates]

def weightedParity (p : Pauli W) (b : Basis W) : Bool :=
  decide ((Finset.univ.filter (fun w => support p w && finTwoEquiv (b w))).card%2=1)

theorem local_z_eigen (s : Bool) (b : Qubit) :
    (basisState b).matrix*qubitPauli false s=
      bitSign (s && finTwoEquiv b) • (basisState b).matrix := by
  cases s <;> ext a c <;> fin_cases b <;> fin_cases a <;> fin_cases c <;>
    norm_num [qubitPauli,zMatrix,bitSign,finTwoEquiv,basisState,Density.pure,Matrix.vecMulVec,
      Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]

theorem full_z_kraus_eigen (p : Pauli W) (b : Basis W) :
    (basisState b).matrix*(zPauli (support p)).matrix=
      bitSign (weightedParity p b) • (basisState b).matrix := by
  rw [← tensor_basis_projector b,zPauli_matrix,← FiniteTensor.matrix_mul]
  simp_rw [local_z_eigen]
  rw [tensor_matrix_smul,bitSign_product]
  rfl

theorem terminal_word_eigen (p : Pauli W) (hp : p.matrixᴴ=p.matrix) (q : W)
    (history : MultiHistory (terminalZProgram q (terminalLayers p))) :
    programWord MultiInstruction.instrument _ history*p.matrix=
      bitSign (signBit p ^^ weightedParity p (terminalZOutcome q (terminalLayers p) history)) •
      programWord MultiInstruction.instrument _ history := by
  let U := layerWordMatrix (terminalLayers p)
  let b : Basis W := terminalZOutcome q (terminalLayers p) history
  have hu : Uᴴ*U=1 := layer_word_isometry _
  have hr : U*p.matrix=signedFactor p • ((zPauli (support p)).matrix*U) := by
    calc
      _=(U*p.matrix*Uᴴ)*U := by rw [Matrix.mul_assoc,Matrix.mul_assoc,hu,Matrix.mul_one]
      _=_ := by rw [terminalLayers_conjugates,Matrix.smul_mul]
  unfold terminalZProgram at history ⊢
  rw [layer_final_word,allZ_operator]
  change ((basisState b).matrix*U)*p.matrix=_ • ((basisState b).matrix*U)
  calc
    _=(basisState b).matrix*(U*p.matrix) := by noncomm_ring
    _=(signedFactor p*bitSign (weightedParity p b)) • ((basisState b).matrix*U) := by
      rw [hr,Matrix.mul_smul,← Matrix.mul_assoc,full_z_kraus_eigen,Matrix.smul_mul,smul_smul]
    _=_ := by
      rw [signedFactor_sign p hp]
      change (bitSign (signBit p)*bitSign (weightedParity p b)) • _ = _
      rw [← bitSign_xor]

/-- This generic probabilistic return consumes an actual all-column Kraus
intertwining equation; the terminal construction proves that equation above. -/
theorem readout_point_of_word_eigen (word : List (MultiInstruction W))
    (decode : MultiHistory word → Bool) (P : CMatrix (Basis W) (Basis W))
    (heigen : ∀ h,programWord MultiInstruction.instrument word h*P=
      bitSign (decode h) • programWord MultiInstruction.instrument word h)
    (ρ : Density (Basis W)) (d : Bool) (hs : P*ρ.matrix=bitSign d • ρ.matrix) :
    multiReadout word decode ρ=FiniteLaw.point d := by
  have wrong (h : MultiHistory word) (hd : decode h≠d) :
      programWord MultiInstruction.instrument word h*ρ.matrix=0 := by
    let T := programWord MultiInstruction.instrument word h
    have hh : bitSign (decode h) • (T*ρ.matrix)=bitSign d • (T*ρ.matrix) := by
      calc
        _=(T*P)*ρ.matrix := by rw [heigen h,Matrix.smul_mul]
        _=T*(P*ρ.matrix) := by noncomm_ring
        _=_ := by rw [hs,Matrix.mul_smul]
    ext i j
    have he := congrArg (fun M : CMatrix (Basis W) (Basis W) => M i j) hh
    cases hb : decode h <;> cases hd' : d <;>
      simp only [hb,hd',ne_eq,Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,not_true_eq_false] at hd
    all_goals
      simp [hb,hd',bitSign,Matrix.smul_apply] at he
      change (T*ρ.matrix) i j=0
      first | linear_combination (1/2:ℂ)*he | linear_combination (-1/2:ℂ)*he
  have hz (b : Bool) (hb : b≠d) : (multiReadout word decode ρ).mass b=0 := by
    change (∑ h,if decode h=b then (multiProgram word).probability h ρ else 0)=0
    apply Finset.sum_eq_zero
    intro h _
    split_ifs with he
    · have hw := wrong h (by simpa [he] using hb)
      simp [Instrument.probability,Instrument.branch,krausMap,multiProgram,program,hw]
    · rfl
  apply FiniteLaw.ext
  intro b
  have ht := (multiReadout word decode ρ).total
  cases d <;> cases b <;> simp_all [FiniteLaw.point]

end SixBirdsBH.Decoding.PartialCut.TerminalBit
#print axioms SixBirdsBH.Decoding.PartialCut.TerminalBit.terminalLayers_conjugates
#print axioms SixBirdsBH.Decoding.PartialCut.TerminalBit.full_z_kraus_eigen
#print axioms SixBirdsBH.Decoding.PartialCut.TerminalBit.terminal_word_eigen
#print axioms SixBirdsBH.Decoding.PartialCut.TerminalBit.readout_point_of_word_eigen
