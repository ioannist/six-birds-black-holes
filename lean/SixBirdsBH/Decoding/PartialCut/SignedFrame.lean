import SixBirdsBH.Decoding.PartialCut.LogicalCleaning

noncomputable section
open scoped BigOperators Matrix Kronecker CharTwo ComplexOrder
namespace SixBirdsBH.Decoding.PartialCut
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem bool_dot_count (x z : W → Bool) :
    (fun w => bitValue (x w)) ⬝ᵥ (fun w => bitValue (z w)) =
      ((Finset.univ.filter (fun w => x w && z w)).card : ZMod 2) := by
  have he (w : W) : bitValue (x w) * bitValue (z w) = if x w && z w then 1 else 0 := by
    cases x w <;> cases z w <;> decide
  simp only [dotProduct, he]
  rw [Finset.sum_ite]
  simp

/-- Actual signed matrix commutation is computed by the full binary pairing;
the phase of either input Pauli is retained, not chosen from this relation. -/
theorem pauli_pairing_commutation (p q : Pauli W) :
    p.matrix * q.matrix = (-1 : ℂ) ^ (labelPairing p.binary q.binary).val • (q.matrix * p.matrix) := by
  let a := (Finset.univ.filter (fun w => p.z w && q.x w)).card
  let b := (Finset.univ.filter (fun w => q.z w && p.x w)).card
  let T := FiniteTensor.matrix (fun w => qubitPauli (p.x w ^^ q.x w) (p.z w ^^ q.z w))
  have hp : p.matrix*q.matrix=(phase p.phaseIndex*phase q.phaseIndex*(-1 : ℂ)^a) • T := by
    rw [← Pauli.multiply_matrix]
    change phase (p.multiply q).phaseIndex • T = _
    rw [Pauli.multiply_phase]
  have hq : q.matrix*p.matrix=(phase p.phaseIndex*phase q.phaseIndex*(-1 : ℂ)^b) • T := by
    rw [← Pauli.multiply_matrix]
    change phase (q.multiply p).phaseIndex •
      FiniteTensor.matrix (fun w => qubitPauli (q.x w ^^ p.x w) (q.z w ^^ p.z w)) = _
    rw [Pauli.multiply_phase]
    simp only [T,b,Bool.xor_comm,mul_comm]
  have hab : labelPairing p.binary q.binary = ((a+b : ℕ) : ZMod 2) := by
    rw [labelPairing_apply]
    change (fun w => bitValue (p.x w)) ⬝ᵥ (fun w => bitValue (q.z w)) +
      (fun w => bitValue (p.z w)) ⬝ᵥ (fun w => bitValue (q.x w)) = _
    rw [bool_dot_count, bool_dot_count]
    simp only [a,b,Nat.cast_add,Bool.and_comm,add_comm]
  have hs : (-1 : ℂ) ^ (labelPairing p.binary q.binary).val = (-1 : ℂ) ^ (a+b) := by
    rw [hab, ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]
  rw [hp, hq, smul_smul, hs, pow_add]
  rcases neg_one_pow_eq_or ℂ b with hb | hb <;> rw [hb] <;> congr 1 <;> ring

theorem pauli_pairing_zero_commute (p q : Pauli W) (h : labelPairing p.binary q.binary = 0) :
    p.matrix * q.matrix = q.matrix * p.matrix := by
  rw [pauli_pairing_commutation, h]
  simp

theorem pauli_pairing_one_anticommute (p q : Pauli W) (h : labelPairing p.binary q.binary = 1) :
    p.matrix * q.matrix = -(q.matrix * p.matrix) := by
  rw [pauli_pairing_commutation, h]
  rw [show (1 : ZMod 2).val = 1 by decide, pow_one, neg_one_smul]

theorem pairing_accessPauli (A : Finset W) (p q : Pauli W) (hp : p.binary ∈ supportedOn A) :
    labelPairing (accessPauli A p).binary (accessPauli A q).binary = labelPairing p.binary q.binary := by
  have hsum (f : W → ZMod 2) : (∑ w, f w) =
      (∑ a : Selected A, f a.val) + ∑ b : Unselected A, f b.val := by
    simpa only [Fintype.sum_sum_type, physicalAccessWires, Equiv.coe_fn_symm_mk]
      using ((physicalAccessWires A).symm.sum_comp f).symm
  have hx (b : Unselected A) : bitValue (p.x b.val) = 0 := (hp b.val (Finset.mem_compl.mpr b.property)).1
  have hz (b : Unselected A) : bitValue (p.z b.val) = 0 := (hp b.val (Finset.mem_compl.mpr b.property)).2
  simp only [labelPairing_apply, dotProduct, Pauli.binary, accessPauli]
  rw [hsum, hsum]
  simp only [hx,hz,zero_mul,Finset.sum_const_zero,add_zero]

theorem pauli_no_overlap_hermitian (p : Pauli W) (hphase : p.phaseIndex = 0)
    (hbits : ∀ w, (p.x w && p.z w) = false) : p.matrixᴴ = p.matrix := by
  rw [Pauli.matrix, hphase]
  simp only [phase, Fin.val_zero, pow_zero, one_smul, ← FiniteTensor.matrix_conjTranspose]
  congr 1
  funext w
  have hw := hbits w
  cases hx : p.x w <;> cases hz : p.z w <;>
    simp only [hx,hz,Bool.and_false,Bool.false_and,Bool.true_and] at hw ⊢
  · simp [qubitPauli]
  · ext a b; fin_cases a <;> fin_cases b <;> norm_num [qubitPauli,zMatrix,Matrix.conjTranspose_apply]
  · ext a b; fin_cases a <;> fin_cases b <;> norm_num [qubitPauli,xMatrix,Matrix.conjTranspose_apply]
  · contradiction

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def diaryAxis (b : Bool) (d : D) : BinaryLabel (ClassicalWires D F Z) :=
  if b then zLabel (.inl d) else xLabel (.inl d)

theorem diaryAxis_blank_orthogonal (b : Bool) (d : D) :
    diaryAxis (F:=F) (Z:=Z) b d ∈ labelPairing.orthogonal blankLabels := by
  rw [blank_orthogonal_iff]
  intro z
  cases b <;> simp [diaryAxis,xLabel,zLabel,Pi.single_apply]

theorem blank_pairing_zero (s t : BinaryLabel (ClassicalWires D F Z))
    (hs : s ∈ blankLabels) (ht : t ∈ blankLabels) : labelPairing s t = 0 := by
  simp [labelPairing_apply,dotProduct,hs.1,ht.1]

theorem corrected_pairing (v w s t : BinaryLabel (ClassicalWires D F Z))
    (hv : v ∈ labelPairing.orthogonal blankLabels) (hw : w ∈ labelPairing.orthogonal blankLabels)
    (hs : s ∈ blankLabels) (ht : t ∈ blankLabels) :
    labelPairing (v+s) (w+t) = labelPairing v w := by
  have hsv : labelPairing s v = 0 := hv s hs
  have htv : labelPairing t v = 0 := hv t ht
  have hsw : labelPairing s w = 0 := hw s hs
  have hvt : labelPairing v t = 0 := (pairing_symm v t).trans htv
  simp only [map_add, LinearMap.add_apply]
  rw [hvt, hsw, blank_pairing_zero s t hs ht]
  simp

variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem successful_axis_witness (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :
    ∃ s ∈ (blankLabels (D:=D) (F:=F) (Z:=Z)),
      (pauliAfter (S.compiled c.val) ((labelPauli (diaryAxis b d)).multiply (blankPauli s))).binary ∈
        supportedOn (accessSet (order:=order) c J) := by
  apply signed_cleaning_witness
  have hd := successful_diary_cleanable S c J hs d
  cases b
  · exact hd.1
  · exact hd.2

def logicalCorrection (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :=
  Classical.choose (successful_axis_witness S c J hs b d)

theorem logicalCorrection_mem (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :
    logicalCorrection S c J hs b d ∈ (blankLabels (D:=D) (F:=F) (Z:=Z)) :=
  (Classical.choose_spec (successful_axis_witness S c J hs b d)).1

def inputLogical (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :=
  (labelPauli (diaryAxis b d)).multiply (blankPauli (logicalCorrection S c J hs b d))

def physicalLogical (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :=
  pauliAfter (S.compiled c.val) (inputLogical S c J hs b d)

def radiationLogical (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :=
  accessPauli (accessSet (order:=order) c J) (physicalLogical S c J hs b d)

theorem physicalLogical_supported (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :
    (physicalLogical S c J hs b d).binary ∈ supportedOn (accessSet (order:=order) c J) :=
  (Classical.choose_spec (successful_axis_witness S c J hs b d)).2

theorem inputLogical_binary (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :
    (inputLogical S c J hs b d).binary = diaryAxis b d + logicalCorrection S c J hs b d := by
  rw [inputLogical, Pauli.binary_multiply, labelPauli_binary,
    blankPauli_binary _ (logicalCorrection_mem S c J hs b d)]

theorem radiationLogical_pairing (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J)
    (b b' : Bool) (d e : D) :
    labelPairing (radiationLogical S c J hs b d).binary (radiationLogical S c J hs b' e).binary =
      labelPairing (diaryAxis (F:=F) (Z:=Z) b d) (diaryAxis b' e) := by
  rw [radiationLogical, radiationLogical, pairing_accessPauli _ _ _ (physicalLogical_supported S c J hs b d)]
  unfold physicalLogical
  rw [← wordBinary_actual, ← wordBinary_actual, wordBinary_pairing,
    inputLogical_binary, inputLogical_binary]
  exact corrected_pairing _ _ _ _ (diaryAxis_blank_orthogonal b d)
    (diaryAxis_blank_orthogonal b' e) (logicalCorrection_mem S c J hs b d)
    (logicalCorrection_mem S c J hs b' e)

theorem radiationLogical_same_commute (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d e : D) :
    (radiationLogical S c J hs b d).matrix * (radiationLogical S c J hs b e).matrix =
      (radiationLogical S c J hs b e).matrix * (radiationLogical S c J hs b d).matrix := by
  apply pauli_pairing_zero_commute
  rw [radiationLogical_pairing]
  cases b <;> simp [diaryAxis,xLabel,zLabel,dotProduct,labelPairing_apply]

theorem radiationLogical_pair_anticommute (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (d : D) :
    (radiationLogical S c J hs false d).matrix * (radiationLogical S c J hs true d).matrix =
      -((radiationLogical S c J hs true d).matrix * (radiationLogical S c J hs false d).matrix) := by
  apply pauli_pairing_one_anticommute
  rw [radiationLogical_pairing]
  simp [diaryAxis, pairing_z_right, xLabel, Pi.single_apply]

theorem radiationLogical_other_commute (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (d e : D) (hde : d ≠ e) :
    (radiationLogical S c J hs false d).matrix * (radiationLogical S c J hs true e).matrix =
      (radiationLogical S c J hs true e).matrix * (radiationLogical S c J hs false d).matrix := by
  apply pauli_pairing_zero_commute
  rw [radiationLogical_pairing]
  simp [diaryAxis, pairing_z_right, xLabel, Pi.single_apply, hde, Ne.symm hde]

theorem inputLogical_phase (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :
    (inputLogical S c J hs b d).phaseIndex = 0 := by
  apply Fin.ext
  simp [inputLogical, labelPauli, blankPauli, zPauli, Pauli.multiply]

theorem inputLogical_no_overlap (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :
    ∀ w, ((inputLogical S c J hs b d).x w && (inputLogical S c J hs b d).z w) = false := by
  intro w
  have hc := logicalCorrection_mem S c J hs b d
  have hm : bitValue ((inputLogical S c J hs b d).x w) *
      bitValue ((inputLogical S c J hs b d).z w) = 0 := by
    change (inputLogical S c J hs b d).binary.1 w * (inputLogical S c J hs b d).binary.2 w = 0
    simp only [inputLogical_binary]
    rcases w with dw | fw | zw <;> cases b <;>
      simp [diaryAxis,xLabel,zLabel,hc.1,hc.2.1,hc.2.2,Pi.single_apply]
  cases hx : (inputLogical S c J hs b d).x w <;>
    cases hz : (inputLogical S c J hs b d).z w <;> simp_all [bitValue]

theorem inputLogical_hermitian (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :
    (inputLogical S c J hs b d).matrixᴴ = (inputLogical S c J hs b d).matrix :=
  pauli_no_overlap_hermitian _ (inputLogical_phase S c J hs b d) (inputLogical_no_overlap S c J hs b d)

theorem physicalLogical_hermitian (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :
    (physicalLogical S c J hs b d).matrixᴴ = (physicalLogical S c J hs b d).matrix := by
  unfold physicalLogical
  rw [← pauliAfter_matrix, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, inputLogical_hermitian]
  rw [Matrix.mul_assoc]

theorem radiationLogical_hermitian (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :
    (radiationLogical S c J hs b d).matrixᴴ = (radiationLogical S c J hs b d).matrix := by
  classical
  have hp := supported_pauli_matrix_return _ _ (physicalLogical_supported S c J hs b d)
  have hh := congrArg (relocate (physicalSelectionChart (accessSet (order:=order) c J)))
    (physicalLogical_hermitian S c J hs b d)
  rw [relocate_adjoint, hp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at hh
  exact tensor_identity_injective _ _ hh

theorem inputLogical_blankX (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :
    ∀ z : Z, (inputLogical S c J hs b d).x (.inr (.inr z)) = false := by
  intro z
  apply (bitValue_zero _).mp
  change (inputLogical S c J hs b d).binary.1 (.inr (.inr z)) = 0
  rw [inputLogical_binary]
  have hc := logicalCorrection_mem S c J hs b d
  cases b <;> simp [diaryAxis,xLabel,zLabel,hc.1,Pi.single_apply]

theorem evolved_attached_source_left_fixed (S : LegalSchedule order) (c : EvaporationClock n)
    (p : Pauli (ClassicalWires D F Z)) (hblank : ∀ z : Z, p.x (.inr (.inr z)) = false) :
    let M := relocate (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F))
      (evolvedAttached (S.compiled c.val) p).matrix
    M * (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val).matrix =
      (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val).matrix := by
  dsimp only
  let U := S.cumulative c.val ⊗ₖ (1 : CMatrix (Basis (D ⊕ F)) (Basis (D ⊕ F)))
  let P := relocate (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F)) (inputAttachedPauli p).matrix
  let ρ := coherentInitial (D:=D) (F:=F) (Z:=Z)
  have hU : Uᴴ*U=1 :=
    local_product_isometry _ 1 (S.cumulative_isClifford c.val).1 (by simp [IsEncoding])
  have hP : P*ρ.matrix=ρ.matrix := input_attached_pauli_source_left_fixed p hblank
  rw [evolved_attached_matrix, S.compiled_matrix]
  change (U*P*Uᴴ)*(U*ρ.matrix*Uᴴ)=U*ρ.matrix*Uᴴ
  calc
    _ = U*(P*((Uᴴ*U)*ρ.matrix))*Uᴴ := by noncomm_ring
    _ = U*(P*ρ.matrix)*Uᴴ := by rw [hU]; simp only [Matrix.one_mul]
    _ = _ := by rw [hP]

theorem logical_original_source_left_fixed (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :
    let M := relocate (sumBasisEquiv (ClassicalWires D F Z) (D ⊕ F))
      (evolvedAttached (S.compiled c.val) (inputLogical S c J hs b d)).matrix
    M * (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val).matrix =
      (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val).matrix :=
  evolved_attached_source_left_fixed S c _ (inputLogical_blankX S c J hs b d)

end SixBirdsBH.Decoding.PartialCut

#print axioms SixBirdsBH.Decoding.PartialCut.pauli_pairing_commutation
#print axioms SixBirdsBH.Decoding.PartialCut.radiationLogical_pairing
#print axioms SixBirdsBH.Decoding.PartialCut.radiationLogical_same_commute
#print axioms SixBirdsBH.Decoding.PartialCut.radiationLogical_pair_anticommute
#print axioms SixBirdsBH.Decoding.PartialCut.radiationLogical_other_commute
#print axioms SixBirdsBH.Decoding.PartialCut.radiationLogical_hermitian
#print axioms SixBirdsBH.Decoding.PartialCut.logical_original_source_left_fixed
