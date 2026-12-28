import SixBirdsBH.Decoding.PartialCut.ClassicalKernel

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.PartialCut
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

abbrev ClassicalSuccess (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) := DescriptiveRecovery
  (fun l : (D → Bool) × (F → Bool) => classicalAccessDensity S c J l.1 l.2) Prod.fst

theorem classical_input_complement_diaryX_zero (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J)
    (v : BinaryLabel (ClassicalWires D F Z))
    (hv : v ∈ inputComplement (S.compiled c.val) (accessSet (order:=order) c J))
    (hb : v ∈ labelPairing.orthogonal blankLabels) : ∀ d : D, v.1 (.inl d) = 0 := by
  let p := labelPauli v
  have hp : p.binary = v := labelPauli_binary v
  have hr : rawPauli p = p := rfl
  have hafter : (pauliAfter (S.compiled c.val) (rawPauli p)).binary = wordBinary (S.compiled c.val) v := by
    rw [hr,← wordBinary_actual,hp]
  have hblank : ∀ z : Z, p.x (.inr (.inr z)) = false := by
    intro z
    apply (bitValue_zero _).mp
    have hz := (blank_orthogonal_iff v).mp hb z
    simpa only [← hp,Pauli.binary] using hz
  have haccess : ∀ a ∈ accessSet (order:=order) c J,
      (pauliAfter (S.compiled c.val) (rawPauli p)).x a = false ∧
      (pauliAfter (S.compiled c.val) (rawPauli p)).z a = false := by
    intro a ha
    have hv' := hv a ha
    constructor
    · apply (bitValue_zero _).mp
      exact (congrFun (congrArg Prod.fst hafter) a).trans hv'.1
    · apply (bitValue_zero _).mp
      exact (congrFun (congrArg Prod.snd hafter) a).trans hv'.2
  have hd := classical_source_kernel_diaryX_zero S c J hs p hblank haccess
  intro d
  rw [← congrFun (congrArg Prod.fst hp) (.inl d)]
  exact (bitValue_zero _).mpr (hd d)

theorem classical_diaryZ_cleanable (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :
    zLabel (.inl d) ∈ inputAccess (S.compiled c.val) (accessSet (order:=order) c J) ⊔ blankLabels := by
  apply (cleanable_iff_annihilates_complement labelPairing pairing_nondegenerate pairing_refl
    (inputAccess (S.compiled c.val) (accessSet (order:=order) c J))
    (inputComplement (S.compiled c.val) (accessSet (order:=order) c J)) blankLabels
    (input_access_orthogonal _ _) (zLabel (.inl d))).mpr
  intro b hb
  exact (pairing_z_right b (.inl d)).trans
    (classical_input_complement_diaryX_zero S c J hs b hb.1 hb.2 d)

theorem classical_diaryZ_witness (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :
    ∃ s ∈ (blankLabels (D:=D) (F:=F) (Z:=Z)),
      (pauliAfter (S.compiled c.val) ((labelPauli (zLabel (.inl d))).multiply (blankPauli s))).binary ∈
        supportedOn (accessSet (order:=order) c J) :=
  signed_cleaning_witness _ _ _ (classical_diaryZ_cleanable S c J hs d)

def classicalCorrection (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :=
  Classical.choose (classical_diaryZ_witness S c J hs d)

theorem classicalCorrection_mem (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :
    classicalCorrection S c J hs d ∈ (blankLabels (D:=D) (F:=F) (Z:=Z)) :=
  (Classical.choose_spec (classical_diaryZ_witness S c J hs d)).1

def classicalInputZ (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :=
  (labelPauli (zLabel (.inl d))).multiply (blankPauli (classicalCorrection S c J hs d))

def classicalPhysicalZ (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :=
  pauliAfter (S.compiled c.val) (classicalInputZ S c J hs d)

def classicalRadiationZ (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :=
  accessPauli (accessSet (order:=order) c J) (classicalPhysicalZ S c J hs d)

theorem classicalPhysicalZ_supported (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :
    (classicalPhysicalZ S c J hs d).binary ∈ supportedOn (accessSet (order:=order) c J) :=
  (Classical.choose_spec (classical_diaryZ_witness S c J hs d)).2

theorem classicalInputZ_binary (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :
    (classicalInputZ S c J hs d).binary = zLabel (.inl d) + classicalCorrection S c J hs d := by
  rw [classicalInputZ,Pauli.binary_multiply,labelPauli_binary,
    blankPauli_binary _ (classicalCorrection_mem S c J hs d)]

theorem classicalInputZ_phase (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :
    (classicalInputZ S c J hs d).phaseIndex = 0 := by
  apply Fin.ext
  simp [classicalInputZ,labelPauli,blankPauli,zPauli,Pauli.multiply]

theorem classicalInputZ_x_zero (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :
    ∀ w, (classicalInputZ S c J hs d).x w = false := by
  intro w
  apply (bitValue_zero _).mp
  change (classicalInputZ S c J hs d).binary.1 w = 0
  rw [classicalInputZ_binary]
  simp [zLabel,(classicalCorrection_mem S c J hs d).1]

theorem classicalInputZ_zero_left (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :
    (classicalInputZ S c J hs d).matrix * (basisState (zeroWord (ClassicalWires D F Z))).matrix =
      (basisState (zeroWord (ClassicalWires D F Z))).matrix := by
  have he : classicalInputZ S c J hs d = zPauli (classicalInputZ S c J hs d).z := by
    apply Pauli.ext_labels
    · exact classicalInputZ_phase S c J hs d
    · exact classicalInputZ_x_zero S c J hs d
    · intro w; rfl
  rw [congrArg Pauli.matrix he]
  exact zPauli_zero_left _

theorem classicalInputZ_flip_pairing (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D)
    (diary : D → Bool) (formation : F → Bool) :
    labelPairing (classicalInputZ S c J hs d).binary
      (flipPauli (classicalFlags (Z:=Z) diary formation)).binary = bitValue (diary d) := by
  have hf : (flipPauli (classicalFlags (Z:=Z) diary formation)).binary ∈
      labelPairing.orthogonal (blankLabels (D:=D) (F:=F) (Z:=Z)) := by
    rw [blank_orthogonal_iff]
    intro z
    simp [flipPauli,Pauli.binary,classicalFlags,bitValue]
  have hz : labelPairing (classicalCorrection S c J hs d)
      (flipPauli (classicalFlags (Z:=Z) diary formation)).binary = 0 :=
    hf _ (classicalCorrection_mem S c J hs d)
  rw [classicalInputZ_binary,map_add,LinearMap.add_apply,hz,add_zero,pairing_symm,pairing_z_right]
  rfl

/-- Source eigenvalue is the actual original diary bit for EVERY formation
row; neither coherent success nor a supplied eigenframe is assumed. -/
theorem classicalInputZ_source_eigen (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D)
    (diary : D → Bool) (formation : F → Bool) :
    (classicalInputZ S c J hs d).matrix * (classicalConditioned (Z:=Z) diary formation).matrix =
      (if diary d then (-1 : ℂ) else 1) • (classicalConditioned (Z:=Z) diary formation).matrix := by
  let Q := classicalInputZ S c J hs d
  let P := flipPauli (classicalFlags (Z:=Z) diary formation)
  let ρ := basisState (zeroWord (ClassicalWires D F Z))
  have hz : Q.matrix * ρ.matrix = ρ.matrix := classicalInputZ_zero_left S c J hs d
  have hρ : P.matrix*ρ.matrix*P.matrixᴴ = (classicalConditioned (Z:=Z) diary formation).matrix :=
    congrArg Density.matrix (classicalConditioned_frame diary formation)
  rw [← hρ]
  cases hd : diary d
  · have hc : Q.matrix*P.matrix=P.matrix*Q.matrix := pauli_pairing_zero_commute Q P (by
      change labelPairing (classicalInputZ S c J hs d).binary
        (flipPauli (classicalFlags (Z:=Z) diary formation)).binary = 0
      rw [classicalInputZ_flip_pairing,hd]
      rfl)
    simp only [hd,Bool.false_eq_true,if_false,one_smul]
    calc
      _ = (Q.matrix*P.matrix)*ρ.matrix*P.matrixᴴ := by noncomm_ring
      _ = (P.matrix*Q.matrix)*ρ.matrix*P.matrixᴴ := by rw [hc]
      _ = P.matrix*(Q.matrix*ρ.matrix)*P.matrixᴴ := by noncomm_ring
      _ = _ := by rw [hz]
  · have hc : Q.matrix*P.matrix=-(P.matrix*Q.matrix) := pauli_pairing_one_anticommute Q P (by
      change labelPairing (classicalInputZ S c J hs d).binary
        (flipPauli (classicalFlags (Z:=Z) diary formation)).binary = 1
      rw [classicalInputZ_flip_pairing,hd]
      rfl)
    simp only [hd,if_true,neg_one_smul]
    calc
      _ = (Q.matrix*P.matrix)*ρ.matrix*P.matrixᴴ := by noncomm_ring
      _ = -((P.matrix*Q.matrix)*ρ.matrix*P.matrixᴴ) := by rw [hc]; simp only [neg_mul]
      _ = -(P.matrix*(Q.matrix*ρ.matrix)*P.matrixᴴ) := by congr 1; noncomm_ring
      _ = _ := by rw [hz]

section EvolveEigen
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem evolved_pauli_left_eigen (word : List (CliffordGate W)) (ρ : Density (Basis W))
    (p : Pauli W) (eigenvalue : ℂ) (hp : p.matrix*ρ.matrix=eigenvalue • ρ.matrix) :
    (pauliAfter word p).matrix * (ρ.encode (cliffordCircuitMatrix word) (cliffordCircuit_isClifford word).1).matrix =
      eigenvalue • (ρ.encode (cliffordCircuitMatrix word) (cliffordCircuit_isClifford word).1).matrix := by
  let U := cliffordCircuitMatrix word
  have hU : Uᴴ*U=1 := (cliffordCircuit_isClifford word).1
  rw [← pauliAfter_matrix]
  change (U*p.matrix*Uᴴ)*(U*ρ.matrix*Uᴴ)=eigenvalue • (U*ρ.matrix*Uᴴ)
  calc
    _ = U*(p.matrix*((Uᴴ*U)*ρ.matrix))*Uᴴ := by noncomm_ring
    _ = U*(p.matrix*ρ.matrix)*Uᴴ := by rw [hU]; simp only [Matrix.one_mul]
    _ = _ := by rw [hp]; simp only [Matrix.mul_smul,Matrix.smul_mul]

theorem access_pauli_left_eigen (word : List (CliffordGate W)) (A : Finset W)
    (ρ : Density (Basis W)) (p : Pauli W) (eigenvalue : ℂ)
    (hsupp : (pauliAfter word p).binary ∈ supportedOn A) (hp : p.matrix*ρ.matrix=eigenvalue • ρ.matrix) :
    (accessPauli A (pauliAfter word p)).matrix *
        (evolvedAtCut (physicalAccessWires A) word ρ).marginalRight.matrix =
      eigenvalue • (evolvedAtCut (physicalAccessWires A) word ρ).marginalRight.matrix := by
  classical
  have hc : cutBasisEquiv (physicalAccessWires A) = physicalSelectionChart A := by
    apply Equiv.ext
    intro w
    rfl
  have hs := supported_pauli_matrix_return A (pauliAfter word p) hsupp
  have h := congrArg (relocate (physicalSelectionChart A)) (evolved_pauli_left_eigen word ρ p eigenvalue hp)
  change relocate (physicalSelectionChart A) (_ * _) = relocate (physicalSelectionChart A) (eigenvalue • _) at h
  rw [relocate_mul,hs,relocate_smul] at h
  have ht := congrArg partialTraceRight h
  rw [SixBirdsBH.Decoding.BellReturn.partialTrace_left_mul,partialTrace_smul] at ht
  unfold evolvedAtCut
  rw [hc]
  exact ht

end EvolveEigen

theorem classicalRadiationZ_source_eigen (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D)
    (diary : D → Bool) (formation : F → Bool) :
    (classicalRadiationZ S c J hs d).matrix * (classicalAccessDensity S c J diary formation).matrix =
      (if diary d then (-1 : ℂ) else 1) • (classicalAccessDensity S c J diary formation).matrix := by
  rw [classical_access_physical_return]
  exact access_pauli_left_eigen _ _ _ _ _ (classicalPhysicalZ_supported S c J hs d)
    (classicalInputZ_source_eigen S c J hs d diary formation)

end SixBirdsBH.Decoding.PartialCut

#print axioms SixBirdsBH.Decoding.PartialCut.classical_diaryZ_cleanable
#print axioms SixBirdsBH.Decoding.PartialCut.classicalPhysicalZ_supported
#print axioms SixBirdsBH.Decoding.PartialCut.classicalInputZ_source_eigen
#print axioms SixBirdsBH.Decoding.PartialCut.classicalRadiationZ_source_eigen
