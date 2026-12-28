/- Original B.2 optimized recovery packet. Canonical adoption preserves the reviewed working Source body; Root owns execution and acceptance. -/
import SixBirdsBH.Recovery.InputKernel.Witnesses

/-! Actual conditioned-catalog equality and the projected input kernel.
Source construction only: no execution or kernel acceptance is asserted.
Input Z is unrestricted here because its conjugation fixes each basis input.
This is distinct from the blank-only corrections of logical optimization.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker CharTwo
namespace SixBirdsBH.Recovery.CollisionBridge
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Recovery.InputKernel
variable {W : Type*} [Fintype W] [DecidableEq W]

def inputX (flags : W → Bool) : BinaryLabel W := (fun w => bitValue (flags w),0)

def allZLabels : Submodule (ZMod 2) (BinaryLabel W) where
  carrier := {v | ∀ w, v.1 w = 0}
  zero_mem' := by intro w; rfl
  add_mem' ha hb := by intro w; simp [ha w,hb w]
  smul_mem' a v hv := by intro w; simp [hv w]

private theorem allZ_orthogonal :
    labelPairing.orthogonal (allZLabels (W:=W)) = allZLabels := by
  ext v
  constructor
  · intro h w
    have hz : zLabel w ∈ (allZLabels (W:=W)) := by intro q; simp [zLabel]
    have he := h (zLabel w) hz
    change labelPairing (zLabel w) v = 0 at he
    rwa [pairing_symm,pairing_z_right] at he
  · intro hv p hp
    change (∀ w, v.1 w = 0) at hv
    change (∀ w, p.1 w = 0) at hp
    change labelPairing p v = 0
    simp only [labelPairing_apply,dotProduct,hp,hv,zero_mul,mul_zero,
      Finset.sum_const_zero,add_zero]

private theorem complement_orthogonal (word : List (CliffordGate W)) (A : Finset W) :
    labelPairing.orthogonal (inputComplement word A) = inputAccess word A := by
  rw [← input_access_orthogonal]
  exact labelPairing.orthogonal_orthogonal pairing_nondegenerate pairing_refl _

private theorem flip_binary (flags : W → Bool) : (flipPauli flags).binary = inputX flags := by
  apply Prod.ext <;> funext w <;> simp [flipPauli,Pauli.binary,inputX,bitValue]

private theorem allZ_zero_left (s : BinaryLabel W) (hs : s ∈ (allZLabels (W:=W))) :
    (labelPauli s).matrix * (basisState (zeroWord W)).matrix =
      (basisState (zeroWord W)).matrix := by
  have he : labelPauli s = zPauli (labelPauli s).z := by
    apply Pauli.ext_labels
    · rfl
    · intro w
      apply (bitValue_zero _).mp
      have hh := congrFun (congrArg Prod.fst (labelPauli_binary s)) w
      exact hh.trans (hs w)
    · intro w; rfl
  rw [he]
  exact zPauli_zero_left _

private theorem allZ_basis_eigen (s : BinaryLabel W) (hs : s ∈ (allZLabels (W:=W)))
    (flags : W → Bool) :
    (labelPauli s).matrix * (basisState (flagWord flags)).matrix =
      (-1 : ℂ) ^ (labelPairing s (inputX flags)).val • (basisState (flagWord flags)).matrix := by
  let Q := labelPauli s
  let P := flipPauli flags
  let rho := basisState (zeroWord W)
  have hz : Q.matrix * rho.matrix = rho.matrix := allZ_zero_left s hs
  have hc : Q.matrix * P.matrix =
      (-1 : ℂ) ^ (labelPairing s (inputX flags)).val • (P.matrix * Q.matrix) := by
    simpa only [Q,P,labelPauli_binary,flip_binary] using pauli_pairing_commutation Q P
  have hr : P.matrix * rho.matrix * P.matrixᴴ = (basisState (flagWord flags)).matrix :=
    congrArg Density.matrix (flipPauli_prepares_basis flags)
  rw [← hr]
  calc
    _ = (Q.matrix * P.matrix) * rho.matrix * P.matrixᴴ := by noncomm_ring
    _ = _ := by rw [hc]; simp only [Matrix.smul_mul,Matrix.mul_assoc,hz]

private theorem sign_eq_sum_zero (a b : ZMod 2)
    (h : (-1 : ℂ)^a.val = (-1 : ℂ)^b.val) : a+b=0 := by
  fin_cases a <;> fin_cases b <;> norm_num [ZMod.val_one_eq_one_mod] at *

/-- Equality of actual access states forces every supported transported full-Z
stabilizer to give the same eigenvalue on both actual basis inputs. -/
theorem equal_basis_annihilates_supported_Z (word : List (CliffordGate W)) (A : Finset W)
    (flags flags' : W → Bool)
    (he : (evolvedAtCut (physicalAccessWires A) word (basisState (flagWord flags))).marginalRight =
      (evolvedAtCut (physicalAccessWires A) word (basisState (flagWord flags'))).marginalRight) :
    ∀ s ∈ inputAccess word A ⊓ (allZLabels (W:=W)),
      labelPairing s (inputX flags + inputX flags') = 0 := by
  intro s hs
  have hsupport : (pauliAfter word (labelPauli s)).binary ∈ supportedOn A := by
    rw [← wordBinary_actual,labelPauli_binary]
    exact hs.1
  have h1 := access_pauli_left_eigen word A (basisState (flagWord flags)) (labelPauli s)
    ((-1 : ℂ) ^ (labelPairing s (inputX flags)).val) hsupport (allZ_basis_eigen s hs.2 flags)
  have h2 := access_pauli_left_eigen word A (basisState (flagWord flags')) (labelPauli s)
    ((-1 : ℂ) ^ (labelPairing s (inputX flags')).val) hsupport (allZ_basis_eigen s hs.2 flags')
  rw [he] at h1
  have ht := congrArg Matrix.trace (h1.symm.trans h2)
  simp only [Matrix.trace_smul,Density.trace_one,smul_eq_mul,mul_one] at ht
  rw [map_add]
  exact sign_eq_sum_zero _ _ ht

private theorem pauli_zero_density (p : Pauli W) :
    (basisState (zeroWord W)).encode p.matrix p.isometry = basisState (flagWord p.x) := by
  have hm : p.matrix = phase p.phaseIndex • (rawPauli p).matrix := by
    simp [Pauli.matrix,rawPauli,phase]
  have hu : phase p.phaseIndex * star (phase p.phaseIndex) = 1 := by
    rw [mul_comm]
    exact phase_unit _
  apply density_ext
  change p.matrix * (basisState (zeroWord W)).matrix * p.matrixᴴ = _
  simp only [hm,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    phase_unit,one_smul]
  exact congrArg Density.matrix (rawPauli_zero_density p)

private theorem pauli_basis_density (p : Pauli W) (flags : W → Bool) :
    (basisState (flagWord flags)).encode p.matrix p.isometry =
      basisState (flagWord (fun w => p.x w ^^ flags w)) := by
  rw [← flipPauli_prepares_basis flags]
  apply density_ext
  have hh := congrArg Density.matrix (pauli_zero_density (p.multiply (flipPauli flags)))
  have hx : (p.multiply (flipPauli flags)).x = (fun w => p.x w ^^ flags w) := rfl
  rw [hx] at hh
  simpa only [Density.encode,Pauli.multiply_matrix,Matrix.conjTranspose_mul,
    Matrix.mul_assoc] using hh

/-- Pointwise equality criterion for actual conditioned basis-source outputs.
The witness has arbitrary input Z, and its input X is the actual label difference. -/
theorem evolved_basis_equal_iff_input_complement (word : List (CliffordGate W)) (A : Finset W)
    (flags flags' : W → Bool) :
    (evolvedAtCut (physicalAccessWires A) word (basisState (flagWord flags))).marginalRight =
      (evolvedAtCut (physicalAccessWires A) word (basisState (flagWord flags'))).marginalRight ↔
    ∃ v ∈ inputComplement word A, ∀ w, v.1 w = bitValue (flags w) + bitValue (flags' w) := by
  constructor
  · intro he
    have hclean : inputX flags + inputX flags' ∈ inputComplement word A ⊔ allZLabels := by
      apply (cleanable_iff_annihilates_complement labelPairing pairing_nondegenerate pairing_refl
        (inputComplement word A) (inputAccess word A) allZLabels
        (complement_orthogonal word A) _).mpr
      rw [allZ_orthogonal]
      exact equal_basis_annihilates_supported_Z word A flags flags' he
    obtain ⟨v,hv,z,hz,hsum⟩ := Submodule.mem_sup.mp hclean
    refine ⟨v,hv,?_⟩
    intro w
    have hh := congrFun (congrArg Prod.fst hsum) w
    change v.1 w + z.1 w = bitValue (flags w) + bitValue (flags' w) at hh
    simpa only [hz w,add_zero] using hh
  · rintro ⟨v,hv,hx⟩
    let p := labelPauli v
    have hp : p.binary = v := labelPauli_binary v
    have hflip : (fun w => p.x w ^^ flags w) = flags' := by
      funext w
      apply bitValue_injective
      rw [bitValue_xor]
      have hpx := congrFun (congrArg Prod.fst hp) w
      change bitValue (p.x w) = v.1 w at hpx
      rw [hpx,hx w,add_comm (bitValue (flags w)),add_assoc,
        CharTwo.add_self_eq_zero,add_zero]
    have hsource : (basisState (flagWord flags)).encode p.matrix
        p.isometry = basisState (flagWord flags') := by
      rw [pauli_basis_density,hflip]
    have hafter : (pauliAfter word (rawPauli p)).binary = wordBinary word v := by
      have hr : rawPauli p = p := rfl
      rw [hr,← wordBinary_actual,hp]
    have hzero : ∀ a ∈ A, (pauliAfter word (rawPauli p)).x a = false ∧
        (pauliAfter word (rawPauli p)).z a = false := by
      intro a ha
      constructor
      · apply (bitValue_zero _).mp
        exact (congrFun (congrArg Prod.fst hafter) a).trans (hv a ha).1
      · apply (bitValue_zero _).mp
        exact (congrFun (congrArg Prod.snd hafter) a).trans (hv a ha).2
    have hh := zero_access_evolved_equal word A (basisState (flagWord flags)) p hzero
    rw [hsource] at hh
    exact hh.symm

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

def catalogProjection : BinaryLabel (ClassicalWires D F Z) →ₗ[ZMod 2]
    ((D → ZMod 2) × (F → ZMod 2)) where
  toFun v := (fun d => v.1 (.inl d),fun f => v.1 (.inr (.inl f)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def collisionSpace (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) : Submodule (ZMod 2) ((D → ZMod 2) × (F → ZMod 2)) :=
  (recoveryKernel word A).map catalogProjection

/-- Actual original source return, before averaging any formation labels. -/
theorem original_equal_iff_kernel (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (d d' : D → Bool) (f f' : F → Bool) :
    classicalAccessDensity S c J d f = classicalAccessDensity S c J d' f' ↔
    ∃ v ∈ recoveryKernel (S.compiled c.val) (accessSet (order:=order) c J),
      (∀ q : D, v.1 (.inl q) = bitValue (d q) + bitValue (d' q)) ∧
      (∀ q : F, v.1 (.inr (.inl q)) = bitValue (f q) + bitValue (f' q)) := by
  rw [classical_access_physical_return,classical_access_physical_return]
  change (evolvedAtCut (physicalAccessWires (accessSet c J)) (S.compiled c.val)
    (basisState (flagWord (classicalFlags d f)))).marginalRight =
      (evolvedAtCut (physicalAccessWires (accessSet c J)) (S.compiled c.val)
        (basisState (flagWord (classicalFlags d' f')))).marginalRight ↔ _
  rw [evolved_basis_equal_iff_input_complement]
  constructor
  · rintro ⟨v,hv,hx⟩
    refine ⟨v,⟨hv,(blank_orthogonal_iff v).mpr ?_⟩,?_,?_⟩
    · intro z
      simpa [classicalFlags,bitValue] using hx (.inr (.inr z))
    · intro q
      simpa [classicalFlags] using hx (.inl q)
    · intro q
      simpa [classicalFlags] using hx (.inr (.inl q))
  · rintro ⟨v,hv,hd,hf⟩
    refine ⟨v,hv.1,?_⟩
    intro w
    rcases w with q | (q | q)
    · simpa [classicalFlags] using hd q
    · simpa [classicalFlags] using hf q
    · simpa [classicalFlags,bitValue] using (blank_orthogonal_iff v).mp hv.2 q

/-- Equality classes are exactly cosets of the actual projected kernel E. -/
theorem original_equal_iff_collisionSpace (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (d d' : D → Bool) (f f' : F → Bool) :
    classicalAccessDensity S c J d f = classicalAccessDensity S c J d' f' ↔
    (fun q => bitValue (d q) + bitValue (d' q),fun q => bitValue (f q) + bitValue (f' q)) ∈
      collisionSpace (S.compiled c.val) (accessSet (order:=order) c J) := by
  rw [original_equal_iff_kernel]
  constructor
  · rintro ⟨v,hv,hd,hf⟩
    exact ⟨v,hv,Prod.ext (funext hd) (funext hf)⟩
  · rintro ⟨v,hv,he⟩
    exact ⟨v,hv,fun q => congrFun (congrArg Prod.fst he) q,
      fun q => congrFun (congrArg Prod.snd he) q⟩

end SixBirdsBH.Recovery.CollisionBridge
