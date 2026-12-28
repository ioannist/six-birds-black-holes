import SixBirdsBH.Decoding.PartialCut.SourceFrameReturn
import SixBirdsBH.Recovery.ClassicalRecovery

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.PartialCut
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem rawPauli_split_flip_z (p : Pauli W) :
    rawPauli p = (flipPauli p.x).multiply (zPauli p.z) := by
  apply Pauli.ext_labels
  · apply Fin.ext
    simp [rawPauli,flipPauli,zPauli,Pauli.multiply]
  · intro w; simp [rawPauli,flipPauli,zPauli,Pauli.multiply]
  · intro w; simp [rawPauli,flipPauli,zPauli,Pauli.multiply]

theorem rawPauli_zero_density (p : Pauli W) :
    (basisState (zeroWord W)).encode (rawPauli p).matrix (rawPauli p).isometry =
      basisState (flagWord p.x) := by
  apply density_ext
  change (rawPauli p).matrix * (basisState (zeroWord W)).matrix * (rawPauli p).matrixᴴ = _
  rw [rawPauli_split_flip_z,Pauli.multiply_matrix,Matrix.conjTranspose_mul]
  calc
    _ = (flipPauli p.x).matrix *
        ((zPauli p.z).matrix * (basisState (zeroWord W)).matrix * (zPauli p.z).matrixᴴ) *
          (flipPauli p.x).matrixᴴ := by noncomm_ring
    _ = _ := by
      rw [zPauli_zero_conjugate]
      exact congrArg Density.matrix (flipPauli_prepares_basis p.x)

theorem trivial_pauli_matrix_conjugation (p : Pauli W) (hp : p.TrivialBits)
    (M : CMatrix (Basis W) (Basis W)) : p.matrix * M * p.matrixᴴ = M := by
  rw [Pauli.matrix_of_trivial p hp,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul,
    phase_unit,one_smul]

/-- Any actual transported Pauli without access support changes no current
access density, for arbitrary inputs and full signed phases. -/
theorem zero_access_evolved_equal (word : List (CliffordGate W)) (A : Finset W)
    (ρ : Density (Basis W)) (p : Pauli W)
    (hp : ∀ a ∈ A, (pauliAfter word p).x a = false ∧ (pauliAfter word p).z a = false) :
    (evolvedAtCut (physicalAccessWires A) word (ρ.encode p.matrix p.isometry)).marginalRight =
      (evolvedAtCut (physicalAccessWires A) word ρ).marginalRight := by
  classical
  let cut := physicalAccessWires A
  let a := pauliAfter word p
  have ht : (a.atCut cut).radiation.TrivialBits := by
    constructor
    · intro q
      simpa [a,cut,Pauli.atCut,Pauli.relabel,Pauli.leftPart,physicalAccessWires] using (hp q.val q.property).1
    · intro q
      simpa [a,cut,Pauli.atCut,Pauli.relabel,Pauli.leftPart,physicalAccessWires] using (hp q.val q.property).2
  have hc : cliffordCutMatrix cut word * (p.atCut cut).matrix * (cliffordCutMatrix cut word)ᴴ =
      (a.atCut cut).matrix := by
    rw [Pauli.atCut_matrix,Pauli.atCut_matrix,cliffordCutMatrix_relocate,
      ← relocate_adjoint,← relocate_mul,← relocate_mul,pauliAfter_matrix]
  have hr : (ρ.reindex (cutBasisEquiv cut)).encode (cliffordCutMatrix cut word)
      (cliffordCut_isClifford cut word).1 = evolvedAtCut cut word ρ := by
    unfold evolvedAtCut
    rw [density_reindex_encode]
    rfl
  rw [evolvedAtCut_frame]
  apply density_ext
  rw [evolvedCatalog_marginal _ _ _ _ (a.atCut cut) hc,hr]
  exact trivial_pauli_matrix_conjugation _ ht _

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem selected_product_marginal (A : Finset W) (ρ : Density (Basis W)) (σ : Density (Basis E)) :
    selectedDensity A (ρ.tensor σ) = (ρ.reindex (physicalSelectionChart A)).marginalRight := by
  classical
  apply density_ext
  ext a b
  change (∑ ce : Basis (Unselected A) × Basis E,
    ρ.matrix ((physicalSelectionChart A).symm (a,ce.1)) ((physicalSelectionChart A).symm (b,ce.1)) *
      σ.matrix ce.2 ce.2) =
    ∑ c : Basis (Unselected A),
      ρ.matrix ((physicalSelectionChart A).symm (a,c)) ((physicalSelectionChart A).symm (b,c))
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ c : Basis (Unselected A),
        ρ.matrix ((physicalSelectionChart A).symm (a,c)) ((physicalSelectionChart A).symm (b,c)) *
          (∑ e,σ.matrix e e) := by simp only [Finset.mul_sum]
    _ = _ := by
      have ht : (∑ e,σ.matrix e e) = 1 := σ.trace_one
      rw [ht]
      simp

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem classical_access_physical_return (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (d : D → Bool) (f : F → Bool) :
    classicalAccessDensity S c J d f =
      (evolvedAtCut (physicalAccessWires (accessSet (order:=order) c J)) (S.compiled c.val)
        (classicalConditioned (Z:=Z) d f)).marginalRight := by
  classical
  have hc : cutBasisEquiv (physicalAccessWires (accessSet (order:=order) c J)) =
      physicalSelectionChart (accessSet (order:=order) c J) := by
    apply Equiv.ext
    intro w
    rfl
  unfold classicalAccessDensity scheduleAccessDensity classicalScheduleInitial
  rw [S.state_tensor,selected_product_marginal]
  unfold evolvedAtCut
  simp only [hc,S.compiled_matrix]

theorem classical_zero_state :
    classicalConditioned (Z:=Z) (fun _ : D => false) (fun _ : F => false) =
      basisState (zeroWord (ClassicalWires D F Z)) := by
  unfold classicalConditioned
  congr 1
  funext w
  rcases w with d | f | z <;> rfl

theorem classical_baseline_frame (p : Pauli (ClassicalWires D F Z))
    (hblank : ∀ z : Z, p.x (.inr (.inr z)) = false) :
    (classicalConditioned (Z:=Z) (fun _ : D => false) (fun _ : F => false)).encode
      (rawPauli p).matrix (rawPauli p).isometry =
      classicalConditioned (Z:=Z) (fun d => p.x (.inl d)) (fun f => p.x (.inr (.inl f))) := by
  rw [classical_zero_state,rawPauli_zero_density]
  unfold classicalConditioned
  congr 1
  funext w
  rcases w with d | f | z
  · rfl
  · rfl
  · simp [flagWord,classicalFlags,hblank]

/-- Classical half of the original source kernel. A genuine pair of full
catalog rows forces diary-X zero; diary-Z is unrestricted. -/
theorem classical_source_kernel_diaryX_zero (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hs : DescriptiveRecovery
      (fun l : (D → Bool) × (F → Bool) => classicalAccessDensity S c J l.1 l.2) Prod.fst)
    (p : Pauli (ClassicalWires D F Z))
    (hblank : ∀ z : Z, p.x (.inr (.inr z)) = false)
    (haccess : ∀ a ∈ accessSet (order:=order) c J,
      (pauliAfter (S.compiled c.val) (rawPauli p)).x a = false ∧
      (pauliAfter (S.compiled c.val) (rawPauli p)).z a = false) :
    ∀ d : D, p.x (.inl d) = false := by
  have heq : classicalAccessDensity S c J (fun _ : D => false) (fun _ : F => false) =
      classicalAccessDensity S c J (fun d => p.x (.inl d)) (fun f => p.x (.inr (.inl f))) := by
    rw [classical_access_physical_return,classical_access_physical_return,
      ← classical_baseline_frame p hblank]
    exact (zero_access_evolved_equal _ _ _ _ haccess).symm
  have hd := hs ((fun _ : D => false),(fun _ : F => false))
    ((fun d => p.x (.inl d)),(fun f => p.x (.inr (.inl f)))) heq
  intro d
  exact (congrFun hd d).symm

theorem operational_classical_source_kernel_diaryX_zero (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hs : OperationalClassicalRecovery
      (fun l : (D → Bool) × (F → Bool) => classicalAccessDensity S c J l.1 l.2) Prod.fst)
    (p : Pauli (ClassicalWires D F Z))
    (hblank : ∀ z : Z, p.x (.inr (.inr z)) = false)
    (haccess : ∀ a ∈ accessSet (order:=order) c J,
      (pauliAfter (S.compiled c.val) (rawPauli p)).x a = false ∧
      (pauliAfter (S.compiled c.val) (rawPauli p)).z a = false) :
    ∀ d : D, p.x (.inl d) = false :=
  classical_source_kernel_diaryX_zero S c J ((classical_descriptive_iff_operational S c J).mpr hs)
    p hblank haccess

end SixBirdsBH.Decoding.PartialCut

#print axioms SixBirdsBH.Decoding.PartialCut.rawPauli_zero_density
#print axioms SixBirdsBH.Decoding.PartialCut.zero_access_evolved_equal
#print axioms SixBirdsBH.Decoding.PartialCut.classical_access_physical_return
#print axioms SixBirdsBH.Decoding.PartialCut.classical_source_kernel_diaryX_zero
#print axioms SixBirdsBH.Decoding.PartialCut.operational_classical_source_kernel_diaryX_zero
