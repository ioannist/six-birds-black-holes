import SixBirdsBH.Decoding.Counting.Formation

/-! Bind the actual compiled channel to the SAME native quantum program.
Reference-basis probes do not allow the decoder to read the reference.
The formation source chart is an actual input identity, not a supplied
successful decoder response. All code/ancilla/output budgets are unchanged. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.Counting.RunBridge
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.Counting.Fidelity SixBirdsBH.Decoding.Counting.Formation

section Reference
variable {R I O K : Type*} [Fintype R] [DecidableEq R]
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]

theorem actual_reference_product (M : KrausFamily I O K) (tau : Density R) (rho : Density I) :
    (M.withReference R).apply (tau.tensor rho)=tau.tensor (M.apply rho) := by
  apply density_ext
  change (∑k,((1 : CMatrix R R) ⊗ₖ M.op k)*(tau.matrix ⊗ₖ rho.matrix)*
    ((1 : CMatrix R R) ⊗ₖ M.op k)ᴴ)=tau.matrix ⊗ₖ (∑k,M.op k*rho.matrix*(M.op k)ᴴ)
  have he (k : K) : ((1 : CMatrix R R) ⊗ₖ M.op k)*(tau.matrix ⊗ₖ rho.matrix)*
      ((1 : CMatrix R R) ⊗ₖ M.op k)ᴴ=tau.matrix ⊗ₖ (M.op k*rho.matrix*(M.op k)ᴴ) := by
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  simp_rw [he]
  ext ⟨r,o⟩ ⟨s,p⟩
  simp [Matrix.sum_apply,Matrix.kronecker_apply,Finset.mul_sum]

theorem actual_reference_basis_iff (M : KrausFamily I O K) (r : R) (x : I) (y : O) :
    (M.withReference R).apply (basisState (r,x))=basisState (r,y) ↔
      M.apply (basisState x)=basisState y := by
  rw [←basisState_tensor,actual_reference_product,←basisState_tensor]
  constructor
  · intro he
    apply density_ext
    ext a b
    have h := congrArg (fun rho : Density (R × O) => rho.matrix (r,a) (r,b)) he
    simpa [Density.tensor,Matrix.kronecker_apply,basisState,Density.pure,Matrix.vecMulVec] using h
  · intro he
    rw [he]

private theorem actual_channel_uniform_mixture {F : Type*} [Fintype F]
    (M : KrausFamily I O K) (rho : Density I) (rows : F → Density I)
    (hmix : rho.matrix=(Fintype.card F : ℂ)⁻¹ • ∑f,(rows f).matrix) :
    (M.apply rho).matrix=(Fintype.card F : ℂ)⁻¹ • ∑f,(M.apply (rows f)).matrix := by
  change krausMap M.op rho.matrix=_
  rw [hmix,krausMap_smul,krausMap_sum]
  rfl
end Reference

section Codes
variable {W D : Type*} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
  {a d : Nat}

/-- A literal native program run and its existing compiled complete channel
have exactly the same basis response. There is no new semantic interpreter. -/
theorem same_code_basis_iff (c : QuantumCode W D a d) (r : Basis D) (x : Basis W) (y : Basis D) :
    quantumCodeRun c (basisState (r,x))=basisState (r,y) ↔
      (quantumCodeFamily c).apply (basisState x)=basisState y := by
  constructor
  · intro he
    exact (actual_reference_basis_iff (quantumCodeFamily c) r x y).mp
      ((quantumCodeFamily_run c (basisState (r,x))).trans he)
  · intro he
    exact (quantumCodeFamily_run c (basisState (r,x))).symm.trans
      ((actual_reference_basis_iff (quantumCodeFamily c) r x y).mpr he)

/-- Reverse the existing uniform-return theorem using pure-output extremality.
The SAME code must work for every unknown formation value. -/
theorem same_code_uniform_exact_iff {F : Type*} [Fintype F] [Nonempty F]
    (c : QuantumCode W D a d) (rho : Density (Basis D × Basis W))
    (rows : F → Density (Basis D × Basis W))
    (hmix : rho.matrix=(Fintype.card F : ℂ)⁻¹ • ∑f,(rows f).matrix) :
    QuantumExactSuccess rho c ↔ ∀f,QuantumExactSuccess (rows f) c := by
  constructor
  · intro hf
    let M := (quantumCodeFamily c).withReference (Basis D)
    have hm := actual_channel_uniform_mixture M rho rows hmix
    have he : M.apply rho=bellDensity (Basis D) := (quantumCodeFamily_run c rho).trans hf
    have ht : (Matrix.trace ((bellDensity (Basis D)).matrix*(M.apply rho).matrix)).re=1 :=
      (congrArg quantumBellFidelity he).trans quantum_bell_fidelity_one
    have hall := unit_uniform_mixture_pure (bellDensity (Basis D)) (M.apply rho)
      (show HasPureKet (bellDensity (Basis D)) from ⟨_,rfl⟩)
      (fun f => M.apply (rows f)) hm ht
    intro f
    exact (quantumCodeFamily_run c (rows f)).symm.trans (hall f)
  · exact quantum_code_uniform_return c rho rows hmix

/-- The original zero-tolerance predicate returns all conditioned inputs,
not merely the average, without changing code or resource conventions. -/
theorem same_code_uniform_unit_fidelity {F : Type*} [Fintype F] [Nonempty F]
    (c : QuantumCode W D a d) (rho : Density (Basis D × Basis W))
    (rows : F → Density (Basis D × Basis W))
    (hmix : rho.matrix=(Fintype.card F : ℂ)⁻¹ • ∑f,(rows f).matrix)
    (hf : QuantumApproxSuccess rho c 0) : ∀f,QuantumExactSuccess (rows f) c :=
  (same_code_uniform_exact_iff c rho rows hmix).mp ((quantum_zero_tolerance_iff_exact rho c).mp hf)

/-- Actual averaged Choi source and its basis chart now feed the literal
native code response used by the counted catalogue. No new decoder is chosen. -/
theorem same_code_averaged_source_catalogue {F : Type*} [Fintype F]
    {K : F → Type*} [∀f,Fintype (K f)]
    (N : ∀f,KrausFamily (Basis D) (Basis W) (K f)) (c : QuantumCode W D a d)
    (rho : Density (Basis D × Basis W)) (weights : F → ℝ)
    (hw : ∀f,0≤weights f) (hsum : ∑f,weights f=1)
    (hmix : rho.matrix=∑f,(weights f : ℂ) •
      (((N f).withReference (Basis D)).apply (bellDensity (Basis D))).matrix)
    (hf : quantumBellFidelity (quantumCodeRun c rho)=1)
    (chart : Basis D → F → Basis W)
    (hchart : ∀x f,(N f).apply (basisState x)=basisState (chart x f))
    (f : F) (hpos : 0<weights f) (r x : Basis D) :
    quantumCodeRun c (basisState (r,chart x f))=basisState (r,x) := by
  apply (same_code_basis_iff c r (chart x f) x).mpr
  have ht : (Matrix.trace ((bellDensity (Basis D)).matrix*
      (((quantumCodeFamily c).withReference (Basis D)).apply rho).matrix)).re=1 := by
    exact (congrArg quantumBellFidelity (quantumCodeFamily_run c rho)).trans hf
  have h := averaged_unit_fidelity_conditioned_basis N (quantumCodeFamily c) rho weights hw hsum hmix ht f hpos x
  exact (congrArg (fun sigma => (quantumCodeFamily c).apply sigma) (hchart x f)).symm.trans h
end Codes

#print axioms actual_reference_product
#print axioms actual_reference_basis_iff
#print axioms same_code_basis_iff
#print axioms same_code_uniform_exact_iff
#print axioms same_code_uniform_unit_fidelity
#print axioms same_code_averaged_source_catalogue
end SixBirdsBH.Decoding.Counting.RunBridge
