import SixBirdsBH.Closure.Translation.CodeTransport

/-! Construction leaf: exact local dual-rail exchange algebra.

Cell 0 is vacuum; cells 1,2 are occupied polarization 0,1. The Hermitian
generator Q exchanges only |s,vac> and |vac,s>. Its square is the one-particle
projection. Consequently exp(-i theta Q)=1+(cos theta-1)Q^2-i sin theta Q
(the analytic exponential derivation is in DualRailEndpointReturn.md).
At pulse area pi/2 the polynomial below is therefore the actual propagator.

This leaf proves the finite algebra, its unitary pi/2 pulse, actual vacuum
transfer and full arbitrary-reference complex-block return. It does not
formalize the analytic exponential, the global source induction, controller,
field code, or gravitational applicability. Accepted CodeTransport is an
unchanged dependency, not a claim that qutrit embeddings are wire equivalences.
No compiler or runtime was invoked by the construction agent.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.Smoothness.DualRailEndpoint

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

abbrev Cell := Fin 3
abbrev Pair := Cell × Cell

/-- Total hard occupancy is zero in vacuum and one in either polarization. -/
def occupation (s : Cell) : ℕ := if s=0 then 0 else 1

def pairNumber (s : Pair) : ℕ := occupation s.1 + occupation s.2

/-- Explicit two-cell Hermitian exchange GENERATOR. It vanishes on vacuum-
vacuum and on every two-particle input, rather than assuming a transfer map. -/
def exchangeGenerator : CMatrix Pair Pair := fun a b =>
  if (a=(0,1) ∧ b=(1,0)) ∨ (a=(1,0) ∧ b=(0,1)) ∨
      (a=(0,2) ∧ b=(2,0)) ∨ (a=(2,0) ∧ b=(0,2)) then 1 else 0

def oneParticleProjection : CMatrix Pair Pair := fun a b =>
  if a=b ∧ pairNumber a=1 then 1 else 0

theorem generator_hermitian : exchangeGeneratorᴴ=exchangeGenerator := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Fin.ext_iff,exchangeGenerator,Matrix.conjTranspose_apply]

/-- Every nonzero transition of the actual generator conserves particle
number. This refers to the full nine-dimensional pair carrier. -/
theorem generator_preserves_number (x y : Pair)
    (h : exchangeGenerator x y≠0) : pairNumber x=pairNumber y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp_all [Fin.ext_iff,exchangeGenerator,pairNumber,occupation]

theorem generator_square : exchangeGenerator*exchangeGenerator=oneParticleProjection := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Fin.ext_iff,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,
      exchangeGenerator,oneParticleProjection,pairNumber,occupation]

theorem generator_cubic : exchangeGenerator^3=exchangeGenerator := by
  rw [pow_succ,pow_two,generator_square]
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Fin.ext_iff,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,
      exchangeGenerator,oneParticleProjection,pairNumber,occupation]

/-- The pi/2 propagator polynomial earned by the generator's two exchange
blocks. It is defined on ALL vacuum/occupied sectors. -/
def exchangePulse : CMatrix Pair Pair :=
  1-oneParticleProjection-Complex.I • exchangeGenerator

theorem pulse_unitary : exchangePulseᴴ*exchangePulse=1 := by
  have hPQ : oneParticleProjection*exchangeGenerator=exchangeGenerator := by
    have h := generator_cubic
    rw [pow_succ,pow_two,generator_square] at h
    exact h
  have hQP : exchangeGenerator*oneParticleProjection=exchangeGenerator := by
    calc
      _ = exchangeGenerator*(exchangeGenerator*exchangeGenerator) := by
        rw [generator_square]
      _ = (exchangeGenerator*exchangeGenerator)*exchangeGenerator :=
        (mul_assoc _ _ _).symm
      _ = exchangeGenerator := by rw [generator_square,hPQ]
  have hPP : oneParticleProjection*oneParticleProjection=oneParticleProjection := by
    calc
      _ = oneParticleProjection*(exchangeGenerator*exchangeGenerator) := by
        rw [generator_square]
      _ = (oneParticleProjection*exchangeGenerator)*exchangeGenerator :=
        (mul_assoc _ _ _).symm
      _ = oneParticleProjection := by rw [hPQ,generator_square]
  have hPH : oneParticleProjectionᴴ=oneParticleProjection := by
    rw [←generator_square,Matrix.conjTranspose_mul,generator_hermitian]
  simp only [exchangePulse,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul,hPH,generator_hermitian,sub_mul,mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,one_mul,mul_one,
    hPQ,hQP,hPP,generator_square]
  norm_num [Complex.I_sq]

theorem pulse_preserves_number (x y : Pair)
    (h : exchangePulse x y≠0) : pairNumber x=pairNumber y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp_all [Fin.ext_iff,exchangePulse,exchangeGenerator,oneParticleProjection,pairNumber,
      occupation,Matrix.sub_apply,Matrix.one_apply,Matrix.smul_apply]

/-- Actual memory polarization with an EMPTY outgoing port. -/
def inputEmbedding : CMatrix Pair Qubit := fun a s =>
  if a=(s.succ,0) then 1 else 0

/-- The SAME polarization in outgoing and actual VACUUM in memory. -/
def outputEmbedding : CMatrix Pair Qubit := fun a s =>
  if a=(0,s.succ) then 1 else 0

theorem input_isometry : inputEmbeddingᴴ*inputEmbedding=1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.ext_iff,inputEmbedding,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

theorem output_isometry : outputEmbeddingᴴ*outputEmbedding=1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.ext_iff,outputEmbedding,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

/-- Derived occupied-memory / empty-output transfer, with its known phase.
The right side has literal vacuum in memory, not an encoded logical zero. -/
theorem pulse_transfer : exchangePulse*inputEmbedding=(-Complex.I) • outputEmbedding := by
  ext ⟨a,b⟩ s
  fin_cases a <;> fin_cases b <;> fin_cases s <;>
    norm_num [Fin.ext_iff,exchangePulse,inputEmbedding,outputEmbedding,Matrix.mul_apply,
      Matrix.sub_apply,Matrix.one_apply,Matrix.smul_apply,Fintype.sum_prod_type,
      Fin.sum_univ_succ,exchangeGenerator,oneParticleProjection,pairNumber,
      occupation,Qubit]

/-- An actually vacant memory and vacant outgoing port remain vacant. -/
theorem pulse_vacuum (a : Pair) :
    exchangePulse a (0,0)=if a=(0,0) then 1 else 0 := by
  rcases a with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.ext_iff,exchangePulse,exchangeGenerator,oneParticleProjection,pairNumber,
      occupation,Matrix.sub_apply,Matrix.one_apply,Matrix.smul_apply]

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The entire external reference is identity, not replaced by a marginal.
R can contain Ref, E_F, Hole spectators and previous quantum records. -/
theorem pulse_reference_transfer :
    ((1 : CMatrix R R) ⊗ₖ exchangePulse)*
        ((1 : CMatrix R R) ⊗ₖ inputEmbedding) =
      (-Complex.I) • ((1 : CMatrix R R) ⊗ₖ outputEmbedding) := by
  rw [←Matrix.mul_kronecker_mul,Matrix.one_mul,pulse_transfer,Matrix.kronecker_smul]

/-- Full reference-bearing output on EVERY complex block, stronger than a
probability or selected-state identity. Global transfer phase cancels; actual
memory vacuum and the same outgoing qubit remain in outputEmbedding. -/
theorem pulse_reference_block (X : CMatrix (R × Qubit) (R × Qubit)) :
    (((1 : CMatrix R R) ⊗ₖ exchangePulse)*
      ((1 : CMatrix R R) ⊗ₖ inputEmbedding))*X*
      ((((1 : CMatrix R R) ⊗ₖ exchangePulse)*
        ((1 : CMatrix R R) ⊗ₖ inputEmbedding))ᴴ) =
      ((1 : CMatrix R R) ⊗ₖ outputEmbedding)*X*
        ((1 : CMatrix R R) ⊗ₖ outputEmbedding)ᴴ := by
  rw [pulse_reference_transfer]
  simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  norm_num [Complex.I_sq]

end SixBirdsBH.Closure.Smoothness.DualRailEndpoint

#print axioms SixBirdsBH.Closure.Smoothness.DualRailEndpoint.generator_hermitian
#print axioms SixBirdsBH.Closure.Smoothness.DualRailEndpoint.generator_preserves_number
#print axioms SixBirdsBH.Closure.Smoothness.DualRailEndpoint.generator_square
#print axioms SixBirdsBH.Closure.Smoothness.DualRailEndpoint.generator_cubic
#print axioms SixBirdsBH.Closure.Smoothness.DualRailEndpoint.pulse_unitary
#print axioms SixBirdsBH.Closure.Smoothness.DualRailEndpoint.pulse_preserves_number
#print axioms SixBirdsBH.Closure.Smoothness.DualRailEndpoint.input_isometry
#print axioms SixBirdsBH.Closure.Smoothness.DualRailEndpoint.output_isometry
#print axioms SixBirdsBH.Closure.Smoothness.DualRailEndpoint.pulse_transfer
#print axioms SixBirdsBH.Closure.Smoothness.DualRailEndpoint.pulse_vacuum
#print axioms SixBirdsBH.Closure.Smoothness.DualRailEndpoint.pulse_reference_transfer
#print axioms SixBirdsBH.Closure.Smoothness.DualRailEndpoint.pulse_reference_block
