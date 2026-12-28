import SixBirdsBH.Architecture.LogicalProbes
import SixBirdsBH.Access.OperationalQuotient

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
variable {D A K L : Type*} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype K] [Fintype L]

/-- Independently fixed process experiments: actual product Z/X/Y inputs,
followed by every existing grade-two binary output code at the given cap.
Preparation and the source channel are separate from each output test's bill. -/
def ProcessLawEq (cap : ℕ) (M : KrausFamily (Basis D) (Basis A) K)
    (N : KrausFamily (Basis D) (Basis A) L) : Prop :=
  ∀ axes : D → Fin 3,∀ b : Basis D,
    CodeLawEq cap 2 (M.apply (logicalProbeDensity axes b)) (N.apply (logicalProbeDensity axes b))

theorem process_laws_iff_probe_outputs (cap : ℕ) (M : KrausFamily (Basis D) (Basis A) K)
    (N : KrausFamily (Basis D) (Basis A) L) :
    ProcessLawEq cap M N ↔ ∀ axes b,M.apply (logicalProbeDensity axes b)=N.apply (logicalProbeDensity axes b) := by
  constructor
  · intro he axes b
    exact (depth_two_code_laws_iff_density cap _ _).mp (he axes b)
  · intro he axes b
    exact (depth_two_code_laws_iff_density cap _ _).mpr (he axes b)

theorem probe_outputs_determine_channel (M : KrausFamily (Basis D) (Basis A) K)
    (N : KrausFamily (Basis D) (Basis A) L)
    (he : ∀ axes b,M.apply (logicalProbeDensity axes b)=N.apply (logicalProbeDensity axes b)) :
    ∀ P : CMatrix (Basis D) _,krausMap M.op P=krausMap N.op P := by
  have hp (axes : D → Fin 3) (b : Basis D) :
      krausMap M.op (logicalProbeDensity axes b).matrix=krausMap N.op (logicalProbeDensity axes b).matrix :=
    congrArg Density.matrix (he axes b)
  have hs (s : D → Fin 4) : krausMap M.op (pauliTensor s)=krausMap N.op (pauliTensor s) := by
    rw [← logical_probe_pauli_span]
    simp_rw [krausMap_sum,krausMap_smul,hp]
  intro P
  have hn : (Fintype.card (Basis D) : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  apply (smul_right_injective _ hn)
  calc
    _=krausMap M.op (∑ s : D → Fin 4,Matrix.trace (pauliTensor s*P) • pauliTensor s) := by
      rw [pauli_matrix_reconstruction,krausMap_smul]
    _=∑ s : D → Fin 4,Matrix.trace (pauliTensor s*P) • krausMap N.op (pauliTensor s) := by
      simp_rw [krausMap_sum,krausMap_smul,hs]
    _=krausMap N.op (∑ s : D → Fin 4,Matrix.trace (pauliTensor s*P) • pauliTensor s) := by
      simp_rw [krausMap_sum,krausMap_smul]
    _=_ := by rw [pauli_matrix_reconstruction,krausMap_smul]

theorem process_laws_iff_channel (cap : ℕ) (M : KrausFamily (Basis D) (Basis A) K)
    (N : KrausFamily (Basis D) (Basis A) L) :
    ProcessLawEq cap M N ↔ ∀ P : CMatrix (Basis D) _,krausMap M.op P=krausMap N.op P := by
  rw [process_laws_iff_probe_outputs]
  constructor
  · exact probe_outputs_determine_channel M N
  · intro he axes b
    apply density_ext
    exact he _

/-- Restriction retains the original basis-preparation responses. The converse
requires the X/Y input family and is not inferred from a basis-only catalog. -/
theorem process_retains_basis_responses (cap : ℕ) (M : KrausFamily (Basis D) (Basis A) K)
    (N : KrausFamily (Basis D) (Basis A) L) (he : ProcessLawEq cap M N) (b : Basis D) :
    M.apply (basisState b)=N.apply (basisState b) := by
  have hp := (process_laws_iff_probe_outputs cap M N).mp he (fun _ => 2) b
  simpa only [logical_probe_z] using hp

end SixBirdsBH.Architecture
