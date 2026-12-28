import SixBirdsBH.Limits.NativeCutProperness
import SixBirdsBH.Recovery.CoherentClassicalOrder
import SixBirdsBH.Recovery.BellMixtures
import SixBirdsBH.Recovery.PullbackPOVM
import SixBirdsBH.Access.BellRecords

/-!
Exact-channel coherent recovery implies one actual classical measurement
for arbitrary physical isometries. The original inaccessible E_F is retained
in the source and traced only by the proved formation-average diagram.
No LegalSchedule, Clifford, flat-access, or descriptive/operational
equivalence is assumed. The premise is exact Bell recovery by a complete
Kraus channel; bare Decoupled-to-channel sufficiency is not asserted here.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Limits.NativeCoherentClassical
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Limits.NativeCutPolynomials SixBirdsBH.Limits.NativeCutProperness

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

abbrev Physical (D F Z : Type*) := Basis (ClassicalWires D F Z)

/-- Act on the physical hole/radiation tensor factors only. -/
def physicalEvolution {E : Type*} [Fintype E] [DecidableEq E]
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (ρ : Density (Physical D F Z × Basis E)) : Density (Physical D F Z × Basis E) :=
  ρ.encode (U ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))
    (local_product_isometry U 1 hU (by simp [IsEncoding]))

/-- Ref and E_F are untouched, with all unselected physical wires also
remaining in the inaccessible complement. -/
def coherentState (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (A : Finset (ClassicalWires D F Z)) :=
  (physicalEvolution U hU (coherentInitial (D:=D) (F:=F) (Z:=Z))).reindex (coherentChart A)

def conditionedBellAccess (U : CMatrix (Physical D F Z) (Physical D F Z))
    (hU : IsEncoding U) (A : Finset (ClassicalWires D F Z)) (f : F → Bool) :=
  ((physicalEvolution U hU (quantumScheduleInitial (D:=D) (Z:=Z) f)).reindex
    (referenceAccessChart A)).marginalRight

/-- Actual physical basis preparation, arbitrary U, then the same access cut. -/
def classicalCut (U : CMatrix (Physical D F Z) (Physical D F Z))
    (hU : IsEncoding U) (A : Finset (ClassicalWires D F Z))
    (d : D → Bool) (f : F → Bool) :=
  densityCut (physicalSelectionChart A) U hU (flagWord (classicalFlags (Z:=Z) d f))

theorem coherentState_pure (U : CMatrix (Physical D F Z) (Physical D F Z))
    (hU : IsEncoding U) (A : Finset (ClassicalWires D F Z)) :
    HasPureKet (coherentState U hU A) := by
  classical
  exact ((coherentInitial_pure (D:=D) (F:=F) (Z:=Z)).encode _
    (local_product_isometry U 1 hU (by simp [IsEncoding]))).reindex _

theorem physical_trace_formation_environment
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U) :
    ((physicalEvolution U hU (coherentInitial (D:=D) (F:=F) (Z:=Z))).reindex
      unpackCoherentEnvironment).marginalRight =
        physicalEvolution U hU (coherentAveragedInitial (D:=D) (F:=F) (Z:=Z)) := by
  classical
  unfold physicalEvolution
  rw [density_reindex_encode]
  apply density_ext
  change partialTraceRight (_ * ((coherentInitial (D:=D) (F:=F) (Z:=Z)).reindex
    unpackCoherentEnvironment).matrix * _) = _
  rw [unpack_coherent_unitary, partialTraceRight_local_isometry _
    (1 : CMatrix (Basis F) (Basis F)) (by simp [IsEncoding])]
  have hm := congrArg Density.matrix
    (coherentInitial_trace_environment (D:=D) (F:=F) (Z:=Z))
  change (U ⊗ₖ 1) *
    (((coherentInitial (D:=D) (F:=F) (Z:=Z)).reindex
      unpackCoherentEnvironment).marginalRight).matrix * (U ⊗ₖ 1)ᴴ = _
  rw [hm]
  rfl

/-- The full E_F-retaining source gives the original uniform formation
mean only after its inaccessible environment is actually traced out. -/
theorem coherent_reference_average
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (A : Finset (ClassicalWires D F Z)) :
    (referenceAccess (coherentState U hU A)).matrix =
      (Fintype.card (F → Bool) : ℂ)⁻¹ •
        ∑ f, (conditionedBellAccess U hU A f).matrix := by
  rw [coherentState, coherent_trace_referenceAccess, physical_trace_formation_environment]
  have hs : (physicalEvolution U hU (coherentAveragedInitial (D:=D) (F:=F) (Z:=Z))).matrix =
      (Fintype.card (F → Bool) : ℂ)⁻¹ •
        ∑ f, (physicalEvolution U hU (quantumScheduleInitial (D:=D) (Z:=Z) f)).matrix := by
    change (U ⊗ₖ 1) * (coherentAveragedInitial (D:=D) (F:=F) (Z:=Z)).matrix *
      (U ⊗ₖ 1)ᴴ = _
    rw [coherentAveragedInitial_matrix, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul]
    rfl
  ext a b
  simp only [Density.marginalRight, Density.reindex, partialTraceRight,
    Matrix.submatrix_apply, hs, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [conditionedBellAccess, Density.marginalRight, Density.reindex,
    partialTraceRight, Matrix.submatrix_apply, Finset.mul_sum]

/-- The very same decoder recovers every formation-conditioned Bell source.
Uniformity is proved by positivity and Bell extremality, not supplied. -/
theorem recovery_uniform_formation
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (A : Finset (ClassicalWires D F Z)) {K : Type*} [Fintype K]
    (M : KrausFamily (Basis (Selected A)) (Basis D) K)
    (hM : (M.withReference (Basis D)).apply (referenceAccess (coherentState U hU A)) =
      bellDensity (Basis D)) :
    ∀ f : F → Bool, (M.withReference (Basis D)).apply (conditionedBellAccess U hU A f) =
      bellDensity (Basis D) := by
  apply uniform_bell_extreme
  have hm := congrArg Density.matrix hM
  change krausMap (M.withReference (Basis D)).op _ = (bellDensity (Basis D)).matrix at hm
  rw [coherent_reference_average, krausMap_smul, krausMap_sum] at hm
  exact hm.symm

/-- Generic physical evolution of the actual Bell source has the original
classical preparation as its diagonal logical block. -/
theorem physical_quantum_diagonal
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (d : D → Bool) (f : F → Bool) (p q : Physical D F Z) :
    (physicalEvolution U hU (quantumScheduleInitial (D:=D) (Z:=Z) f)).matrix
      (p,flagWord d) (q,flagWord d) =
        (Fintype.card (Basis D) : ℂ)⁻¹ *
          ((classicalConditioned (Z:=Z) d f).encode U hU).matrix p q := by
  rw [physicalEvolution, physical_encode_entry _ U hU]
  simp only [quantum_initial_diagonal, Density.encode, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem conditioned_reference_diagonal
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (A : Finset (ClassicalWires D F Z)) (d : D → Bool) (f : F → Bool) :
    referenceBlock (conditionedBellAccess U hU A f) (flagWord d) (flagWord d) =
      (Fintype.card (Basis D) : ℂ)⁻¹ • (classicalCut U hU A d f).matrix := by
  ext a b
  change (∑ z : Basis (Unselected A),
    (physicalEvolution U hU (quantumScheduleInitial (D:=D) (Z:=Z) f)).matrix
      ((physicalSelectionChart A).symm (a,z),flagWord d)
      ((physicalSelectionChart A).symm (b,z),flagWord d)) =
    (Fintype.card (Basis D) : ℂ)⁻¹ *
      ∑ z : Basis (Unselected A), ((classicalConditioned (Z:=Z) d f).encode U hU).matrix
        ((physicalSelectionChart A).symm (a,z)) ((physicalSelectionChart A).symm (b,z))
  simp_rw [physical_quantum_diagonal]
  rw [Finset.mul_sum]

theorem encoded_classical_cut
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (A : Finset (ClassicalWires D F Z)) (d : D → Bool) (f : F → Bool) :
    encodedOperator (conditionedBellAccess U hU A f) (basisState (flagWord d)).matrix =
      (classicalCut U hU A d f).matrix := by
  classical
  rw [encodedOperator_basis, conditioned_reference_diagonal, smul_smul, mul_inv_cancel₀]
  · exact one_smul _ _
  · exact_mod_cast Fintype.card_ne_zero (α:=Basis D)

/-- One decoder channel returns every actual classical basis input,
including every hidden formation input, after the same arbitrary U and cut. -/
theorem uniform_decoder_classical_matrix
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (A : Finset (ClassicalWires D F Z)) {K : Type*} [Fintype K]
    (M : KrausFamily (Basis (Selected A)) (Basis D) K)
    (hM : ∀ f : F → Bool,
      (M.withReference (Basis D)).apply (conditionedBellAccess U hU A f) = bellDensity (Basis D))
    (d : D → Bool) (f : F → Bool) :
    krausMap M.op (classicalCut U hU A d f).matrix = (basisState (flagWord d)).matrix := by
  rw [← encoded_classical_cut U hU A d f]
  exact M.recovery_left_inverse _ (hM f) _

theorem uniform_decoder_classical_density
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (A : Finset (ClassicalWires D F Z)) {K : Type*} [Fintype K]
    (M : KrausFamily (Basis (Selected A)) (Basis D) K)
    (hM : ∀ f : F → Bool,
      (M.withReference (Basis D)).apply (conditionedBellAccess U hU A f) = bellDensity (Basis D))
    (d : D → Bool) (f : F → Bool) :
    M.apply (classicalCut U hU A d f) = basisState (flagWord d) := by
  exact density_ext (uniform_decoder_classical_matrix U hU A M hM d f)

/-- Complete computational-basis output measurement, labeled by diary flags.
The optional failure outcome is an actual zero effect. -/
def flagReadoutPOVM (D : Type*) [Fintype D] [DecidableEq D] :
    FinitePOVM (Basis D) (Option (D → Bool)) where
  effect
    | none => 0
    | some d => (basisState (flagWord d)).matrix
  positive o := by
    cases o with
    | none => exact Matrix.PosSemidef.zero
    | some d => exact (basisState (flagWord d)).positive
  complete := by
    classical
    rw [Fintype.sum_option]
    simp only [zero_add]
    calc
      _ = ∑ b : Basis D, (basisState b).matrix := by
        simpa only [flagWordEquiv_apply] using
          (flagWordEquiv D).sum_comp (fun b => (basisState b).matrix)
      _ = 1 := (SixBirdsBH.Access.basisPOVM (Basis D)).complete

theorem flagReadout_basis_probability (d a : D → Bool) :
    outcomeProbability (flagReadoutPOVM D) (some a) (basisState (flagWord d)) =
      if d=a then 1 else 0 := by
  change outcomeProbability (SixBirdsBH.Access.basisPOVM (Basis D))
    (flagWord a) (basisState (flagWord d)) = _
  rw [SixBirdsBH.Access.basis_probability]
  by_cases h : d=a
  · subst a
    simp [basisState, Density.pure, Matrix.vecMulVec]
  · have hn : flagWord a ≠ flagWord d := by
      intro he
      exact h (flagWord_injective he).symm
    simp [basisState, Density.pure, Matrix.vecMulVec, hn, h]

/-- The Kraus index remains inaccessible; only output-basis outcomes are read. -/
def decoderPOVM {K : Type*} [Fintype K]
    (A : Finset (ClassicalWires D F Z))
    (M : KrausFamily (Basis (Selected A)) (Basis D) K) :=
  pullbackPOVM M (flagReadoutPOVM D)

theorem decoderPOVM_returns
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (A : Finset (ClassicalWires D F Z)) {K : Type*} [Fintype K]
    (M : KrausFamily (Basis (Selected A)) (Basis D) K)
    (hM : ∀ f : F → Bool,
      (M.withReference (Basis D)).apply (conditionedBellAccess U hU A f) = bellDensity (Basis D))
    (d : D → Bool) (f : F → Bool) (a : D → Bool) :
    outcomeProbability (decoderPOVM A M) (some a) (classicalCut U hU A d f) =
      if d=a then 1 else 0 := by
  rw [decoderPOVM, pullback_probability, uniform_decoder_classical_density U hU A M hM d f,
    flagReadout_basis_probability]

/-- Native coherent unit-fidelity success gives an actual same-channel
classical readout uniform over both diary and formation catalogue inputs. -/
theorem coherent_implies_classical_operational
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (A : Finset (ClassicalWires D F Z))
    (h : CoherentRecovery (referenceAccess (coherentState U hU A))) :
    OperationalClassicalRecovery
      (fun l : (D → Bool) × (F → Bool) => classicalCut U hU A l.1 l.2) Prod.fst := by
  obtain ⟨k,M,hM⟩ := h
  have hu := recovery_uniform_formation U hU A M hM
  refine ⟨decoderPOVM A M, ?_⟩
  intro l a
  exact decoderPOVM_returns U hU A M hu l.1 l.2 a

/-- The original actual cut quartic vanishes on every cross-diary input
pair if the E_F-retaining native source has exact channel recovery. -/
theorem coherent_recovery_overlap_zero
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (A : Finset (ClassicalWires D F Z))
    (h : CoherentRecovery (referenceAccess (coherentState U hU A)))
    (d e : D → Bool) (f g : F → Bool) (hne : d≠e) :
    MvPolynomial.eval (coordinates U)
      (overlapPolynomial (physicalSelectionChart A)
        (flagWord (classicalFlags (Z:=Z) d f))
        (flagWord (classicalFlags (Z:=Z) e g))) = 0 := by
  exact operational_recovery_overlap_zero (physicalSelectionChart A) U hU
    (fun l : (D → Bool) × (F → Bool) => flagWord (classicalFlags (Z:=Z) l.1 l.2))
    Prod.fst (coherent_implies_classical_operational U hU A h) (d,f) (e,g) hne

#print axioms Physical
#print axioms physicalEvolution
#print axioms coherentState
#print axioms conditionedBellAccess
#print axioms classicalCut
#print axioms coherentState_pure
#print axioms physical_trace_formation_environment
#print axioms coherent_reference_average
#print axioms recovery_uniform_formation
#print axioms physical_quantum_diagonal
#print axioms conditioned_reference_diagonal
#print axioms encoded_classical_cut
#print axioms uniform_decoder_classical_matrix
#print axioms uniform_decoder_classical_density
#print axioms flagReadoutPOVM
#print axioms flagReadout_basis_probability
#print axioms decoderPOVM
#print axioms decoderPOVM_returns
#print axioms coherent_implies_classical_operational
#print axioms coherent_recovery_overlap_zero

end SixBirdsBH.Limits.NativeCoherentClassical
