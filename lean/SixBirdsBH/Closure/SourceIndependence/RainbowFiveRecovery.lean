import SixBirdsBH.Closure.SourceIndependence.RainbowFiveCodeSource
import SixBirdsBH.Decoding.QuantumUnitGate

/-! Same original n5 source: early radiation/no-channel, one actual interior
D recovery, and source-specific current/future strictness. The two Bell
spectators are traced explicitly, not identified by entropy or wire count. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Closure.SourceIndependence.RainbowFiveRecovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Prediction
open SixBirdsBH.Access
open SixBirdsBH.Evaporation.CanonicalPreparation
open SixBirdsBH.Evaporation.OriginalCircuitReturn
open SixBirdsBH.Closure.SourceIndependence.ZeroCodeScope
set_option maxHeartbeats 2400000
attribute [local instance] Classical.propDecidable

/-- Explicit trace of B2/A4, preserving the original Ref5,D0,B1,A3. -/
theorem quantum_core_return (t : ℕ) (ht : 1≤t) :
    (RainbowFive.quantumWhole t).marginalRight=Rainbow.quantumWhole 1 := by
  rw [RainbowFive.quantum_whole t ht, density_tensor_marginal,
    Rainbow.quantum_whole 1 (by omega)]

/-- At clock1 the ONLY outside source qubit is original B1. -/
theorem radiation_one : radiationSet (order:=RainbowFive.order) (1 : EvaporationClock 5)=
    {RainbowFive.B1} := by
  ext q
  fin_cases q <;> decide

theorem D_interior (c : EvaporationClock 5) (hc : c.val≤2) :
    LegalInterior (order:=RainbowFive.order) c {RainbowFive.D} ∧
      ({RainbowFive.D} : Finset (Fin 5)).card=1 := by
  constructor
  · intro q hq
    have h := Finset.mem_singleton.mp hq
    subst q
    exact hc
  · simp

/-- Retains Ref5/B1; first traces B2/A4, then the literal D0/A3 complement. -/
def earlyRadiation : Density (Qubit × Qubit) :=
  (((RainbowFive.quantumWhole 1).marginalRight).reindex Rainbow.firstCutChart).marginalRight

theorem early_source_return : earlyRadiation=Rainbow.firstRadiation := by
  rw [earlyRadiation, quantum_core_return 1 (by omega)]
  rfl

theorem early_reference_independent : earlyRadiation=
    (maximallyMixed Qubit).tensor (maximallyMixed Qubit) := by
  rw [early_source_return, Rainbow.first_radiation_independent]

/-- Any finite-Kraus radiation-only channel fails, not merely depth0 codes. -/
theorem no_early_radiation_channel : ¬CoherentRecovery earlyRadiation := by
  rw [early_source_return]
  exact Rainbow.no_recovery_before_D

/-- Native false=D0, true=B1; only ONE extra inside wire is retained at clock1.
The traced complement is A3,B2,A4; the original Ref5 stays external. -/
def earlyAccess : Density (Basis Unit × Basis Bool) :=
  (((RainbowFive.quantumWhole 1).marginalRight).reindex rainbowRadiationChart).marginalRight

theorem early_access_return : earlyAccess=rainbowRadiation := by
  rw [earlyAccess, quantum_core_return 1 (by omega), rainbowRadiation,
    Rainbow.quantum_whole 1 (by omega), Rainbow.quantum_whole 2 (by omega)]

theorem selected_D_return : physicalOutput false earlyAccess=unitQuantumSource := by
  rw [early_access_return, rainbow_D_output]

def selectD := (outputFamily ({false} : Finset Bool)).comp
  (reindexFamily (wireBasisEquiv (singletonWireEquiv false)))
def hFamily := isometryFamily (PlacedGate.single .h ()).matrix
  (PlacedGate.single .h ()).isometry
def interiorDecoder := selectD.comp hFamily

private theorem h_unit_return :
    (hFamily.withReference (Basis Unit)).apply unitQuantumSource=bellDensity (Basis Unit) := by
  unfold hFamily
  apply density_reindex_injective (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)
  rw [unit_gate_reference_chart, unit_source_chart, bellDensity_reindex]
  exact one_hadamard_decoder_success

/-- Complete actual decoder: trace available B1, select original D0, apply H. -/
theorem interior_decoder_return :
    (interiorDecoder.withReference (Basis Unit)).apply earlyAccess=bellDensity (Basis Unit) := by
  rw [interiorDecoder, KrausFamily.comp_reference_apply, selectD,
    KrausFamily.comp_reference_apply, reindexFamily_reference]
  change (hFamily.withReference (Basis Unit)).apply (physicalOutput false earlyAccess)=_
  rw [selected_D_return, h_unit_return]

theorem one_interior_D_suffices : CoherentRecovery earlyAccess :=
  coherent_of_family earlyAccess interiorDecoder interior_decoder_return

private theorem input_marginal5 (d : Fin 2) :
    (RainbowFive.classicalInput d).marginalRight=originalClassical 5 1 0 (by decide) d.val 0 := by
  apply density_ext
  ext i j
  simp only [RainbowFive.classicalInput, OriginalCircuitReturn.classicalInput,
    productSource, Density.marginalRight, partialTraceRight,
    Density.reindex, Matrix.submatrix_apply, Fintype.sum_unique]
  congr 1 <;> funext q <;> fin_cases q <;> rfl
private theorem input_marginal3 (d : Fin 2) :
    (Rainbow.classicalInput d).marginalRight=originalClassical 3 1 0 (by decide) d.val 0 := by
  apply density_ext
  ext i j
  simp only [Rainbow.classicalInput, OriginalCircuitReturn.classicalInput,
    productSource, Density.marginalRight, partialTraceRight,
    Density.reindex, Matrix.submatrix_apply, Fintype.sum_unique]
  congr 1 <;> funext q <;> fin_cases q <;> rfl

private theorem classical_initial_split (d : Fin 2) :
    (originalClassical 5 1 0 (by decide) d.val 0).reindex RainbowFive.splitBasis =
      (originalClassical 3 1 0 (by decide) d.val 0).tensor (basisState (zeroWord Bool)) := by
  have h5 : circuitZeroDensity (numericClassical 5 1 0 (by decide)
      (fun q => d.val.testBit q.val) (fun q => (0:ℕ).testBit q.val))=
      originalClassical 5 1 0 (by decide) d.val 0 := numericClassical_density _ _ _ _ _ _
  unfold RainbowFive.splitBasis
  rw [← density_reindex_trans, ← h5, ← circuitZeroDensity_map]
  have hw : (numericClassical 5 1 0 (by decide) (fun q => d.val.testBit q.val)
      (fun q => (0:ℕ).testBit q.val)).map
        (CliffordGate.map RainbowFive.wireSplit.toEmbedding) =
      (numericClassical 3 1 0 (by decide) (fun q => d.val.testBit q.val)
        (fun q => (0:ℕ).testBit q.val)).map
          (CliffordGate.map (Function.Embedding.inl : Fin 3 ↪ Fin 3 ⊕ Bool)) ++
            ([] : List (CliffordGate Bool)).map (CliffordGate.map Function.Embedding.inr) := by
    fin_cases d <;> rfl
  rw [hw, circuitZeroDensity_tensor, numericClassical_density]
  have hz : circuitZeroDensity ([] : List (CliffordGate Bool))=basisState (zeroWord Bool) := by
    unfold circuitZeroDensity
    exact density_encode_identity _ _
  rw [hz, wireTensor]
  simpa only [Equiv.symm_symm] using density_reindex_symm
    ((originalClassical 3 1 0 (by decide) d.val 0).tensor (basisState (zeroWord Bool)))
      (sumBasisEquiv (Fin 3) Bool).symm

/-- Full SAME classical n5 source, retaining D0/B1/A3 and the independent B2/A4. -/
theorem classical_state_split (d : Fin 2) (t : ℕ) (ht : 1≤t) :
    ((RainbowFive.schedule.state (RainbowFive.classicalInput d) t).marginalRight).reindex
      RainbowFive.splitBasis =
      ((Rainbow.schedule.state (Rainbow.classicalInput d) 1).marginalRight).tensor
        (circuitZeroDensity bellWord) := by
  have h5 : RainbowFive.schedule.cumulative t=cliffordCircuitMatrix RainbowFive.word := by
    rw [← LegalSchedule.compiled_matrix]
    exact congrArg cliffordCircuitMatrix
      (first_schedule_compiled_positive RainbowFive.order RainbowFive.word (by decide) t ht)
  have h3 : Rainbow.schedule.cumulative 1=cliffordCircuitMatrix Rainbow.word := by
    rw [← LegalSchedule.compiled_matrix]
    exact congrArg cliffordCircuitMatrix
      (first_schedule_compiled_positive Rainbow.order Rainbow.word (by decide) 1 (by decide))
  simp_rw [LegalSchedule.state_physical_marginal]
  rw [input_marginal5, input_marginal3, density_reindex_encode, classical_initial_split]
  apply density_ext
  simp only [Density.encode, Density.tensor, circuitZeroDensity]
  rw [h5, h3, RainbowFive.source_matrix, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

def classicalWhole (d : Fin 2) (t : ℕ) :=
  ((RainbowFive.schedule.state (RainbowFive.classicalInput d) t).marginalRight).reindex
    (RainbowFive.splitBasis.trans (Equiv.prodCongr Rainbow.localChart twoBasisEquiv))

theorem classical_core_return (d : Fin 2) (t : ℕ) (ht : 1≤t) :
    (classicalWhole d t).marginalRight=
      ((Rainbow.schedule.state (Rainbow.classicalInput d) 1).marginalRight).reindex Rainbow.localChart := by
  unfold classicalWhole
  rw [← density_reindex_trans, classical_state_split d t ht, tensor_reindex_pair,
    density_tensor_marginal]

def classicalEarly (d : Fin 2) : Density Qubit :=
  ((((classicalWhole d 1).marginalRight).reindex (Equiv.prodComm _ _)).marginalRight).marginalRight

theorem classical_early_return (d : Fin 2) : classicalEarly d=Rainbow.classicalFirstRadiation d := by
  rw [classicalEarly, classical_core_return d 1 (by omega), density_reindex_trans]
  rfl

theorem classical_early_complete (d : Fin 2) : classicalEarly d=maximallyMixed Qubit := by
  rw [classical_early_return, Rainbow.classical_first_radiation]

private theorem old_state_equal (d : Fin 2) :
    Rainbow.schedule.state (Rainbow.classicalInput d) 1=
      Rainbow.schedule.state (Rainbow.classicalInput d) 2 := by
  have h1 : Rainbow.schedule.cumulative 1=cliffordCircuitMatrix Rainbow.word := by
    rw [← LegalSchedule.compiled_matrix]
    exact congrArg cliffordCircuitMatrix
      (first_schedule_compiled_positive Rainbow.order Rainbow.word (by decide) 1 (by decide))
  have h2 : Rainbow.schedule.cumulative 2=cliffordCircuitMatrix Rainbow.word := by
    rw [← LegalSchedule.compiled_matrix]
    exact congrArg cliffordCircuitMatrix
      (first_schedule_compiled_positive Rainbow.order Rainbow.word (by decide) 2 (by decide))
  apply density_ext
  simp only [LegalSchedule.state, Density.encode]
  rw [h1, h2]

/-- At actual clock3 D0 is emitted; all four Bell wires are traced. -/
def classicalFutureD (d : Fin 2) : Density Qubit := (classicalWhole d 3).marginalRight.marginalRight

theorem classical_future_return (d : Fin 2) : classicalFutureD d=hadamardDiary d := by
  rw [classicalFutureD, classical_core_return d 3 (by omega), old_state_equal]
  exact Rainbow.classical_emitted_diary_return d

theorem future_X_record (d : Fin 2) :
    measurementReadout [.x] Prod.fst (classicalFutureD d)=FiniteLaw.point d := by
  rw [classical_future_return]
  exact measurement_x_readout d

theorem actual_source_strictness : classicalEarly 0=classicalEarly 1 ∧
    measurementReadout [.x] Prod.fst (classicalFutureD 0) ≠
      measurementReadout [.x] Prod.fst (classicalFutureD 1) := by
  constructor
  · rw [classical_early_complete, classical_early_complete]
  · rw [future_X_record, future_X_record]
    intro h
    have hh := congrArg (fun μ : FiniteLaw (Fin 2) => μ.mass 0) h
    norm_num [FiniteLaw.point] at hh

#print axioms quantum_core_return
#print axioms radiation_one
#print axioms D_interior
#print axioms early_source_return
#print axioms early_reference_independent
#print axioms no_early_radiation_channel
#print axioms early_access_return
#print axioms selected_D_return
#print axioms interior_decoder_return
#print axioms one_interior_D_suffices
#print axioms classical_state_split
#print axioms classical_core_return
#print axioms classical_early_return
#print axioms classical_early_complete
#print axioms classical_future_return
#print axioms future_X_record
#print axioms actual_source_strictness
end SixBirdsBH.Closure.SourceIndependence.RainbowFiveRecovery
