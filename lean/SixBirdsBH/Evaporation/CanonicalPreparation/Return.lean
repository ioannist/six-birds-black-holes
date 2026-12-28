import SixBirdsBH.Evaporation.CanonicalPreparation.Prefix
import SixBirdsBH.Evaporation.Packed.Return

/-! Full original source, actual legal physical suffix, and DERIVED physical
radiation mask return to the actual computed packed readout. No assumed
initialization/row/entropy field. The physical-vs-Ref operator distinction is
proved on arbitrary input densities, independently of Bell symmetry.
-/
noncomputable section
namespace SixBirdsBH.Evaporation.CanonicalPreparation
open SixBirdsBH.Evaporation SixBirdsBH.Certificates SixBirdsQGGR
open SixBirdsBH.Evaporation.PackedConjugation
open scoped Matrix Kronecker

/-- Actual full-state diagram: extended legal schedule equals the numeric
physical prefix, for an arbitrary correlated Ref/E_F input, not only Bell. -/
theorem legalPrefix_state {n e N : ℕ} {order : Fin n ≃ Fin n}
    (S : LegalSchedule order) (t : ℕ) (h : n+e=N) (σ : Density (Basis (Fin N))) :
    σ.encode (cliffordCircuitMatrix (legalPrefix S t (show n ≤ N by omega)))
        (cliffordCircuit_isClifford _).1 =
      (S.state (((σ.reindex (wireBasisEquiv (physicalEnvironmentChart n e N h)).symm).reindex
        (sumBasisEquiv (Fin n) (Fin e)))) t).reindex
          ((sumBasisEquiv (Fin n) (Fin e)).symm.trans
            (wireBasisEquiv (physicalEnvironmentChart n e N h))) := by
  rw [LegalSchedule.state]
  rw [density_reindex_encode]
  have hρ : ((((σ.reindex (wireBasisEquiv (physicalEnvironmentChart n e N h)).symm).reindex
      (sumBasisEquiv (Fin n) (Fin e)))).reindex
        ((sumBasisEquiv (Fin n) (Fin e)).symm.trans
          (wireBasisEquiv (physicalEnvironmentChart n e N h)))) = σ := by
    rw [← density_reindex_trans, density_reindex_symm]
    simpa only [Equiv.symm_symm] using density_reindex_symm σ
      (wireBasisEquiv (physicalEnvironmentChart n e N h)).symm
  rw [hρ]
  apply density_ext
  simp only [Density.encode]
  rw [legalPrefix_matrix (e:=e) S t h]
  rfl

def packedReadout {N : ℕ} (mask : ℕ) (word : List (CliffordGate (Fin N))) : ℕ :=
  Fintype.card (RadiationWires N mask) -
    (N - packedRank (N+N) (List.ofFn (PackedConjugation.physicalRows mask word)))

/-- Helper takes the actual prep word, not a supplied preparation theorem.
Every original-source consumer below populates it with its literal producer. -/
theorem preparedCut_rank {N : ℕ} (mask : ℕ) (prep suffix : List (CliffordGate (Fin N))) :
    renyiTwoBits (evolvedAtCut (physicalOrder N mask).symm suffix (circuitZeroDensity prep)).marginalRight =
      packedReadout mask (prep++suffix) := by
  rw [evolvedAtCut_prepend]
  exact physical_entropy_packedRank mask (prep++suffix)

def originalClassical (n m k : ℕ) (h : m+k ≤ n) (diary formation : ℕ) : Density (Basis (Fin n)) :=
  (classicalConditioned (Z:=Fin (ZCount n m k)) (fun q : Fin m => diary.testBit q.val)
    (fun q : Fin k => formation.testBit q.val)).reindex (wireBasisEquiv (physicalChart n m k h))

def originalQuantum (n m k : ℕ) (h : m+k ≤ n) (formation : ℕ) : Density (Basis (Fin (n+m))) :=
  (quantumConditioned (D:=Fin m) (Z:=Fin (ZCount n m k))
    (fun q : Fin k => formation.testBit q.val)).reindex (wireBasisEquiv (quantumChart n m k h))

def originalClassicalPurified (n m k : ℕ) (h : m+k ≤ n) (diary : ℕ) : Density (Basis (Fin (n+k))) :=
  ((classicalFormationPurified (F:=Fin k) (Z:=Fin (ZCount n m k))
    (fun q : Fin m => diary.testBit q.val)).reindex
      (sumBasisEquiv (ClassicalWires (Fin m) (Fin k) (Fin (ZCount n m k))) (Fin k)).symm).reindex
        (wireBasisEquiv (classicalPurifiedChart n m k h))

def originalQuantumPurified (n m k : ℕ) (h : m+k ≤ n) : Density (Basis (Fin (n+m+k))) :=
  ((quantumFormationPurified (D:=Fin m) (F:=Fin k) (Z:=Fin (ZCount n m k))).reindex
    (sumBasisEquiv (QuantumWires (Fin m) (Fin k) (Fin (ZCount n m k))) (Fin k)).symm).reindex
      (wireBasisEquiv (quantumPurifiedChart n m k h))

/-- Numeric acceptance returns the full ORIGINAL source, not merely its
entropy. This is the forward decoder/constructor direction. -/
theorem production_classical_source (n m k diary formation : ℕ) (h : m+k ≤ n) :
    (decodePhysicalWord n (productionWord n m k diary formation false false)).map circuitZeroDensity =
      some (originalClassical n m k h diary formation) := by
  rw [production_classical_decodes n m k diary formation h,Option.map_some,numericClassical_density]
  rfl

theorem production_quantum_source (n m k formation : ℕ) (h : m+k ≤ n) :
    (decodePhysicalWord (n+m) (productionWord n m k 0 formation true false)).map circuitZeroDensity =
      some (originalQuantum n m k h formation) := by
  rw [production_quantum_decodes n m k formation h,Option.map_some,numericQuantum_density]
  rfl

theorem production_classical_purified_source (n m k diary : ℕ) (h : m+k ≤ n) :
    (decodePhysicalWord (n+k) (productionWord n m k diary 0 false true)).map circuitZeroDensity =
      some (originalClassicalPurified n m k h diary) := by
  rw [production_classical_purified_decodes n m k diary h,Option.map_some,numericClassicalPurified_density]
  rfl

theorem production_quantum_purified_source (n m k : ℕ) (h : m+k ≤ n) :
    (decodePhysicalWord (n+m+k) (productionWord n m k 0 0 true true)).map circuitZeroDensity =
      some (originalQuantumPurified n m k h) := by
  rw [production_quantum_purified_decodes n m k h,Option.map_some,numericQuantumPurified_density]
  rfl

/-- Production-valid source labels, actual legal suffix, actual emitted mask.
The mask has already been proved to exclude every Ref/E_F coordinate. -/
theorem original_classical_rank {n m k diary formation : ℕ} {order : Fin n ≃ Fin n}
    (valid : ProductionValid n m k diary formation false false) (S : LegalSchedule order) (t : ℕ) :
    renyiTwoBits (evolvedAtCut (physicalOrder n (radiationMask order t)).symm
      (legalPrefix S t (le_refl n)) (originalClassical n m k valid.2.1 diary formation)).marginalRight =
      packedReadout (radiationMask order t)
        (numericClassical n m k valid.2.1 (fun q => diary.testBit q.val) (fun q => formation.testBit q.val) ++
          legalPrefix S t (le_refl n)) := by
  unfold originalClassical
  rw [← numericClassical_density]
  exact preparedCut_rank _ _ _

theorem original_quantum_rank {n m k formation : ℕ} {order : Fin n ≃ Fin n}
    (valid : ProductionValid n m k 0 formation true false) (S : LegalSchedule order) (t : ℕ) :
    renyiTwoBits (evolvedAtCut (physicalOrder (n+m) (radiationMask order t)).symm
      (legalPrefix S t (show n ≤ n+m by omega)) (originalQuantum n m k valid.2.1 formation)).marginalRight =
      packedReadout (radiationMask order t)
        (numericQuantum n m k valid.2.1 (fun q => formation.testBit q.val) ++
          legalPrefix S t (show n ≤ n+m by omega)) := by
  unfold originalQuantum
  rw [← numericQuantum_density]
  exact preparedCut_rank _ _ _

theorem original_classical_purified_rank {n m k diary : ℕ} {order : Fin n ≃ Fin n}
    (valid : ProductionValid n m k diary 0 false true) (S : LegalSchedule order) (t : ℕ) :
    renyiTwoBits (evolvedAtCut (physicalOrder (n+k) (radiationMask order t)).symm
      (legalPrefix S t (show n ≤ n+k by omega)) (originalClassicalPurified n m k valid.2.1 diary)).marginalRight =
      packedReadout (radiationMask order t)
        (numericClassicalPurified n m k valid.2.1 (fun q => diary.testBit q.val) ++
          legalPrefix S t (show n ≤ n+k by omega)) := by
  unfold originalClassicalPurified
  rw [← numericClassicalPurified_density]
  exact preparedCut_rank _ _ _

theorem original_quantum_purified_rank {n m k : ℕ} {order : Fin n ≃ Fin n}
    (valid : ProductionValid n m k 0 0 true true) (S : LegalSchedule order) (t : ℕ) :
    renyiTwoBits (evolvedAtCut (physicalOrder (n+m+k) (radiationMask order t)).symm
      (legalPrefix S t (show n ≤ n+m+k by omega)) (originalQuantumPurified n m k valid.2.1)).marginalRight =
      packedReadout (radiationMask order t)
        (numericQuantumPurified n m k valid.2.1 ++
          legalPrefix S t (show n ≤ n+m+k by omega)) := by
  unfold originalQuantumPurified
  rw [← numericQuantumPurified_density]
  exact preparedCut_rank _ _ _

#print axioms legalPrefix_state
#print axioms preparedCut_rank
#print axioms production_classical_source
#print axioms production_quantum_source
#print axioms production_classical_purified_source
#print axioms production_quantum_purified_source
#print axioms original_classical_rank
#print axioms original_quantum_rank
#print axioms original_classical_purified_rank
#print axioms original_quantum_purified_rank
end SixBirdsBH.Evaporation.CanonicalPreparation
