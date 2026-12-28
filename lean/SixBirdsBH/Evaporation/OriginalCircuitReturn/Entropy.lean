import SixBirdsBH.Evaporation.OriginalCircuitReturn.Cut

/-! Named original LegalSchedule.entropy is the actual computed packed
readout. The general theorem retains arbitrary correlated source matrices;
all four final consumers populate the source with ORIGINAL production-valid
constructors and their already proved canonical physical preparation words.
-/
noncomputable section
namespace SixBirdsBH.Evaporation.OriginalCircuitReturn
open SixBirdsBH.Evaporation SixBirdsBH.Certificates SixBirdsQGGR
open SixBirdsBH.Evaporation.CanonicalPreparation
open scoped Matrix Kronecker

variable {n e N : ℕ}

theorem radiationMask_min (order : Fin n ≃ Fin n) (t : ℕ) :
    radiationMask order t = radiationMask order (min t n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<n
  · let q : Fin n := ⟨i,hi⟩
    change (radiationMask order t).testBit q.val = (radiationMask order (min t n)).testBit q.val
    rw [radiationMask_bits,radiationMask_bits]
    simp [lt_min_iff,(order q).isLt]
  · rw [radiationMask_environment order t i (by omega),
      radiationMask_environment order (min t n) i (by omega)]

theorem legalPrefix_min {order : Fin n ≃ Fin n} (S : LegalSchedule order) (t : ℕ) (hN : n≤N) :
    legalPrefix S t hN = legalPrefix S (min t n) hN := by
  by_cases ht : t≤n
  · rw [Nat.min_eq_left ht]
  · unfold legalPrefix
    rw [Nat.min_eq_right (by omega),S.compiled_absorbing t (by omega)]

/-- Generic actual schedule/source interface. The source is the actual
prepared density, not an assumed preparation or cut-recognition theorem.
The formula uses t itself; min is eliminated by actual mask/word absorption. -/
theorem schedule_entropy_packed {order : Fin n ≃ Fin n} (S : LegalSchedule order)
    (t : ℕ) (h : n+e=N) (prep : List (CliffordGate (Fin N))) :
    S.entropy (productSource (e:=e) h (circuitZeroDensity prep)) t =
      packedReadout (radiationMask order t)
        (prep ++ legalPrefix S t (show n≤N by omega)) := by
  change renyiTwoBits
    (S.atCut (productSource (e:=e) h (circuitZeroDensity prep)) (min t n)).marginalRight = _
  calc
    _ = renyiTwoBits (evolvedAtCut (physicalOrder N (radiationMask order (min t n))).symm
        (legalPrefix S (min t n) (show n≤N by omega)) (circuitZeroDensity prep)).marginalRight := by
      rw [numeric_radiation_density order (min t n) h S,renyiTwoBits_reindex]
    _ = packedReadout (radiationMask order (min t n))
        (prep ++ legalPrefix S (min t n) (show n≤N by omega)) := preparedCut_rank _ _ _
    _ = packedReadout (radiationMask order t)
        (prep ++ legalPrefix S t (show n≤N by omega)) := by
      rw [← radiationMask_min order t,← legalPrefix_min S t (show n≤N by omega)]

/-- Full arbitrary correlated source: equality of named schedule entropy and
numeric-mask marginal, independent of any Clifford-preparation premise. -/
theorem schedule_entropy_numeric {order : Fin n ≃ Fin n} (S : LegalSchedule order)
    (t : ℕ) (h : n+e=N) (σ : Density (Basis (Fin N))) :
    S.entropy (productSource (e:=e) h σ) t =
      renyiTwoBits (evolvedAtCut (physicalOrder N (radiationMask order t)).symm
        (legalPrefix S t (show n≤N by omega)) σ).marginalRight := by
  have hc := numeric_radiation_density order (min t n) h S σ
  have hobs : S.entropy (productSource (e:=e) h σ) t =
      renyiTwoBits (evolvedAtCut (physicalOrder N (radiationMask order (min t n))).symm
        (legalPrefix S (min t n) (show n≤N by omega)) σ).marginalRight := by
    rw [hc,renyiTwoBits_reindex]
    rfl
  have hm := radiationMask_min order t
  have hp := legalPrefix_min S t (show n≤N by omega)
  rw [hm,hp]
  exact hobs

/-- These source inputs point directly to the four ORIGINAL source charts:
physical diary/formation, distinct Ref, and distinct E_F. Grouping inaccessible
Ref and E_F into one product coordinate neither traces nor identifies them. -/
def classicalInput (n m k : ℕ) (h : m+k≤n) (diary formation : ℕ) :
    Density (Basis (Fin n) × Basis (Fin 0)) :=
  productSource (n:=n) (e:=0) (N:=n) (by omega) (originalClassical n m k h diary formation)

def quantumInput (n m k : ℕ) (h : m+k≤n) (formation : ℕ) :
    Density (Basis (Fin n) × Basis (Fin m)) :=
  productSource (n:=n) (e:=m) (N:=n+m) rfl (originalQuantum n m k h formation)

def classicalPurifiedInput (n m k : ℕ) (h : m+k≤n) (diary : ℕ) :
    Density (Basis (Fin n) × Basis (Fin k)) :=
  productSource (n:=n) (e:=k) (N:=n+k) rfl (originalClassicalPurified n m k h diary)

def quantumPurifiedInput (n m k : ℕ) (h : m+k≤n) :
    Density (Basis (Fin n) × Basis (Fin (m+k))) :=
  productSource (n:=n) (e:=m+k) (N:=n+m+k) (by omega) (originalQuantumPurified n m k h)

theorem original_classical_entropy {n m k diary formation : ℕ} {order : Fin n ≃ Fin n}
    (valid : ProductionValid n m k diary formation false false) (S : LegalSchedule order) (t : ℕ) :
    S.entropy (classicalInput n m k valid.2.1 diary formation) t =
      packedReadout (radiationMask order t)
        (numericClassical n m k valid.2.1 (fun q => diary.testBit q.val) (fun q => formation.testBit q.val) ++
          legalPrefix S t (le_refl n)) := by
  unfold classicalInput originalClassical
  rw [← numericClassical_density]
  exact schedule_entropy_packed S t (e:=0) (by omega) _

theorem original_quantum_entropy {n m k formation : ℕ} {order : Fin n ≃ Fin n}
    (valid : ProductionValid n m k 0 formation true false) (S : LegalSchedule order) (t : ℕ) :
    S.entropy (quantumInput n m k valid.2.1 formation) t =
      packedReadout (radiationMask order t)
        (numericQuantum n m k valid.2.1 (fun q => formation.testBit q.val) ++
          legalPrefix S t (show n≤n+m by omega)) := by
  unfold quantumInput originalQuantum
  rw [← numericQuantum_density]
  exact schedule_entropy_packed S t (e:=m) rfl _

theorem original_classical_purified_entropy {n m k diary : ℕ} {order : Fin n ≃ Fin n}
    (valid : ProductionValid n m k diary 0 false true) (S : LegalSchedule order) (t : ℕ) :
    S.entropy (classicalPurifiedInput n m k valid.2.1 diary) t =
      packedReadout (radiationMask order t)
        (numericClassicalPurified n m k valid.2.1 (fun q => diary.testBit q.val) ++
          legalPrefix S t (show n≤n+k by omega)) := by
  unfold classicalPurifiedInput originalClassicalPurified
  rw [← numericClassicalPurified_density]
  exact schedule_entropy_packed S t (e:=k) rfl _

theorem original_quantum_purified_entropy {n m k : ℕ} {order : Fin n ≃ Fin n}
    (valid : ProductionValid n m k 0 0 true true) (S : LegalSchedule order) (t : ℕ) :
    S.entropy (quantumPurifiedInput n m k valid.2.1) t =
      packedReadout (radiationMask order t)
        (numericQuantumPurified n m k valid.2.1 ++
          legalPrefix S t (show n≤n+m+k by omega)) := by
  unfold quantumPurifiedInput originalQuantumPurified
  rw [← numericQuantumPurified_density]
  exact schedule_entropy_packed S t (e:=m+k) (by omega) _

#print axioms radiationMask_min
#print axioms legalPrefix_min
#print axioms schedule_entropy_numeric
#print axioms schedule_entropy_packed
#print axioms original_classical_entropy
#print axioms original_quantum_entropy
#print axioms original_classical_purified_entropy
#print axioms original_quantum_purified_entropy
end SixBirdsBH.Evaporation.OriginalCircuitReturn
