import SixBirdsBH.Evaporation.GeometricFrontier.Blank4
import SixBirdsBH.Evaporation.GeometricFrontier.Relabel
import SixBirdsBH.Evaporation.CanonicalPreparation.Indices
import SixBirdsBH.Recovery.CoherentSource
import SixBirdsBH.Recovery.ChoiClassicalReturn

noncomputable section
open scoped BigOperators Matrix Kronecker
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction

abbrev OriginalD := Fin 1
abbrev OriginalF := Fin 1
abbrev OriginalZ4 := Fin 2
abbrev OriginalP4 := ClassicalWires OriginalD OriginalF OriginalZ4

def originalOrder4 : OriginalP4 ≃ Fin 4 :=
  CanonicalPreparation.physicalChart 4 1 1 (by decide)

def originalNetworkSchedule4 (w0 wL wR : List (CliffordGate Bool)) : LegalSchedule originalOrder4 :=
  pullNumericSchedule originalOrder4 (networkSchedule4 w0 wL wR)

def originalNumericChart4 (E : Type*) :
    (Basis OriginalP4 × Basis E) ≃ (Basis (Fin 4) × Basis E) :=
  Equiv.prodCongr (wireBasisEquiv originalOrder4) (Equiv.refl _)

def singleWord (q : Qubit) : Basis (Fin 1) := fun _ => q

def quantumDFChart4 : ((Basis OriginalD × Basis OriginalD) × Basis OriginalF) ≃
    (PairSpace × Basis OriginalD) where
  toFun p := ((p.1.1 0,p.2 0),p.1.2)
  invFun p := ((singleWord p.1.1,p.2),singleWord p.1.2)
  left_inv p := by
    rcases p with ⟨⟨d,r⟩,f⟩
    apply Prod.ext
    · apply Prod.ext
      · funext q; fin_cases q; rfl
      · rfl
    · funext q; fin_cases q; rfl
  right_inv _ := rfl

def classicalDFInput4 (d : OriginalD → Bool) (f : OriginalF → Bool) :
    Density (PairSpace × Basis (Fin 0)) :=
  basisState (((flagWord d) 0,(flagWord f) 0),zeroWord (Fin 0))

def quantumDFInput4 (f : OriginalF → Bool) : Density (PairSpace × Basis OriginalD) :=
  ((bellDensity (Basis OriginalD)).tensor (basisState (flagWord f))).reindex quantumDFChart4

def classicalPurifiedDFChart4 : (Basis OriginalD × (Basis OriginalF × Basis OriginalF)) ≃
    (PairSpace × Basis OriginalF) where
  toFun p := ((p.1 0,p.2.1 0),p.2.2)
  invFun p := (singleWord p.1.1,(singleWord p.1.2,p.2))
  left_inv p := by
    rcases p with ⟨d,f,e⟩
    apply Prod.ext
    · funext q; fin_cases q; rfl
    · apply Prod.ext
      · funext q; fin_cases q; rfl
      · rfl
  right_inv _ := rfl

def classicalPurifiedDFInput4 (d : OriginalD → Bool) : Density (PairSpace × Basis OriginalF) :=
  ((basisState (flagWord d)).tensor (bellDensity (Basis OriginalF))).reindex classicalPurifiedDFChart4

def coherentDFChart4 : ((Basis OriginalD × Basis OriginalD) × (Basis OriginalF × Basis OriginalF)) ≃
    (PairSpace × Basis (OriginalD ⊕ OriginalF)) where
  toFun p := ((p.1.1 0,p.2.1 0),Sum.elim p.1.2 p.2.2)
  invFun p := ((singleWord p.1.1,fun q => p.2 (.inl q)),
    (singleWord p.1.2,fun q => p.2 (.inr q)))
  left_inv p := by
    rcases p with ⟨⟨d,r⟩,f,e⟩
    apply Prod.ext <;> apply Prod.ext
    · funext q; fin_cases q; rfl
    · rfl
    · funext q; fin_cases q; rfl
    · rfl
  right_inv p := by apply Prod.ext; rfl; funext q; cases q <;> rfl

def coherentDFInput4 : Density (PairSpace × Basis (OriginalD ⊕ OriginalF)) :=
  ((bellDensity (Basis OriginalD)).tensor (bellDensity (Basis OriginalF))).reindex coherentDFChart4

/-- All original D/F/blank labels have their physical numeric roles. -/
theorem originalOrder4_roles :
    originalOrder4 (.inl 0) = 0 ∧ originalOrder4 (.inr (.inl 0)) = 1 ∧
      originalOrder4 (.inr (.inr 0)) = 2 ∧ originalOrder4 (.inr (.inr 1)) = 3 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The source identities below are to be constructed from the original
constructors; no source equation, entropy or decoder field is an input. -/

def numericBlank4 (p : Basis (Fin 4)) : Basis OriginalZ4 := ![p 2,p 3]

theorem numeric_diary4 (p : Basis (Fin 4)) :
    diaryPart ((wireBasisEquiv originalOrder4).symm p) = singleWord (p 0) := by
  funext q
  fin_cases q
  rfl

theorem numeric_formation4 (p : Basis (Fin 4)) :
    (fun q : OriginalF => ((wireBasisEquiv originalOrder4).symm p) (.inr (.inl q))) = singleWord (p 1) := by
  funext q
  fin_cases q
  rfl

theorem numeric_blank4 (p : Basis (Fin 4)) :
    (fun q : OriginalZ4 => ((wireBasisEquiv originalOrder4).symm p) (.inr (.inr q))) = numericBlank4 p := by
  funext q
  fin_cases q <;> rfl

theorem numeric_blank4_zero (p : Basis (Fin 4)) :
    numericBlank4 p = zeroWord OriginalZ4 ↔ p 2=0 ∧ p 3=0 := by
  constructor
  · intro h
    exact ⟨congrFun h 0,congrFun h 1⟩
  · intro h
    funext q
    fin_cases q
    · exact h.1
    · exact h.2

theorem singleWord_flag (q : Qubit) (f : Fin 1 → Bool) :
    singleWord q = flagWord f ↔ q=(flagWord f) 0 := by
  constructor
  · intro h; exact congrFun h 0
  · intro h; funext i; fin_cases i; exact h

theorem numeric_classical_flags4 (p : Basis (Fin 4)) (d : OriginalD → Bool) (f : OriginalF → Bool) :
    (wireBasisEquiv originalOrder4).symm p = flagWord (classicalFlags (Z:=OriginalZ4) d f) ↔
      p 0=(flagWord d) 0 ∧ p 1=(flagWord f) 0 ∧ p 2=0 ∧ p 3=0 := by
  constructor
  · intro h
    exact ⟨congrFun h (.inl 0),congrFun h (.inr (.inl 0)),
      congrFun h (.inr (.inr 0)),congrFun h (.inr (.inr 1))⟩
  · intro h
    funext q
    rcases q with d | f | z
    · fin_cases d; exact h.1
    · fin_cases f; exact h.2.1
    · fin_cases z
      · exact h.2.2.1
      · exact h.2.2.2

theorem numeric_rest_flags4 (p : Basis (Fin 4)) (f : OriginalF → Bool) :
    restPart ((wireBasisEquiv originalOrder4).symm p) = flagWord (formationFlags (Z:=OriginalZ4) f) ↔
      p 1=(flagWord f) 0 ∧ p 2=0 ∧ p 3=0 := by
  constructor
  · intro h
    exact ⟨congrFun h (.inl 0),congrFun h (.inr 0),congrFun h (.inr 1)⟩
  · intro h
    funext q
    rcases q with f | z
    · fin_cases f; exact h.1
    · fin_cases z
      · exact h.2.1
      · exact h.2.2

theorem classical_input_original4 (d : OriginalD → Bool) (f : OriginalF → Bool) :
    zeroBlankInput4 (classicalDFInput4 d f) =
      (classicalScheduleInitial (Z:=OriginalZ4) d f).reindex (originalNumericChart4 (Fin 0)) := by
  apply density_ext
  ext ⟨p,e⟩ ⟨q,g⟩
  rw [zeroBlankInput4_entry]
  change (basisState (((flagWord d) 0,(flagWord f) 0),zeroWord (Fin 0))).matrix ((p 0,p 1),e) ((q 0,q 1),g) *
    (basisState (0,0) : Density PairSpace).matrix (p 2,p 3) (q 2,q 3) =
    (basisState (flagWord (classicalFlags (Z:=OriginalZ4) d f))).matrix
      ((wireBasisEquiv originalOrder4).symm p) ((wireBasisEquiv originalOrder4).symm q) *
        (basisState (zeroWord (Fin 0))).matrix e g
  simp only [basisState,Density.pure,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply,Prod.mk.injEq,numeric_classical_flags4]
  split_ifs <;> simp_all [mul_comm,mul_left_comm,mul_assoc]

theorem quantum_input_original4 (f : OriginalF → Bool) :
    zeroBlankInput4 (quantumDFInput4 f) =
      (quantumScheduleInitial (D:=OriginalD) (Z:=OriginalZ4) f).reindex (originalNumericChart4 OriginalD) := by
  apply density_ext
  ext ⟨p,r⟩ ⟨q,s⟩
  rw [zeroBlankInput4_entry]
  change ((bellDensity (Basis OriginalD)).matrix (singleWord (p 0),r) (singleWord (q 0),s) *
      (basisState (flagWord f)).matrix (singleWord (p 1)) (singleWord (q 1))) *
      (basisState (0,0) : Density PairSpace).matrix (p 2,p 3) (q 2,q 3) =
    (quantumScheduleInitial (D:=OriginalD) (Z:=OriginalZ4) f).matrix
      (((wireBasisEquiv originalOrder4).symm p),r) (((wireBasisEquiv originalOrder4).symm q),s)
  rw [quantum_initial_kernel,numeric_diary4,numeric_diary4]
  simp only [basisState,Density.pure,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply,Prod.mk.injEq,singleWord_flag,numeric_rest_flags4]
  split_ifs <;> simp_all [mul_comm,mul_left_comm,mul_assoc]


theorem classical_purified_initial_entry4 (d : OriginalD → Bool)
    (p q : Basis OriginalP4) (e f : Basis OriginalF) :
    (classicalFormationPurified (F:=OriginalF) (Z:=OriginalZ4) d).matrix (p,e) (q,f) =
      (basisState (flagWord d,zeroWord OriginalZ4)).matrix
        (diaryPart p,fun z => p (.inr (.inr z))) (diaryPart q,fun z => q (.inr (.inr z))) *
      (bellDensity (Basis OriginalF)).matrix
        ((fun x => p (.inr (.inl x))),e) ((fun x => q (.inr (.inl x))),f) := rfl

theorem coherent_initial_entry4 (p q : Basis OriginalP4) (e f : Basis (OriginalD ⊕ OriginalF)) :
    (coherentInitial (D:=OriginalD) (F:=OriginalF) (Z:=OriginalZ4)).matrix (p,e) (q,f) =
      ((bellDensity (Basis OriginalD)).matrix
        (diaryPart p,fun d => e (.inl d)) (diaryPart q,fun d => f (.inl d)) *
        (basisState (zeroWord OriginalZ4)).matrix
          (fun z => p (.inr (.inr z))) (fun z => q (.inr (.inr z)))) *
      (bellDensity (Basis OriginalF)).matrix
        ((fun x => p (.inr (.inl x))),fun x => e (.inr x))
        ((fun x => q (.inr (.inl x))),fun x => f (.inr x)) := rfl

theorem classical_purified_input_original4 (d : OriginalD → Bool) :
    zeroBlankInput4 (classicalPurifiedDFInput4 d) =
      (classicalFormationPurified (F:=OriginalF) (Z:=OriginalZ4) d).reindex
        (originalNumericChart4 OriginalF) := by
  apply density_ext
  ext ⟨p,e⟩ ⟨q,f⟩
  rw [zeroBlankInput4_entry]
  change ((basisState (flagWord d)).matrix (singleWord (p 0)) (singleWord (q 0)) *
      (bellDensity (Basis OriginalF)).matrix (singleWord (p 1),e) (singleWord (q 1),f)) *
      (basisState (0,0) : Density PairSpace).matrix (p 2,p 3) (q 2,q 3) =
    (classicalFormationPurified (F:=OriginalF) (Z:=OriginalZ4) d).matrix
      ((wireBasisEquiv originalOrder4).symm p,e) ((wireBasisEquiv originalOrder4).symm q,f)
  rw [classical_purified_initial_entry4,numeric_diary4,numeric_diary4,
    numeric_formation4,numeric_formation4,numeric_blank4,numeric_blank4]
  simp only [basisState,Density.pure,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply,Prod.mk.injEq,singleWord_flag,numeric_blank4_zero]
  split_ifs <;> simp_all [mul_comm,mul_left_comm,mul_assoc]

theorem coherent_input_original4 :
    zeroBlankInput4 coherentDFInput4 =
      (coherentInitial (D:=OriginalD) (F:=OriginalF) (Z:=OriginalZ4)).reindex
        (originalNumericChart4 (OriginalD ⊕ OriginalF)) := by
  apply density_ext
  ext ⟨p,e⟩ ⟨q,f⟩
  rw [zeroBlankInput4_entry]
  change ((bellDensity (Basis OriginalD)).matrix
      (singleWord (p 0),fun d => e (.inl d)) (singleWord (q 0),fun d => f (.inl d)) *
      (bellDensity (Basis OriginalF)).matrix
      (singleWord (p 1),fun x => e (.inr x)) (singleWord (q 1),fun x => f (.inr x))) *
      (basisState (0,0) : Density PairSpace).matrix (p 2,p 3) (q 2,q 3) =
    (coherentInitial (D:=OriginalD) (F:=OriginalF) (Z:=OriginalZ4)).matrix
      ((wireBasisEquiv originalOrder4).symm p,e) ((wireBasisEquiv originalOrder4).symm q,f)
  rw [coherent_initial_entry4,numeric_diary4,numeric_diary4,
    numeric_formation4,numeric_formation4,numeric_blank4,numeric_blank4]
  simp only [basisState,Density.pure,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply,Prod.mk.injEq,numeric_blank4_zero]
  split_ifs <;> simp_all [mul_comm,mul_left_comm,mul_assoc]

/-- All four endpoints are FULL original source returns, with actual Ref/E_F. -/
theorem original_classical_frontier4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ)
    (d : OriginalD → Bool) (f : OriginalF → Bool) :
    frontierDensity4 w0 wL wR t (classicalDFInput4 d f) =
      ((originalNetworkSchedule4 w0 wL wR).state (classicalScheduleInitial (Z:=OriginalZ4) d f) t).reindex
        (originalNumericChart4 (Fin 0)) := by
  rw [frontier_density_original_state4,classical_input_original4]
  exact (pull_state originalOrder4 (networkSchedule4 w0 wL wR) _ t).symm

theorem original_quantum_frontier4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ)
    (f : OriginalF → Bool) :
    frontierDensity4 w0 wL wR t (quantumDFInput4 f) =
      ((originalNetworkSchedule4 w0 wL wR).state (quantumScheduleInitial (D:=OriginalD) (Z:=OriginalZ4) f) t).reindex
        (originalNumericChart4 OriginalD) := by
  rw [frontier_density_original_state4,quantum_input_original4]
  exact (pull_state originalOrder4 (networkSchedule4 w0 wL wR) _ t).symm

theorem original_classical_purified_frontier4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ)
    (d : OriginalD → Bool) :
    frontierDensity4 w0 wL wR t (classicalPurifiedDFInput4 d) =
      ((originalNetworkSchedule4 w0 wL wR).state
        (classicalFormationPurified (F:=OriginalF) (Z:=OriginalZ4) d) t).reindex
        (originalNumericChart4 OriginalF) := by
  rw [frontier_density_original_state4,classical_purified_input_original4]
  exact (pull_state originalOrder4 (networkSchedule4 w0 wL wR) _ t).symm

theorem original_coherent_frontier4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ) :
    frontierDensity4 w0 wL wR t coherentDFInput4 =
      ((originalNetworkSchedule4 w0 wL wR).state
        (coherentInitial (D:=OriginalD) (F:=OriginalF) (Z:=OriginalZ4)) t).reindex
        (originalNumericChart4 (OriginalD ⊕ OriginalF)) := by
  rw [frontier_density_original_state4,coherent_input_original4]
  exact (pull_state originalOrder4 (networkSchedule4 w0 wL wR) _ t).symm

#print axioms originalOrder4_roles
#print axioms classical_input_original4
#print axioms quantum_input_original4
#print axioms classical_purified_input_original4
#print axioms coherent_input_original4
#print axioms original_classical_frontier4
#print axioms original_quantum_frontier4
#print axioms original_classical_purified_frontier4
#print axioms original_coherent_frontier4
end SixBirdsBH.Evaporation.GeometricFrontier
