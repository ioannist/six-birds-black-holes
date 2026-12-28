import SixBirdsBH.Evaporation.GeometricFrontier.Blank5
import SixBirdsBH.Evaporation.GeometricFrontier.Relabel
import SixBirdsBH.Evaporation.CanonicalPreparation.Indices
import SixBirdsBH.Recovery.CoherentSource
import SixBirdsBH.Recovery.ChoiClassicalReturn

noncomputable section
open scoped BigOperators Matrix Kronecker
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction

abbrev OriginalD5 := Fin 1
abbrev OriginalF5 := Fin 1
abbrev OriginalZ5 := Fin 3
abbrev OriginalP5 := ClassicalWires OriginalD5 OriginalF5 OriginalZ5

def originalOrder5 : OriginalP5 ≃ Fin 5 :=
  CanonicalPreparation.physicalChart 5 1 1 (by decide)

def originalNetworkSchedule5 (w0 wL wR wT : List (CliffordGate Bool)) : LegalSchedule originalOrder5 :=
  pullNumericSchedule originalOrder5 (networkSchedule5 w0 wL wR wT)

def originalNumericChart5 (E : Type*) :
    (Basis OriginalP5 × Basis E) ≃ (Basis (Fin 5) × Basis E) :=
  Equiv.prodCongr (wireBasisEquiv originalOrder5) (Equiv.refl _)

def singleWord5 (q : Qubit) : Basis (Fin 1) := fun _ => q

def quantumDFChart5 : ((Basis OriginalD5 × Basis OriginalD5) × Basis OriginalF5) ≃
    (PairSpace × Basis OriginalD5) where
  toFun p := ((p.1.1 0,p.2 0),p.1.2)
  invFun p := ((singleWord5 p.1.1,p.2),singleWord5 p.1.2)
  left_inv p := by
    rcases p with ⟨⟨d,r⟩,f⟩
    apply Prod.ext
    · apply Prod.ext
      · funext q; fin_cases q; rfl
      · rfl
    · funext q; fin_cases q; rfl
  right_inv _ := rfl

def classicalDFInput5 (d : OriginalD5 → Bool) (f : OriginalF5 → Bool) :
    Density (PairSpace × Basis (Fin 0)) :=
  basisState (((flagWord d) 0,(flagWord f) 0),zeroWord (Fin 0))

def quantumDFInput5 (f : OriginalF5 → Bool) : Density (PairSpace × Basis OriginalD5) :=
  ((bellDensity (Basis OriginalD5)).tensor (basisState (flagWord f))).reindex quantumDFChart5

def classicalPurifiedDFChart5 : (Basis OriginalD5 × (Basis OriginalF5 × Basis OriginalF5)) ≃
    (PairSpace × Basis OriginalF5) where
  toFun p := ((p.1 0,p.2.1 0),p.2.2)
  invFun p := (singleWord5 p.1.1,(singleWord5 p.1.2,p.2))
  left_inv p := by
    rcases p with ⟨d,f,e⟩
    apply Prod.ext
    · funext q; fin_cases q; rfl
    · apply Prod.ext
      · funext q; fin_cases q; rfl
      · rfl
  right_inv _ := rfl

def classicalPurifiedDFInput5 (d : OriginalD5 → Bool) : Density (PairSpace × Basis OriginalF5) :=
  ((basisState (flagWord d)).tensor (bellDensity (Basis OriginalF5))).reindex classicalPurifiedDFChart5

def coherentDFChart5 : ((Basis OriginalD5 × Basis OriginalD5) × (Basis OriginalF5 × Basis OriginalF5)) ≃
    (PairSpace × Basis (OriginalD5 ⊕ OriginalF5)) where
  toFun p := ((p.1.1 0,p.2.1 0),Sum.elim p.1.2 p.2.2)
  invFun p := ((singleWord5 p.1.1,fun q => p.2 (.inl q)),
    (singleWord5 p.1.2,fun q => p.2 (.inr q)))
  left_inv p := by
    rcases p with ⟨⟨d,r⟩,f,e⟩
    apply Prod.ext <;> apply Prod.ext
    · funext q; fin_cases q; rfl
    · rfl
    · funext q; fin_cases q; rfl
    · rfl
  right_inv p := by apply Prod.ext; rfl; funext q; cases q <;> rfl

def coherentDFInput5 : Density (PairSpace × Basis (OriginalD5 ⊕ OriginalF5)) :=
  ((bellDensity (Basis OriginalD5)).tensor (bellDensity (Basis OriginalF5))).reindex coherentDFChart5

/-- All original D/F/blank labels have their physical numeric roles. -/
theorem originalOrder5_roles :
    originalOrder5 (.inl 0) = 0 ∧ originalOrder5 (.inr (.inl 0)) = 1 ∧
      originalOrder5 (.inr (.inr 0)) = 2 ∧ originalOrder5 (.inr (.inr 1)) = 3 ∧
        originalOrder5 (.inr (.inr 2)) = 4 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The source identities below are to be constructed from the original
constructors; no source equation, entropy or decoder field is an input. -/

def numericBlank5 (p : Basis (Fin 5)) : Basis OriginalZ5 := ![p 2,p 3,p 4]

theorem numeric_diary5 (p : Basis (Fin 5)) :
    diaryPart ((wireBasisEquiv originalOrder5).symm p) = singleWord5 (p 0) := by
  funext q
  fin_cases q
  rfl

theorem numeric_formation5 (p : Basis (Fin 5)) :
    (fun q : OriginalF5 => ((wireBasisEquiv originalOrder5).symm p) (.inr (.inl q))) = singleWord5 (p 1) := by
  funext q
  fin_cases q
  rfl

theorem numeric_blank5 (p : Basis (Fin 5)) :
    (fun q : OriginalZ5 => ((wireBasisEquiv originalOrder5).symm p) (.inr (.inr q))) = numericBlank5 p := by
  funext q
  fin_cases q <;> rfl

theorem numeric_blank5_zero (p : Basis (Fin 5)) :
    numericBlank5 p = zeroWord OriginalZ5 ↔ p 2=0 ∧ p 3=0 ∧ p 4=0 := by
  constructor
  · intro h
    exact ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
  · intro h
    funext q
    fin_cases q
    · exact h.1
    · exact h.2.1
    · exact h.2.2

theorem singleWord5_flag (q : Qubit) (f : Fin 1 → Bool) :
    singleWord5 q = flagWord f ↔ q=(flagWord f) 0 := by
  constructor
  · intro h; exact congrFun h 0
  · intro h; funext i; fin_cases i; exact h

theorem numeric_classical_flags5 (p : Basis (Fin 5)) (d : OriginalD5 → Bool) (f : OriginalF5 → Bool) :
    (wireBasisEquiv originalOrder5).symm p = flagWord (classicalFlags (Z:=OriginalZ5) d f) ↔
      p 0=(flagWord d) 0 ∧ p 1=(flagWord f) 0 ∧ p 2=0 ∧ p 3=0 ∧ p 4=0 := by
  constructor
  · intro h
    exact ⟨congrFun h (.inl 0),congrFun h (.inr (.inl 0)),
      congrFun h (.inr (.inr 0)),congrFun h (.inr (.inr 1)),congrFun h (.inr (.inr 2))⟩
  · intro h
    funext q
    rcases q with d | f | z
    · fin_cases d; exact h.1
    · fin_cases f; exact h.2.1
    · fin_cases z
      · exact h.2.2.1
      · exact h.2.2.2.1
      · exact h.2.2.2.2

theorem numeric_rest_flags5 (p : Basis (Fin 5)) (f : OriginalF5 → Bool) :
    restPart ((wireBasisEquiv originalOrder5).symm p) = flagWord (formationFlags (Z:=OriginalZ5) f) ↔
      p 1=(flagWord f) 0 ∧ p 2=0 ∧ p 3=0 ∧ p 4=0 := by
  constructor
  · intro h
    exact ⟨congrFun h (.inl 0),congrFun h (.inr 0),congrFun h (.inr 1),congrFun h (.inr 2)⟩
  · intro h
    funext q
    rcases q with f | z
    · fin_cases f; exact h.1
    · fin_cases z
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2

theorem classical_input_original5 (d : OriginalD5 → Bool) (f : OriginalF5 → Bool) :
    zeroBlankInput5 (classicalDFInput5 d f) =
      (classicalScheduleInitial (Z:=OriginalZ5) d f).reindex (originalNumericChart5 (Fin 0)) := by
  apply density_ext
  ext ⟨p,e⟩ ⟨q,g⟩
  rw [zeroBlankInput5_entry]
  change (basisState (((flagWord d) 0,(flagWord f) 0),zeroWord (Fin 0))).matrix ((p 0,p 1),e) ((q 0,q 1),g) *
    (basisState (0,0,0) : Density ThreeBlanks).matrix (p 2,p 3,p 4) (q 2,q 3,q 4) =
    (basisState (flagWord (classicalFlags (Z:=OriginalZ5) d f))).matrix
      ((wireBasisEquiv originalOrder5).symm p) ((wireBasisEquiv originalOrder5).symm q) *
        (basisState (zeroWord (Fin 0))).matrix e g
  simp only [basisState,Density.pure,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply,Prod.mk.injEq,numeric_classical_flags5]
  split_ifs <;> simp_all [mul_comm,mul_left_comm,mul_assoc]

theorem quantum_input_original5 (f : OriginalF5 → Bool) :
    zeroBlankInput5 (quantumDFInput5 f) =
      (quantumScheduleInitial (D:=OriginalD5) (Z:=OriginalZ5) f).reindex (originalNumericChart5 OriginalD5) := by
  apply density_ext
  ext ⟨p,r⟩ ⟨q,s⟩
  rw [zeroBlankInput5_entry]
  change ((bellDensity (Basis OriginalD5)).matrix (singleWord5 (p 0),r) (singleWord5 (q 0),s) *
      (basisState (flagWord f)).matrix (singleWord5 (p 1)) (singleWord5 (q 1))) *
      (basisState (0,0,0) : Density ThreeBlanks).matrix (p 2,p 3,p 4) (q 2,q 3,q 4) =
    (quantumScheduleInitial (D:=OriginalD5) (Z:=OriginalZ5) f).matrix
      (((wireBasisEquiv originalOrder5).symm p),r) (((wireBasisEquiv originalOrder5).symm q),s)
  rw [quantum_initial_kernel,numeric_diary5,numeric_diary5]
  simp only [basisState,Density.pure,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply,Prod.mk.injEq,singleWord5_flag,numeric_rest_flags5]
  split_ifs <;> simp_all [mul_comm,mul_left_comm,mul_assoc]


theorem classical_purified_initial_entry5 (d : OriginalD5 → Bool)
    (p q : Basis OriginalP5) (e f : Basis OriginalF5) :
    (classicalFormationPurified (F:=OriginalF5) (Z:=OriginalZ5) d).matrix (p,e) (q,f) =
      (basisState (flagWord d,zeroWord OriginalZ5)).matrix
        (diaryPart p,fun z => p (.inr (.inr z))) (diaryPart q,fun z => q (.inr (.inr z))) *
      (bellDensity (Basis OriginalF5)).matrix
        ((fun x => p (.inr (.inl x))),e) ((fun x => q (.inr (.inl x))),f) := rfl

theorem coherent_initial_entry5 (p q : Basis OriginalP5) (e f : Basis (OriginalD5 ⊕ OriginalF5)) :
    (coherentInitial (D:=OriginalD5) (F:=OriginalF5) (Z:=OriginalZ5)).matrix (p,e) (q,f) =
      ((bellDensity (Basis OriginalD5)).matrix
        (diaryPart p,fun d => e (.inl d)) (diaryPart q,fun d => f (.inl d)) *
        (basisState (zeroWord OriginalZ5)).matrix
          (fun z => p (.inr (.inr z))) (fun z => q (.inr (.inr z)))) *
      (bellDensity (Basis OriginalF5)).matrix
        ((fun x => p (.inr (.inl x))),fun x => e (.inr x))
        ((fun x => q (.inr (.inl x))),fun x => f (.inr x)) := rfl

theorem classical_purified_input_original5 (d : OriginalD5 → Bool) :
    zeroBlankInput5 (classicalPurifiedDFInput5 d) =
      (classicalFormationPurified (F:=OriginalF5) (Z:=OriginalZ5) d).reindex
        (originalNumericChart5 OriginalF5) := by
  apply density_ext
  ext ⟨p,e⟩ ⟨q,f⟩
  rw [zeroBlankInput5_entry]
  change ((basisState (flagWord d)).matrix (singleWord5 (p 0)) (singleWord5 (q 0)) *
      (bellDensity (Basis OriginalF5)).matrix (singleWord5 (p 1),e) (singleWord5 (q 1),f)) *
      (basisState (0,0,0) : Density ThreeBlanks).matrix (p 2,p 3,p 4) (q 2,q 3,q 4) =
    (classicalFormationPurified (F:=OriginalF5) (Z:=OriginalZ5) d).matrix
      ((wireBasisEquiv originalOrder5).symm p,e) ((wireBasisEquiv originalOrder5).symm q,f)
  rw [classical_purified_initial_entry5,numeric_diary5,numeric_diary5,
    numeric_formation5,numeric_formation5,numeric_blank5,numeric_blank5]
  simp only [basisState,Density.pure,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply,Prod.mk.injEq,singleWord5_flag,numeric_blank5_zero]
  split_ifs <;> simp_all [mul_comm,mul_left_comm,mul_assoc]

theorem coherent_input_original5 :
    zeroBlankInput5 coherentDFInput5 =
      (coherentInitial (D:=OriginalD5) (F:=OriginalF5) (Z:=OriginalZ5)).reindex
        (originalNumericChart5 (OriginalD5 ⊕ OriginalF5)) := by
  apply density_ext
  ext ⟨p,e⟩ ⟨q,f⟩
  rw [zeroBlankInput5_entry]
  change ((bellDensity (Basis OriginalD5)).matrix
      (singleWord5 (p 0),fun d => e (.inl d)) (singleWord5 (q 0),fun d => f (.inl d)) *
      (bellDensity (Basis OriginalF5)).matrix
      (singleWord5 (p 1),fun x => e (.inr x)) (singleWord5 (q 1),fun x => f (.inr x))) *
      (basisState (0,0,0) : Density ThreeBlanks).matrix (p 2,p 3,p 4) (q 2,q 3,q 4) =
    (coherentInitial (D:=OriginalD5) (F:=OriginalF5) (Z:=OriginalZ5)).matrix
      ((wireBasisEquiv originalOrder5).symm p,e) ((wireBasisEquiv originalOrder5).symm q,f)
  rw [coherent_initial_entry5,numeric_diary5,numeric_diary5,
    numeric_formation5,numeric_formation5,numeric_blank5,numeric_blank5]
  simp only [basisState,Density.pure,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply,Prod.mk.injEq,numeric_blank5_zero]
  split_ifs <;> simp_all [mul_comm,mul_left_comm,mul_assoc]

/-- All four endpoints are FULL original source returns, with actual Ref/E_F. -/
theorem original_classical_frontier5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (d : OriginalD5 → Bool) (f : OriginalF5 → Bool) :
    frontierDensity5 w0 wL wR wT t (classicalDFInput5 d f) =
      ((originalNetworkSchedule5 w0 wL wR wT).state (classicalScheduleInitial (Z:=OriginalZ5) d f) t).reindex
        (originalNumericChart5 (Fin 0)) := by
  rw [frontier_density_original_state5,classical_input_original5]
  exact (pull_state originalOrder5 (networkSchedule5 w0 wL wR wT) _ t).symm

theorem original_quantum_frontier5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (f : OriginalF5 → Bool) :
    frontierDensity5 w0 wL wR wT t (quantumDFInput5 f) =
      ((originalNetworkSchedule5 w0 wL wR wT).state (quantumScheduleInitial (D:=OriginalD5) (Z:=OriginalZ5) f) t).reindex
        (originalNumericChart5 OriginalD5) := by
  rw [frontier_density_original_state5,quantum_input_original5]
  exact (pull_state originalOrder5 (networkSchedule5 w0 wL wR wT) _ t).symm

theorem original_classical_purified_frontier5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (d : OriginalD5 → Bool) :
    frontierDensity5 w0 wL wR wT t (classicalPurifiedDFInput5 d) =
      ((originalNetworkSchedule5 w0 wL wR wT).state
        (classicalFormationPurified (F:=OriginalF5) (Z:=OriginalZ5) d) t).reindex
        (originalNumericChart5 OriginalF5) := by
  rw [frontier_density_original_state5,classical_purified_input_original5]
  exact (pull_state originalOrder5 (networkSchedule5 w0 wL wR wT) _ t).symm

theorem original_coherent_frontier5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ) :
    frontierDensity5 w0 wL wR wT t coherentDFInput5 =
      ((originalNetworkSchedule5 w0 wL wR wT).state
        (coherentInitial (D:=OriginalD5) (F:=OriginalF5) (Z:=OriginalZ5)) t).reindex
        (originalNumericChart5 (OriginalD5 ⊕ OriginalF5)) := by
  rw [frontier_density_original_state5,coherent_input_original5]
  exact (pull_state originalOrder5 (networkSchedule5 w0 wL wR wT) _ t).symm

#print axioms originalOrder5_roles
#print axioms classical_input_original5
#print axioms quantum_input_original5
#print axioms classical_purified_input_original5
#print axioms coherent_input_original5
#print axioms original_classical_frontier5
#print axioms original_quantum_frontier5
#print axioms original_classical_purified_frontier5
#print axioms original_coherent_frontier5
end SixBirdsBH.Evaporation.GeometricFrontier
