import SixBirdsBH.Closure.SourceIndependence.Rainbow

/-! Common-domain n5 original source. Physical wires are original D0,
B1/B2,A3/A4; Ref5 is inaccessible. Source and charts are literal native
words and named-wire bijections; entropy paths are derived via original APIs. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Closure.SourceIndependence.RainbowFive
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Access
open SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.CanonicalPreparation
open SixBirdsBH.Evaporation.OriginalCircuitReturn
set_option maxHeartbeats 4000000
attribute [local instance] Classical.propDecidable

def D : Fin 5 := 0
def B1 : Fin 5 := 1
def B2 : Fin 5 := 2
def A1 : Fin 5 := 3
def A2 : Fin 5 := 4
def order : Fin 5 ≃ Fin 5 where
  toFun q := ![2,0,1,3,4] q
  invFun q := ![1,2,0,3,4] q
  left_inv q := by fin_cases q <;> rfl
  right_inv q := by fin_cases q <;> rfl

def word : List (CliffordGate (Fin 5)) :=
  [.single .h B1, .cx B1 A1 (by decide),
   .single .h B2, .cx B2 A2 (by decide), .single .h D]
def schedule : LegalSchedule order := firstSchedule order word
def classicalInput (d : Fin 2) :=
  OriginalCircuitReturn.classicalInput 5 1 0 (by decide) d.val 0
def quantumInput := OriginalCircuitReturn.quantumInput 5 1 0 (by decide) 0

theorem common_design_domain : 4≤5 := by decide
theorem classical_production_valid (d : Fin 2) :
    ProductionValid 5 1 0 d.val 0 false false := by
  have hd := d.isLt
  norm_num [ProductionValid]
theorem quantum_production_valid : ProductionValid 5 1 0 0 0 true false := by
  norm_num [ProductionValid]
theorem actual_wire_order :
    order B1=0 ∧ order B2=1 ∧ order D=2 ∧ order A1=3 ∧ order A2=4 := by decide
theorem original_coordinates :
    (physicalChart 5 1 0 (by decide) (.inl (0 : Fin 1))).val=0 ∧
    (physicalChart 5 1 0 (by decide) (.inr (.inr (0 : Fin 4)))).val=1 ∧
    (physicalChart 5 1 0 (by decide) (.inr (.inr (1 : Fin 4)))).val=2 ∧
    (physicalChart 5 1 0 (by decide) (.inr (.inr (2 : Fin 4)))).val=3 ∧
    (physicalChart 5 1 0 (by decide) (.inr (.inr (3 : Fin 4)))).val=4 ∧
    (quantumChart 5 1 0 (by decide) (.inl (.inr (0 : Fin 1)))).val=5 := by decide

private theorem classical_rank (d : Fin 2) (t : Fin 6) :
    packedReadout (radiationMask order t.val)
      (numericClassical 5 1 0 (by decide)
        (fun q => d.val.testBit q.val) (fun q => (0:ℕ).testBit q.val) ++
        legalPrefix schedule t.val (le_refl 5)) = ![0,1,2,2,1,0] t := by
  fin_cases d <;> fin_cases t <;> decide
private theorem quantum_rank (t : Fin 6) :
    packedReadout (radiationMask order t.val)
      (numericQuantum 5 1 0 (by decide) (fun q => (0:ℕ).testBit q.val) ++
        legalPrefix schedule t.val (by decide : 5≤6)) = ![0,1,2,3,2,1] t := by
  fin_cases t <;> decide
theorem classical_entropy (d : Fin 2) (t : Fin 6) :
    schedule.entropy (classicalInput d) t.val = (![0,1,2,2,1,0] t : ℕ) := by
  unfold classicalInput
  rw [original_classical_entropy (classical_production_valid d)]
  exact_mod_cast classical_rank d t
theorem quantum_entropy (t : Fin 6) :
    schedule.entropy quantumInput t.val = (![0,1,2,3,2,1] t : ℕ) := by
  unfold quantumInput
  rw [original_quantum_entropy quantum_production_valid]
  exact_mod_cast quantum_rank t
theorem classical_tropical (d : Fin 2) (t : Fin 6) :
    schedule.entropy (classicalInput d) t.val = (min t.val (5-t.val) : ℕ) := by
  rw [classical_entropy]; fin_cases t <;> norm_num
theorem quantum_tropical (t : Fin 6) :
    schedule.entropy quantumInput t.val = (min t.val (5-t.val+1) : ℕ) := by
  rw [quantum_entropy]; fin_cases t <;> norm_num
theorem classical_Page_two (d : Fin 2) :
    schedule.entropy (classicalInput d) 2=2 ∧
    (∀ t : Fin 6, schedule.entropy (classicalInput d) t.val≤2) ∧
    ∀ t : Fin 6, t.val<2 → schedule.entropy (classicalInput d) t.val<2 := by
  constructor
  · simpa using classical_entropy d (2 : Fin 6)
  constructor
  · intro t; rw [classical_entropy]; fin_cases t <;> norm_num
  · intro t ht; rw [classical_entropy]; fin_cases t <;> norm_num at *
theorem quantum_Page_three :
    schedule.entropy quantumInput 3=3 ∧
    ∀ t : Fin 6, t≠3 → schedule.entropy quantumInput t.val<3 := by
  constructor
  · simpa using quantum_entropy (3 : Fin 6)
  · intro t ht; rw [quantum_entropy]
    fin_cases t <;> first | exact (ht rfl).elim | norm_num

def classicalPath (d : Fin 2) (c : EvaporationClock 5) : EntropyGrid 5 :=
  entropyIndex 5 (schedule.entropy (classicalInput d) c.val)
def quantumPath (_ : Unit) (c : EvaporationClock 5) : EntropyGrid 5 :=
  entropyIndex 5 (schedule.entropy quantumInput c.val)
theorem classical_path_literal (d : Fin 2) (c : EvaporationClock 5) :
    (classicalPath d c).val=min c.val (5-c.val) := by
  unfold classicalPath
  rw [classical_tropical, entropyIndex_nat]
  exact min_le_of_right_le (Nat.sub_le _ _)
theorem quantum_path_literal (u : Unit) (c : EvaporationClock 5) :
    (quantumPath u c).val=min c.val (5-c.val+1) := by
  unfold quantumPath
  rw [quantum_tropical, entropyIndex_nat]
  exact (Nat.min_le_left _ _).trans (Nat.le_of_lt_succ c.isLt)
theorem classical_island (μ : FiniteLaw (Fin 2)) :
    ∀ c : EvaporationClock 5, c.val<5 →
      SixBirdsBH.Information.misspecification (μ.atClock c) (pathObservation classicalPath)
        (fun h => FiniteLaw.point (pathObservation classicalPath (scheduleMicroNext h)))
          (islandKernel 0)=0 := by
  apply (path_island_all_zero_iff μ classicalPath 0 ?_).mpr
  · intro d _ c; simpa using classical_path_literal d c
  · intro d _; apply Fin.ext
    simpa using classical_path_literal d (0 : EvaporationClock 5)
theorem quantum_island (μ : FiniteLaw Unit) :
    ∀ c : EvaporationClock 5, c.val<5 →
      SixBirdsBH.Information.misspecification (μ.atClock c) (pathObservation quantumPath)
        (fun h => FiniteLaw.point (pathObservation quantumPath (scheduleMicroNext h)))
          (islandKernel 1)=0 := by
  apply (path_island_all_zero_iff μ quantumPath 1 ?_).mpr
  · intro u _ c; exact quantum_path_literal u c
  · intro u _; apply Fin.ext
    simpa using quantum_path_literal u (0 : EvaporationClock 5)

/-- Left original n3 wires are D0,B1,A3; right Bell wires are B2,A4. -/
def wireSplit : Fin 5 ≃ (Fin 3 ⊕ Bool) where
  toFun q := ![.inl 0,.inl 1,.inr false,.inl 2,.inr true] q
  invFun := Sum.elim ![0,1,3] (fun b => if b then 4 else 2)
  left_inv q := by fin_cases q <;> rfl
  right_inv q := by rcases q with q | q; fin_cases q <;> rfl; cases q <;> rfl
def splitBasis : Basis (Fin 5) ≃ (Basis (Fin 3) × Basis Bool) :=
  (wireBasisEquiv wireSplit).trans (sumBasisEquiv _ _)
private theorem splitBasis_symm (a : Basis (Fin 3)) (b : Basis Bool) :
    splitBasis.symm (a,b)=![a 0,a 1,b false,a 2,b true] := by
  funext q
  fin_cases q <;> rfl
private def leftBell : List (CliffordGate (Fin 3)) :=
  [.single .h 1,.cx 1 2 (by decide)]
private def diaryH : List (CliffordGate (Fin 3)) := [.single .h 0]
private def typedWord : List (CliffordGate (Fin 3 ⊕ Bool)) :=
  leftBell.map (CliffordGate.map Function.Embedding.inl) ++
    bellWord.map (CliffordGate.map Function.Embedding.inr) ++
    diaryH.map (CliffordGate.map Function.Embedding.inl)
private theorem word_typed : word=typedWord.map (CliffordGate.map wireSplit.symm.toEmbedding) := rfl
private theorem typed_matrix : cliffordCircuitMatrix typedWord =
    tensorOnSum (cliffordCircuitMatrix Rainbow.word) (cliffordCircuitMatrix bellWord) := by
  rw [typedWord, cliffordCircuit_append, cliffordCircuit_append,
    cliffordWord_map_inl, cliffordWord_map_inr, cliffordWord_map_inl,
    ← tensorOnSum_mul, ← tensorOnSum_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]
  rw [← cliffordCircuit_append]
  rfl

/-- Actual full n5 operator factorization along the specified physical wires. -/
theorem source_matrix : relocate splitBasis (cliffordCircuitMatrix word) =
    cliffordCircuitMatrix Rainbow.word ⊗ₖ cliffordCircuitMatrix bellWord := by
  rw [word_typed, cliffordWord_map_equiv, relocate_trans]
  have hc : (wireBasisEquiv wireSplit.symm).trans splitBasis=sumBasisEquiv (Fin 3) Bool := by
    apply Equiv.ext
    intro a
    apply Prod.ext
    · funext q; fin_cases q <;> rfl
    · funext q; cases q <;> rfl
  rw [hc, typed_matrix]
  exact relocate_inverse _ _

private def numericSplit : Fin 6 ≃ (Fin 4 ⊕ Bool) where
  toFun q := ![.inl 0,.inl 1,.inr false,.inl 2,.inr true,.inl 3] q
  invFun := Sum.elim ![0,1,3,5] (fun b => if b then 4 else 2)
  left_inv q := by fin_cases q <;> rfl
  right_inv q := by rcases q with q | q; fin_cases q <;> rfl; cases q <;> rfl
private theorem quantum_numeric_split :
    (originalQuantum 5 1 0 (by decide) 0).reindex (wireBasisEquiv numericSplit) =
      wireTensor (originalQuantum 3 1 0 (by decide) 0) (basisState (zeroWord Bool)) := by
  have h5 : circuitZeroDensity (numericQuantum 5 1 0 (by decide)
      (fun q => (0:ℕ).testBit q.val))=originalQuantum 5 1 0 (by decide) 0 :=
    numericQuantum_density _ _ _ _ _
  rw [← h5, ← circuitZeroDensity_map]
  have hw : (numericQuantum 5 1 0 (by decide) (fun q => (0:ℕ).testBit q.val)).map
      (CliffordGate.map numericSplit.toEmbedding) =
      (numericQuantum 3 1 0 (by decide) (fun q => (0:ℕ).testBit q.val)).map
        (CliffordGate.map (Function.Embedding.inl : Fin 4 ↪ Fin 4 ⊕ Bool)) ++
          ([] : List (CliffordGate Bool)).map (CliffordGate.map Function.Embedding.inr) := rfl
  rw [hw, circuitZeroDensity_tensor, numericQuantum_density]
  have hz : circuitZeroDensity ([] : List (CliffordGate Bool))=basisState (zeroWord Bool) := by
    unfold circuitZeroDensity
    exact density_encode_identity _ _
  rw [hz]
  rfl

/-- Full original Ref is kept alongside D0/B1/A3, not put in the extra Bell. -/
def globalChart : (Basis (Fin 5) × Basis (Fin 1)) ≃
    ((Basis (Fin 3) × Basis (Fin 1)) × Basis Bool) where
  toFun p := (((fun q => p.1 (![0,1,3] q)),p.2),fun b => p.1 (if b then 4 else 2))
  invFun p := (![p.1.1 0,p.1.1 1,p.2 false,p.1.1 2,p.2 true],p.1.2)
  left_inv p := by
    apply Prod.ext
    · funext q; fin_cases q <;> rfl
    · rfl
  right_inv p := by
    apply Prod.ext
    · apply Prod.ext
      · funext q; fin_cases q <;> rfl
      · rfl
    · funext q; cases q <;> rfl
private def inputChart3 : Basis (Fin 4) ≃ (Basis (Fin 3) × Basis (Fin 1)) :=
  (wireBasisEquiv (physicalEnvironmentChart 3 1 4 rfl)).symm.trans
    (sumBasisEquiv _ _)

private theorem quantum_initial_split : quantumInput.reindex globalChart =
    Rainbow.quantumInput.tensor (basisState (zeroWord Bool)) := by
  unfold quantumInput OriginalCircuitReturn.quantumInput productSource
  rw [density_reindex_trans, density_reindex_trans]
  have hc : (wireBasisEquiv (physicalEnvironmentChart 5 1 6 rfl)).symm.trans
      ((sumBasisEquiv (Fin 5) (Fin 1)).trans globalChart) =
      (wireBasisEquiv numericSplit).trans ((sumBasisEquiv (Fin 4) Bool).trans
        (Equiv.prodCongr inputChart3 (Equiv.refl _))) := by
    apply Equiv.ext
    intro a
    apply Prod.ext
    · apply Prod.ext
      · funext q; fin_cases q <;> rfl
      · funext q; fin_cases q <;> rfl
    · funext q; cases q <;> rfl
  rw [hc, ← density_reindex_trans, quantum_numeric_split]
  rw [wireTensor, density_reindex_trans]
  have he : (sumBasisEquiv (Fin 4) Bool).symm.trans
      ((sumBasisEquiv (Fin 4) Bool).trans (Equiv.prodCongr inputChart3 (Equiv.refl _))) =
        Equiv.prodCongr inputChart3 (Equiv.refl _) := by
    apply Equiv.ext; intro a; rfl
  rw [he, tensor_reindex_pair]
  rfl

private theorem global_matrix :
    relocate globalChart (cliffordCircuitMatrix word ⊗ₖ (1 : CMatrix (Basis (Fin 1)) _)) =
      (cliffordCircuitMatrix Rainbow.word ⊗ₖ (1 : CMatrix (Basis (Fin 1)) _)) ⊗ₖ
        cliffordCircuitMatrix bellWord := by
  ext ⟨⟨a,e⟩,b⟩ ⟨⟨c,f⟩,d⟩
  have hh := congrArg (fun M : CMatrix (Basis (Fin 3) × Basis Bool) _ => M (a,b) (c,d))
    source_matrix
  simp only [relocate, Matrix.submatrix_apply, splitBasis_symm, Matrix.kronecker_apply] at hh
  change cliffordCircuitMatrix word ![a 0,a 1,b false,a 2,b true]
      ![c 0,c 1,d false,c 2,d true] * (1 : CMatrix (Basis (Fin 1)) _) e f =
      (cliffordCircuitMatrix Rainbow.word a c * (1 : CMatrix (Basis (Fin 1)) _) e f) *
        cliffordCircuitMatrix bellWord b d
  rw [hh]
  ring

/-- Exact original-source/state return to n3 tensor an independently prepared pair. -/
theorem quantum_state_split (t : ℕ) (ht : 1≤t) :
    (schedule.state quantumInput t).reindex globalChart =
      (Rainbow.schedule.state Rainbow.quantumInput 1).tensor (circuitZeroDensity bellWord) := by
  have hm : schedule.cumulative t=cliffordCircuitMatrix word := by
    rw [← LegalSchedule.compiled_matrix]
    exact congrArg cliffordCircuitMatrix
      (first_schedule_compiled_positive order word (by decide) t ht)
  have h3 : Rainbow.schedule.cumulative 1=cliffordCircuitMatrix Rainbow.word := by
    rw [← LegalSchedule.compiled_matrix]
    exact congrArg cliffordCircuitMatrix
      (first_schedule_compiled_positive Rainbow.order Rainbow.word (by decide) 1 (by decide))
  unfold LegalSchedule.state
  rw [density_reindex_encode, quantum_initial_split]
  apply density_ext
  simp only [Density.encode, Density.tensor, circuitZeroDensity]
  rw [hm, global_matrix, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h3]

def wholeChart := globalChart.trans (Equiv.prodCongr Rainbow.wholeChart twoBasisEquiv)
def quantumWhole (t : ℕ) := (schedule.state quantumInput t).reindex wholeChart

theorem quantum_whole (t : ℕ) (ht : 1≤t) : quantumWhole t =
    ((oneEncodedBell [.h]).tensor (bellDensity Qubit)).tensor (bellDensity Qubit) := by
  unfold quantumWhole wholeChart
  rw [← density_reindex_trans, quantum_state_split t ht, tensor_reindex_pair]
  change (Rainbow.quantumWhole 1).tensor
    ((circuitZeroDensity bellWord).reindex twoBasisEquiv)=_
  rw [Rainbow.quantum_whole 1 (by omega), bell_pair_circuit_return]

/-- This first named pair is physical B1/A3; Ref5,D0 and B2/A4 are traced. -/
def namedAB : Density (Qubit × Qubit) :=
  (((quantumWhole 1).marginalRight).reindex (Equiv.prodComm _ _)).marginalRight
theorem named_AB_bell : namedAB=bellDensity Qubit := by
  rw [namedAB, quantum_whole 1 (by omega), density_tensor_marginal]
  apply density_ext
  ext i j
  change (∑ x, (oneEncodedBell [.h]).matrix x x * (bellDensity Qubit).matrix i j)=_
  rw [← Finset.sum_mul]
  change Matrix.trace (oneEncodedBell [.h]).matrix * _ = _
  rw [(oneEncodedBell [.h]).trace_one, one_mul]
theorem named_AB_overlap : bellOverlap namedAB=1 := by
  rw [named_AB_bell]
  norm_num [bellOverlap, Matrix.trace, Matrix.mul_apply, bell_density_entry,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Qubit]

/-- At cut3 original D0 is emitted; the two Bell pairs are spectators. -/
def emittedDiary := ((quantumWhole 3).marginalRight).marginalRight
theorem emitted_diary_return : emittedDiary=oneEncodedBell [.h] := by
  rw [emittedDiary, quantum_whole 3 (by omega), density_tensor_marginal,
    density_tensor_marginal]
theorem one_H_recovery_after_D : oneRun [.h] emittedDiary=bellDensity Qubit := by
  rw [emitted_diary_return]
  simpa only [oneInverseWord, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.map_singleton, OneGate.inverse] using one_inverse_recovery [.h]
theorem fixed_output_minimum_depth (depth : ℕ) : OneSuccessAtDepth emittedDiary depth ↔ 1≤depth := by
  rw [emitted_diary_return, ← oneTerminalSource_encoded]
  exact one_hadamard_minimum_depth depth

#print axioms common_design_domain
#print axioms classical_production_valid
#print axioms quantum_production_valid
#print axioms actual_wire_order
#print axioms original_coordinates
#print axioms classical_entropy
#print axioms quantum_entropy
#print axioms classical_tropical
#print axioms quantum_tropical
#print axioms classical_Page_two
#print axioms quantum_Page_three
#print axioms classical_path_literal
#print axioms quantum_path_literal
#print axioms classical_island
#print axioms quantum_island
#print axioms source_matrix
#print axioms quantum_state_split
#print axioms quantum_whole
#print axioms named_AB_bell
#print axioms named_AB_overlap
#print axioms emitted_diary_return
#print axioms one_H_recovery_after_D
#print axioms fixed_output_minimum_depth
end SixBirdsBH.Closure.SourceIndependence.RainbowFive
