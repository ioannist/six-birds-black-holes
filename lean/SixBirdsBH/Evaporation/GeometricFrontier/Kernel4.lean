import SixBirdsBH.Evaporation.GeometricFrontier.Contraction4
import SixBirdsBH.Evaporation.GeometricFrontier.Schedule4

noncomputable section
open scoped BigOperators Matrix Kronecker
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation

def fourBasisChart : Basis (Fin 4) ≃ FourSpace where
  toFun b := (b 0,b 1,b 2,b 3)
  invFun b := ![b.1,b.2.1,b.2.2.1,b.2.2.2]
  left_inv b := by funext q; fin_cases q <;> rfl
  right_inv _ := rfl

def localPairMatrix (w : List (CliffordGate Bool)) : CMatrix PairSpace PairSpace :=
  relocate twoBasisEquiv (cliffordCircuitMatrix w)

theorem root_word_operator4 (w : List (CliffordGate Bool)) :
    relocate fourBasisChart (cliffordCircuitMatrix (pairWord (0 : Fin 4) 2 (by decide) w)) =
      rootOperator4 (localPairMatrix w) := by
  ext b a
  change cliffordCircuitMatrix _ (fourBasisChart.symm b) (fourBasisChart.symm a) = _
  rw [mapped_pair_word_entry]
  have he : (fun q : PairOutside (0 : Fin 4) 2 => fourBasisChart.symm b q.val) =
      (fun q => fourBasisChart.symm a q.val) ↔ (b.2.1,b.2.2.2) = (a.2.1,a.2.2.2) := by
    constructor
    · intro h
      exact Prod.ext (congrFun h ⟨1,by decide⟩) (congrFun h ⟨3,by decide⟩)
    · intro h
      funext ⟨q,hq⟩
      fin_cases q
      · exact False.elim (hq.1 rfl)
      · simpa only [fourBasisChart] using (congrArg (fun p : PairSpace => p.1) h)
      · exact False.elim (hq.2 rfl)
      · simpa only [fourBasisChart] using (congrArg (fun p : PairSpace => p.2) h)
  simp only [he]
  have hx : pairBits (0 : Fin 4) 2 (fourBasisChart.symm b) = twoBasisEquiv.symm (b.1,b.2.2.1) := by
    funext q; cases q <;> rfl
  have hy : pairBits (0 : Fin 4) 2 (fourBasisChart.symm a) = twoBasisEquiv.symm (a.1,a.2.2.1) := by
    funext q; cases q <;> rfl
  rw [hx,hy]
  simp [rootOperator4,localPairMatrix,relocate]

theorem left_word_operator4 (w : List (CliffordGate Bool)) :
    relocate fourBasisChart (cliffordCircuitMatrix (pairWord (0 : Fin 4) 1 (by decide) w)) =
      leftOperator4 (localPairMatrix w) := by
  ext b a
  change cliffordCircuitMatrix _ (fourBasisChart.symm b) (fourBasisChart.symm a) = _
  rw [mapped_pair_word_entry]
  have he : (fun q : PairOutside (0 : Fin 4) 1 => fourBasisChart.symm b q.val) =
      (fun q => fourBasisChart.symm a q.val) ↔ (b.2.2.1,b.2.2.2) = (a.2.2.1,a.2.2.2) := by
    constructor
    · intro h
      exact Prod.ext (congrFun h ⟨2,by decide⟩) (congrFun h ⟨3,by decide⟩)
    · intro h
      funext ⟨q,hq⟩
      fin_cases q
      · exact False.elim (hq.1 rfl)
      · exact False.elim (hq.2 rfl)
      · simpa only [fourBasisChart] using (congrArg (fun p : PairSpace => p.1) h)
      · simpa only [fourBasisChart] using (congrArg (fun p : PairSpace => p.2) h)
  simp only [he]
  have hx : pairBits (0 : Fin 4) 1 (fourBasisChart.symm b) = twoBasisEquiv.symm (b.1,b.2.1) := by
    funext q; cases q <;> rfl
  have hy : pairBits (0 : Fin 4) 1 (fourBasisChart.symm a) = twoBasisEquiv.symm (a.1,a.2.1) := by
    funext q; cases q <;> rfl
  rw [hx,hy]
  simp [leftOperator4,localPairMatrix,relocate]

theorem right_word_operator4 (w : List (CliffordGate Bool)) :
    relocate fourBasisChart (cliffordCircuitMatrix (pairWord (2 : Fin 4) 3 (by decide) w)) =
      rightOperator4 (localPairMatrix w) := by
  ext b a
  change cliffordCircuitMatrix _ (fourBasisChart.symm b) (fourBasisChart.symm a) = _
  rw [mapped_pair_word_entry]
  have he : (fun q : PairOutside (2 : Fin 4) 3 => fourBasisChart.symm b q.val) =
      (fun q => fourBasisChart.symm a q.val) ↔ (b.1,b.2.1) = (a.1,a.2.1) := by
    constructor
    · intro h
      exact Prod.ext (congrFun h ⟨0,by decide⟩) (congrFun h ⟨1,by decide⟩)
    · intro h
      funext ⟨q,hq⟩
      fin_cases q
      · simpa only [fourBasisChart] using (congrArg (fun p : PairSpace => p.1) h)
      · simpa only [fourBasisChart] using (congrArg (fun p : PairSpace => p.2) h)
      · exact False.elim (hq.1 rfl)
      · exact False.elim (hq.2 rfl)
  simp only [he]
  have hx : pairBits (2 : Fin 4) 3 (fourBasisChart.symm b) = twoBasisEquiv.symm (b.2.2.1,b.2.2.2) := by
    funext q; cases q <;> rfl
  have hy : pairBits (2 : Fin 4) 3 (fourBasisChart.symm a) = twoBasisEquiv.symm (a.2.2.1,a.2.2.2) := by
    funext q; cases q <;> rfl
  rw [hx,hy]
  simp [rightOperator4,localPairMatrix,relocate]

/-- The graph definition, retaining the partial beta frontier before cut3. -/
def frontierProduct4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ) : CMatrix FourSpace PairSpace :=
  if t=0 then zeroBlank4 else if t≤2 then leftKernel4 (localPairMatrix w0) (localPairMatrix wL)
    else boundaryKernel4 (localPairMatrix w0) (localPairMatrix wL) (localPairMatrix wR)

def zeroBlankInclusion4 : CMatrix (Basis (Fin 4)) PairSpace :=
  zeroBlank4.submatrix fourBasisChart id

def frontierKernel4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ) : CMatrix (Basis (Fin 4)) PairSpace :=
  (frontierProduct4 w0 wL wR t).submatrix fourBasisChart id

theorem frontier_product_compiled4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ) :
    relocate fourBasisChart (cliffordCircuitMatrix ((networkSchedule4 w0 wL wR).compiled t)) * zeroBlank4 =
      frontierProduct4 w0 wL wR t := by
  rw [compiled4]
  unfold prefixWord4 frontierProduct4
  split
  · simp [cliffordCircuitMatrix,relocate_one]
  · split
    · simp only [rootLeftWord4,cliffordCircuit_append,relocate_mul,left_word_operator4,root_word_operator4]
      exact root_left_contract4 _ _
    · simp only [fullWord4,rootLeftWord4,cliffordCircuit_append,relocate_mul,right_word_operator4,
        left_word_operator4,root_word_operator4]
      simpa only [Matrix.mul_assoc] using
        full_contract4 (localPairMatrix w0) (localPairMatrix wL) (localPairMatrix wR)

/-- Actual physical operator identity, before any density or source specialization. -/
theorem frontier_kernel_compiled4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ) :
    frontierKernel4 w0 wL wR t =
      cliffordCircuitMatrix ((networkSchedule4 w0 wL wR).compiled t) * zeroBlankInclusion4 := by
  have h := congrArg (fun M : CMatrix FourSpace PairSpace => M.submatrix fourBasisChart id)
    (frontier_product_compiled4 w0 wL wR t)
  have hm := Matrix.submatrix_mul_equiv
    (relocate fourBasisChart (cliffordCircuitMatrix ((networkSchedule4 w0 wL wR).compiled t)))
    zeroBlank4 fourBasisChart fourBasisChart id
  dsimp only at h
  rw [← hm] at h
  simpa [frontierKernel4,zeroBlankInclusion4,relocate,Matrix.submatrix_submatrix,Function.comp_def] using h.symm

theorem zeroBlankInclusion4_isometry : IsEncoding zeroBlankInclusion4 := by
  unfold IsEncoding zeroBlankInclusion4
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  simpa using zeroBlank4_isometry

#print axioms root_word_operator4
#print axioms left_word_operator4
#print axioms right_word_operator4
#print axioms frontier_product_compiled4
#print axioms frontier_kernel_compiled4
#print axioms zeroBlankInclusion4_isometry
end SixBirdsBH.Evaporation.GeometricFrontier
