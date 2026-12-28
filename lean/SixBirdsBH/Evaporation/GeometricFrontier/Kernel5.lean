import SixBirdsBH.Evaporation.GeometricFrontier.Kernel4
import SixBirdsBH.Evaporation.GeometricFrontier.Contraction5
import SixBirdsBH.Evaporation.GeometricFrontier.Schedule5

noncomputable section
open scoped BigOperators Matrix Kronecker
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation

private def oneFinBasis : Basis (Fin 1) ≃ Qubit where
  toFun p := p 0
  invFun q := fun _ => q
  left_inv p := by funext q; fin_cases q; rfl
  right_inv _ := rfl

def fiveBasisChart : Basis (Fin 5) ≃ FiveSpace where
  toFun p := ((p 0,p 1,p 2,p 3),p 4)
  invFun p := ![p.1.1,p.1.2.1,p.1.2.2.1,p.1.2.2.2,p.2]
  left_inv p := by funext q; fin_cases q <;> rfl
  right_inv _ := rfl

private theorem lift_word5_factor (w : List (CliffordGate (Fin 4))) :
    w.map (CliffordGate.map fourToFive) =
      (w.map (CliffordGate.map (Function.Embedding.inl : Fin 4 ↪ Fin 4 ⊕ Fin 1))).map
        (CliffordGate.map (finSumFinEquiv : Fin 4 ⊕ Fin 1 ≃ Fin 5).toEmbedding) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro g _
  cases g <;> rfl

private theorem fiveBasis_diagram :
    fiveBasisChart = (wireBasisEquiv (finSumFinEquiv : Fin 4 ⊕ Fin 1 ≃ Fin 5)).symm.trans
      ((sumBasisEquiv _ _).trans (Equiv.prodCongr fourBasisChart oneFinBasis)) := by
  apply Equiv.ext
  intro p
  rfl

theorem lift_word5_operator (w : List (CliffordGate (Fin 4))) :
    relocate fiveBasisChart (cliffordCircuitMatrix (w.map (CliffordGate.map fourToFive))) =
      relocate fourBasisChart (cliffordCircuitMatrix w) ⊗ₖ (1 : CMatrix Qubit Qubit) := by
  rw [lift_word5_factor,cliffordWord_map_equiv,cliffordWord_map_inl,fiveBasis_diagram]
  rw [← relocate_trans,relocate_symm,← relocate_trans]
  rw [show relocate (sumBasisEquiv (Fin 4) (Fin 1))
      (tensorOnSum (cliffordCircuitMatrix w) (1 : CMatrix (Basis (Fin 1)) _)) =
      cliffordCircuitMatrix w ⊗ₖ (1 : CMatrix (Basis (Fin 1)) _) by exact relocate_inverse _ _]
  ext ⟨b,z⟩ ⟨a,v⟩
  simp [relocate,Matrix.kronecker_apply,Matrix.one_apply]

theorem deep_word_operator5 (w : List (CliffordGate Bool)) :
    relocate fiveBasisChart (cliffordCircuitMatrix (pairWord (3 : Fin 5) 4 (by decide) w)) =
      deepOperator5 (localPairMatrix w) := by
  ext b a
  change cliffordCircuitMatrix _ (fiveBasisChart.symm b) (fiveBasisChart.symm a) = _
  rw [mapped_pair_word_entry]
  have he : (fun q : PairOutside (3 : Fin 5) 4 => fiveBasisChart.symm b q.val) =
      (fun q => fiveBasisChart.symm a q.val) ↔
        (b.1.1,b.1.2.1,b.1.2.2.1) = (a.1.1,a.1.2.1,a.1.2.2.1) := by
    constructor
    · intro h
      exact Prod.ext (congrFun h ⟨0,by decide⟩)
        (Prod.ext (congrFun h ⟨1,by decide⟩) (congrFun h ⟨2,by decide⟩))
    · intro h
      funext ⟨q,hq⟩
      fin_cases q
      · simpa only [fiveBasisChart] using (congrArg (fun p : Qubit × Qubit × Qubit => p.1) h)
      · simpa only [fiveBasisChart] using (congrArg (fun p : Qubit × Qubit × Qubit => p.2.1) h)
      · simpa only [fiveBasisChart] using (congrArg (fun p : Qubit × Qubit × Qubit => p.2.2) h)
      · exact False.elim (hq.1 rfl)
      · exact False.elim (hq.2 rfl)
  simp only [he]
  have hx : pairBits (3 : Fin 5) 4 (fiveBasisChart.symm b) = twoBasisEquiv.symm (b.1.2.2.2,b.2) := by
    funext q; cases q <;> rfl
  have hy : pairBits (3 : Fin 5) 4 (fiveBasisChart.symm a) = twoBasisEquiv.symm (a.1.2.2.2,a.2) := by
    funext q; cases q <;> rfl
  rw [hx,hy]
  simp [deepOperator5,localPairMatrix,relocate]

/-- A partial graph frontier before the deep vertex; the reserved blank is retained. -/
def frontierProduct5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ) : CMatrix FiveSpace PairSpace :=
  if t≤3 then appendFifth (frontierProduct4 w0 wL wR t)
    else deepKernel5 (localPairMatrix wT)
      (boundaryKernel4 (localPairMatrix w0) (localPairMatrix wL) (localPairMatrix wR))

def zeroBlankInclusion5 : CMatrix (Basis (Fin 5)) PairSpace :=
  (appendFifth zeroBlank4).submatrix fiveBasisChart id

def frontierKernel5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ) : CMatrix (Basis (Fin 5)) PairSpace :=
  (frontierProduct5 w0 wL wR wT t).submatrix fiveBasisChart id

theorem frontier_product_compiled5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ) :
    relocate fiveBasisChart (cliffordCircuitMatrix ((networkSchedule5 w0 wL wR wT).compiled t)) *
      appendFifth zeroBlank4 = frontierProduct5 w0 wL wR wT t := by
  rw [compiled5]
  unfold prefixWord5 frontierProduct5
  split
  · rw [lift_word5_operator,lift_four_append5]
    have h := frontier_product_compiled4 w0 wL wR t
    rw [compiled4] at h
    rw [h]
  · rw [cliffordCircuit_append,relocate_mul,deep_word_operator5,lift_word5_operator]
    rw [Matrix.mul_assoc,lift_four_append5]
    have h := frontier_product_compiled4 w0 wL wR 3
    simp only [compiled4,prefixWord4,frontierProduct4,show ¬(3 : ℕ)=0 by decide,
      show ¬(3 : ℕ)≤2 by decide,if_false] at h
    rw [h,deep_contract5]

/-- Symbolic all-word physical operator theorem; no test member is instantiated. -/
theorem frontier_kernel_compiled5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ) :
    frontierKernel5 w0 wL wR wT t =
      cliffordCircuitMatrix ((networkSchedule5 w0 wL wR wT).compiled t) * zeroBlankInclusion5 := by
  have h := congrArg (fun M : CMatrix FiveSpace PairSpace => M.submatrix fiveBasisChart id)
    (frontier_product_compiled5 w0 wL wR wT t)
  have hm := Matrix.submatrix_mul_equiv
    (relocate fiveBasisChart (cliffordCircuitMatrix ((networkSchedule5 w0 wL wR wT).compiled t)))
    (appendFifth zeroBlank4) fiveBasisChart fiveBasisChart id
  dsimp only at h
  rw [← hm] at h
  simpa [frontierKernel5,zeroBlankInclusion5,relocate,Matrix.submatrix_submatrix,Function.comp_def] using h.symm

theorem zeroBlankInclusion5_isometry : IsEncoding zeroBlankInclusion5 := by
  unfold IsEncoding zeroBlankInclusion5
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  simpa using appendFifth_zero_isometry

#print axioms lift_word5_operator
#print axioms deep_word_operator5
#print axioms frontier_product_compiled5
#print axioms frontier_kernel_compiled5
#print axioms zeroBlankInclusion5_isometry
end SixBirdsBH.Evaporation.GeometricFrontier
