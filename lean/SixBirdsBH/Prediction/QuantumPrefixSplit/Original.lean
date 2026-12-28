import SixBirdsBH.Prediction.QuantumPrefixSplit.GHZ

/-! P137 UNCOMPILED actual-original-source chart. The proof is by functorial
full-density identities; no scalar entropy recognition is supplied.
-/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Prediction.QuantumPrefixSplit
open SixBirdsQGGR SixBirdsBH.Evaporation
open SixBirdsBH.Evaporation.CanonicalPreparation

private def oneBasis : Basis (Fin 1) ≃ Qubit where
  toFun a := a 0
  invFun a := fun _ => a
  left_inv a := by funext q; fin_cases q; rfl
  right_inv _ := rfl

private def twoBlanks : Basis (Fin 0 ⊕ Fin 2) ≃ (Qubit × Qubit) where
  toFun a := (a (.inr 0),a (.inr 1))
  invFun a := Sum.elim Fin.elim0 ![a.1,a.2]
  left_inv a := by
    funext q
    rcases q with q | q
    · exact Fin.elim0 q
    · fin_cases q <;> rfl
  right_inv a := by rcases a with ⟨a,b⟩; rfl

private def diaryReferenceChart : Basis (Fin 1 ⊕ Fin 1) ≃ (Qubit × Qubit) :=
  (sumBasisEquiv _ _).trans (Equiv.prodCongr oneBasis oneBasis)

/-- Directly through the ORIGINAL tagged diary/Ref source constructors. -/
def originalHoleChart : Basis (Fin 4) ≃ FourSource :=
  (wireBasisEquiv (quantumChart 3 1 0 (by decide))).symm.trans
    ((sumBasisEquiv _ _).trans (Equiv.prodCongr diaryReferenceChart twoBlanks))

/-- The constructed source chart actually selects physical0, Ref3, physical1,2.
It is not inferred from symmetry of the Bell density. -/
theorem originalHoleChart_coordinates : originalHoleChart = holeActionChart := by
  apply Equiv.ext
  intro a
  rfl

private theorem tensor_reindex_prod {I J K L : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (ρ : Density I) (σ : Density J) (e : I ≃ K) (f : J ≃ L) :
    (ρ.tensor σ).reindex (Equiv.prodCongr e f) = (ρ.reindex e).tensor (σ.reindex f) := by
  apply density_ext
  rfl

private theorem bell_reindex {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] (e : I ≃ J) :
    (bellDensity I).reindex (Equiv.prodCongr e e) = bellDensity J := by
  apply density_ext
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [bellDensity,Density.reindex,Density.pure,Matrix.vecMulVec,bellKet,
    bellCoefficient,Fintype.card_congr e]

private theorem diaryReference_bell :
    (bellWireDensity (Fin 1)).reindex diaryReferenceChart = bellDensity Qubit := by
  unfold bellWireDensity diaryReferenceChart
  rw [density_reindex_trans]
  have he : (sumBasisEquiv (Fin 1) (Fin 1)).symm.trans
      ((sumBasisEquiv (Fin 1) (Fin 1)).trans (Equiv.prodCongr oneBasis oneBasis)) =
      Equiv.prodCongr oneBasis oneBasis := by
    apply Equiv.ext
    intro a
    simp
  rw [he]
  exact bell_reindex oneBasis

/-- FULL actual initial density, not a supplied Bell-preparation theorem.
Physical diary0 is the FIRST diary summand; inaccessible Ref3 is the second. -/
theorem original_source_chart :
    (originalQuantum 3 1 0 (by decide) 0).reindex holeActionChart = sourceBeforeCopy := by
  rw [← originalHoleChart_coordinates]
  unfold originalQuantum quantumConditioned originalHoleChart
  rw [density_reindex_trans]
  have hc : (wireBasisEquiv (quantumChart 3 1 0 (by decide))).trans
      ((wireBasisEquiv (quantumChart 3 1 0 (by decide))).symm.trans
        ((sumBasisEquiv _ _).trans (Equiv.prodCongr diaryReferenceChart twoBlanks))) =
      (sumBasisEquiv _ _).trans (Equiv.prodCongr diaryReferenceChart twoBlanks) := by
    apply Equiv.ext
    intro a
    simp
  simp only [hc]
  unfold wireTensor
  rw [density_reindex_trans]
  have hs : (sumBasisEquiv (Fin 1 ⊕ Fin 1) (Fin 0 ⊕ Fin 2)).symm.trans
      ((sumBasisEquiv _ _).trans (Equiv.prodCongr diaryReferenceChart twoBlanks)) =
      Equiv.prodCongr diaryReferenceChart twoBlanks := by
    apply Equiv.ext
    intro a
    simp
  rw [hs,tensor_reindex_prod,diaryReference_bell,basisState_reindex]
  rfl

def permutationMatrix {I : Type*} [DecidableEq I] (e : I ≃ I) : CMatrix I I :=
  fun a b => if a=e b then 1 else 0

private theorem density_encode_permutation {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Density I) (e : I ≃ I) (h : IsEncoding (permutationMatrix e)) :
    ρ.encode (permutationMatrix e) h = ρ.reindex e := by
  apply density_ext
  ext a b
  simp [Density.encode,Density.reindex,permutationMatrix,Matrix.mul_apply,
    Matrix.conjTranspose_apply,← e.symm_apply_eq]

/-- Full physical CX operator diagram. Ref3 and retained physical2 are fixed,
independently of the input state or symmetry of the Bell vector. -/
theorem physical_cx_chart :
    relocate holeActionChart (CliffordGate.cx (0 : Fin 4) 1 (by decide)).matrix =
      permutationMatrix copyR0 := by
  ext ⟨⟨r,f⟩,⟨b,c⟩⟩ ⟨⟨s,g⟩,⟨d,e⟩⟩
  change (CliffordGate.cx (0 : Fin 4) 1 (by decide)).matrix
    ![r,b,c,f] ![s,d,e,g] = _
  rw [cxGate_matrix_apply]
  have hc : ((fun w : {w : Fin 4 // w≠0 ∧ w≠1} => (![r,b,c,f] : Fin 4 → Qubit) w.val) =
      (fun w : {w : Fin 4 // w≠0 ∧ w≠1} => (![s,d,e,g] : Fin 4 → Qubit) w.val)) ↔
      c=e ∧ f=g := by
    constructor
    · intro h
      constructor
      · exact congrFun h ⟨2,by decide⟩
      · exact congrFun h ⟨3,by decide⟩
    · intro h
      funext w
      rcases w with ⟨w,hw⟩
      fin_cases w
      · exact (hw.1 rfl).elim
      · exact (hw.2 rfl).elim
      · exact h.1
      · exact h.2
  simp only [hc]
  fin_cases s <;> fin_cases d <;>
    simp [cxMatrix,permutationMatrix,copyR0,Prod.mk.injEq,and_assoc,and_left_comm,and_comm] <;>
      split_ifs <;> simp_all <;> tauto

/-- Literal physical CX01 applied to the ORIGINAL production-valid source;
this is the full GHZ-prefix density, before any future channel or trace. -/
theorem original_ghz_prefix_state :
    ((originalQuantum 3 1 0 (by decide) 0).encode
      (cliffordCircuitMatrix (ghzPrefix.map
        (CliffordGate.map (physicalEmbedding 3 4 (by decide)))))
      (cliffordCircuit_isClifford _).1).reindex holeActionChart = ghzSource := by
  rw [density_reindex_encode,original_source_chart]
  have hm : relocate holeActionChart
      (cliffordCircuitMatrix (ghzPrefix.map
        (CliffordGate.map (physicalEmbedding 3 4 (by decide))))) =
      permutationMatrix copyR0 := by
    simpa [ghzPrefix,cliffordCircuitMatrix,CliffordGate.map,physicalEmbedding] using physical_cx_chart
  have hp : IsEncoding (permutationMatrix copyR0) := by
    rw [← hm]
    exact relocate_isometry _ _ (cliffordCircuit_isClifford _).1
  apply density_ext
  change _ * sourceBeforeCopy.matrix * _ = ghzSource.matrix
  rw [hm]
  exact congrArg Density.matrix (density_encode_permutation sourceBeforeCopy copyR0 hp)

#print axioms originalHoleChart_coordinates
#print axioms original_source_chart
#print axioms physical_cx_chart
#print axioms original_ghz_prefix_state
end SixBirdsBH.Prediction.QuantumPrefixSplit
