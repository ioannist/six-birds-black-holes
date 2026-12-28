import SixBirdsBH.Decoding.QuantumCompiler
import SixBirdsBH.Decoding.QuantumUnitGate

/-! Actual complete native-code channel, full-reference coordinate and all-cap zero-output returns. Literal H witness retains its charged gate and selected wire. Authored by Control; independently Source-reviewed in P3_FIDELITY_CODE_SCHEDULE_SOURCE_REVIEW_v01.md.
Working source SHA256 a64fb6c0b24ab7401761943bba7c914db23a64a68c5af7fd6b823cbae2422bdb. -/
noncomputable section
set_option maxHeartbeats 1600000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.Noisy.CodeReturn
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding

section Coordinates
variable {I O I' O' R R' K : Type*}
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype I'] [DecidableEq I'] [Fintype O'] [DecidableEq O']
  [Fintype R] [DecidableEq R] [Fintype R'] [DecidableEq R'] [Fintype K]

/-- Reexpress the same complete Kraus map; retain its Kraus index. -/
def channelCoordinates (M : KrausFamily I O K) (input : I ≃ I') (output : O ≃ O') :
    KrausFamily I' O' K where
  op k o i := M.op k (output.symm o) (input.symm i)
  complete := by
    ext a b
    simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
    change (∑ k,∑ o : O',star (M.op k (output.symm o) (input.symm a))*
      M.op k (output.symm o) (input.symm b)) = (1 : CMatrix I' I') a b
    calc
      _ = ∑ k,∑ o : O,star (M.op k o (input.symm a))*M.op k o (input.symm b) := by
        apply Finset.sum_congr rfl
        intro k _
        exact output.symm.sum_comp (fun o : O =>
          star (M.op k o (input.symm a))*M.op k o (input.symm b))
      _ = (1 : CMatrix I I) (input.symm a) (input.symm b) := by
        have h := congrFun (congrFun M.complete (input.symm a)) (input.symm b)
        simpa only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply] using h
      _ = _ := by simp [Matrix.one_apply,input.symm.injective.eq_iff]

theorem channelCoordinates_reference (M : KrausFamily I O K)
    (input : I ≃ I') (output : O ≃ O') (reference : R ≃ R') (ρ : Density (R × I)) :
    ((channelCoordinates M input output).withReference R').apply
      (ρ.reindex (Equiv.prodCongr reference input)) =
      ((M.withReference R).apply ρ).reindex (Equiv.prodCongr reference output) := by
  apply density_ext
  ext ⟨r,o⟩ ⟨s,b⟩
  rw [(channelCoordinates M input output).withReference_entry]
  change (∑ k,∑ a : I',∑ c : I',
    M.op k (output.symm o) (input.symm a) *
      ρ.matrix (reference.symm r,input.symm a) (reference.symm s,input.symm c) *
        star (M.op k (output.symm b) (input.symm c))) = _
  calc
    _ = ∑ k,∑ a : I,∑ c : I,M.op k (output.symm o) a *
      ρ.matrix (reference.symm r,a) (reference.symm s,c)*star (M.op k (output.symm b) c) := by
      apply Finset.sum_congr rfl
      intro k _
      calc
        _ = ∑ a : I,∑ c : I',M.op k (output.symm o) a *
            ρ.matrix (reference.symm r,a) (reference.symm s,input.symm c)*
              star (M.op k (output.symm b) (input.symm c)) :=
          input.symm.sum_comp (fun a : I => ∑ c : I',M.op k (output.symm o) a *
            ρ.matrix (reference.symm r,a) (reference.symm s,input.symm c)*
              star (M.op k (output.symm b) (input.symm c)))
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          exact input.symm.sum_comp (fun c : I => M.op k (output.symm o) a *
            ρ.matrix (reference.symm r,a) (reference.symm s,c)*star (M.op k (output.symm b) c))
    _ = _ := ((M.withReference_entry ρ (reference.symm r) (reference.symm s)
      (output.symm o) (output.symm b))).symm
end Coordinates

/-- Every actual native unary code is a complete qubit channel, including
its chosen fresh count, all measurements and selected output. -/
def codeQubitFamily {cap depth : ℕ} (c : QuantumCode Unit Unit cap depth) :=
  channelCoordinates (quantumCodeFamily c) unitBasisEquiv unitBasisEquiv

/-- Full correlated-reference output of the actual code, before the optional
qubit-coordinate change. No product/source hypothesis is used. -/
theorem code_reference_return {cap depth : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R] (c : QuantumCode Unit Unit cap depth)
    (ρ : Density (R × Basis Unit)) :
    ((quantumCodeFamily c).withReference R).apply ρ =
      (realizedQuantum c.1.1.val c.1.2.1.val c.1.2.2.1 ρ).reindex
        (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv c.2)) := by
  exact ((realizedProgram c.1.1.val c.1.2.1.val c.1.2.2.1).forget.comp_reference_apply
    (reindexFamily (wireBasisEquiv c.2)) ρ).trans
      (reindexFamily_reference (wireBasisEquiv c.2)
        (((realizedProgram c.1.1.val c.1.2.1.val c.1.2.2.1).forget.withReference R).apply ρ))

/-- Same reference and same physical code; only its unary wire value is renamed. -/
theorem code_qubit_reference_return {cap depth : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R] (c : QuantumCode Unit Unit cap depth)
    (ρ : Density (R × Basis Unit)) :
    ((codeQubitFamily c).withReference R).apply
      (ρ.reindex (Equiv.prodCongr (Equiv.refl R) unitBasisEquiv)) =
      (((quantumCodeFamily c).withReference R).apply ρ).reindex
        (Equiv.prodCongr (Equiv.refl R) unitBasisEquiv) :=
  channelCoordinates_reference _ _ _ (Equiv.refl R) ρ

/-- The exact code output chart used by the original Bell-fidelity semantics. -/
theorem code_qubit_return {cap depth : ℕ} (c : QuantumCode Unit Unit cap depth)
    (ρ : Density (Basis Unit × Basis Unit)) :
    ((codeQubitFamily c).withReference Qubit).apply
      (ρ.reindex (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)) =
      (quantumCodeRun c ρ).reindex (Equiv.prodCongr unitBasisEquiv unitBasisEquiv) := by
  have h := channelCoordinates_reference (quantumCodeFamily c)
    unitBasisEquiv unitBasisEquiv unitBasisEquiv ρ
  exact h.trans (congrArg (fun σ : Density (Basis Unit × Basis Unit) =>
    σ.reindex (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)) (quantumCodeFamily_run c ρ))

section Empty
variable {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]

private def physicalComplement (n : ℕ) :
    Unselected ({Sum.inl ()} : Finset (Unit ⊕ Fin n)) ≃ Fin n where
  toFun p := by
    rcases p with ⟨u,hu⟩
    rcases u with u | i
    · cases u
      exact False.elim (hu (by simp))
    · exact i
  invFun i := ⟨.inr i,by simp⟩
  left_inv p := by
    apply Subtype.ext
    rcases p with ⟨u,hu⟩
    rcases u with u | i
    · cases u
      exact False.elim (hu (by simp))
    · rfl
  right_inv _ := rfl

private theorem physical_output (n : ℕ) (ρ : Density (R × Basis Unit)) :
    singletonQuantumOutput (n+1) (Sum.inl ()) ρ=ρ := by
  rw [singletonQuantumOutput,realized_quantum_empty,output_reference]
  rw [← density_marginal_reindex_prod _
    (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv (singletonWireEquiv (Sum.inl ()))))
    (wireBasisEquiv (physicalComplement (n+1)))]
  rw [density_reindex_trans]
  have he :
      (referenceTraceChart R (outputChart ({Sum.inl ()} : Finset (Unit ⊕ Fin (n+1))))).trans
        (Equiv.prodCongr
          (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv (singletonWireEquiv (Sum.inl ()))))
          (wireBasisEquiv (physicalComplement (n+1)))) =
        referenceTraceChart R (sumBasisEquiv Unit (Fin (n+1))) := by
    apply Equiv.ext
    rintro ⟨r,f⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext u
        cases u
        rfl
    · funext i
      rfl
  rw [he]
  change ((((ancillaPrepare (W:=Unit) (n+1)).withReference R).apply ρ).reindex
    (referenceTraceChart R (sumBasisEquiv Unit (Fin (n+1))))).marginalRight=ρ
  rw [show ancillaPrepare (W:=Unit) (n+1)=
    appendBasisFamily (sumBasisEquiv Unit (Fin (n+1))) (zeroWord (Fin (n+1))) from rfl,
    appendBasisFamily_reference,density_tensor_marginal]

private theorem prepared_entry (n : ℕ) (ρ : Density (R × Basis Unit))
    (r s : R) (f g : Basis (Unit ⊕ Fin (n+1))) :
    (((ancillaPrepare (W:=Unit) (n+1)).withReference R).apply ρ).matrix (r,f) (s,g) =
      ρ.matrix (r,fun u=>f (.inl u)) (s,fun u=>g (.inl u))*
        (basisState (zeroWord (Fin (n+1)))).matrix
          (fun i=>f (.inr i)) (fun i=>g (.inr i)) := by
  have h := congrArg (fun σ : Density ((R × Basis Unit) × Basis (Fin (n+1))) =>
    σ.matrix ((r,fun u=>f (.inl u)),fun i=>f (.inr i))
      ((s,fun u=>g (.inl u)),fun i=>g (.inr i)))
    (appendBasisFamily_reference (R:=R) (sumBasisEquiv Unit (Fin (n+1)))
      (zeroWord (Fin (n+1))) ρ)
  have hf : Sum.elim (fun u=>f (.inl u)) (fun i=>f (.inr i))=f := by
    funext u
    cases u <;> rfl
  have hg : Sum.elim (fun u=>g (.inl u)) (fun i=>g (.inr i))=g := by
    funext u
    cases u <;> rfl
  change (((ancillaPrepare (W:=Unit) (n+1)).withReference R).apply ρ).matrix
      (r,Sum.elim (fun u=>f (.inl u)) (fun i=>f (.inr i)))
      (s,Sum.elim (fun u=>g (.inl u)) (fun i=>g (.inr i))) = _ at h
  rw [hf,hg] at h
  exact h

private theorem prepared_zero (n : ℕ) (ρ : Density (R × Basis Unit))
    (r s : R) (f g : Basis (Unit ⊕ Fin (n+1))) (j : Fin (n+1))
    (h : f (.inr j)≠0 ∨ g (.inr j)≠0) :
    (((ancillaPrepare (W:=Unit) (n+1)).withReference R).apply ρ).matrix (r,f) (s,g)=0 := by
  rw [prepared_entry]
  rcases h with h | h
  · have hz : (fun i=>f (.inr i))≠zeroWord (Fin (n+1)) := by
      intro he
      exact h (congrFun he j)
    simp [basisState,Density.pure,Matrix.vecMulVec,hz]
  · have hz : (fun i=>g (.inr i))≠zeroWord (Fin (n+1)) := by
      intro he
      exact h (congrFun he j)
    simp [basisState,Density.pure,Matrix.vecMulVec,hz]

private theorem zero_support_product (ω : Density (R × Basis Unit))
    (hzero : ∀ (r s : R) (a b : Basis Unit),
      a≠zeroWord Unit ∨ b≠zeroWord Unit → ω.matrix (r,a) (s,b)=0) :
    ω=ω.marginalRight.tensor (basisState (zeroWord Unit)) := by
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  by_cases ha : a=zeroWord Unit
  · subst a
    by_cases hb : b=zeroWord Unit
    · subst b
      have hs : (∑ u : Basis Unit,ω.matrix (r,u) (s,u))=
          ω.matrix (r,zeroWord Unit) (s,zeroWord Unit) := by
        apply Finset.sum_eq_single (zeroWord Unit)
        · intro u _ hu
          exact hzero r s u u (Or.inl hu)
        · simp
      change _=(∑ u : Basis Unit,ω.matrix (r,u) (s,u))*
        (basisState (zeroWord Unit)).matrix (zeroWord Unit) (zeroWord Unit)
      rw [hs]
      simp [basisState,Density.pure,Matrix.vecMulVec]
    · rw [hzero r s _ b (Or.inr hb)]
      simp [Density.tensor,basisState,Density.pure,Matrix.vecMulVec,hb]
  · rw [hzero r s a b (Or.inl ha)]
    simp [Density.tensor,basisState,Density.pure,Matrix.vecMulVec,ha]

private theorem fresh_output (n : ℕ) (j : Fin (n+1)) (ρ : Density (R × Basis Unit)) :
    singletonQuantumOutput (n+1) (Sum.inr j) ρ=
      ρ.marginalRight.tensor (basisState (zeroWord Unit)) := by
  let ω := singletonQuantumOutput (n+1) (Sum.inr j) ρ
  have hz (r s : R) (a b : Basis Unit)
      (hab : a≠zeroWord Unit ∨ b≠zeroWord Unit) : ω.matrix (r,a) (s,b)=0 := by
    change (singletonQuantumOutput (n+1) (Sum.inr j) ρ).matrix (r,a) (s,b)=0
    rw [singletonQuantumOutput,realized_quantum_empty,output_reference]
    change (∑ t : Basis (Unselected ({Sum.inr j} : Finset (Unit ⊕ Fin (n+1)))),
      (((ancillaPrepare (W:=Unit) (n+1)).withReference R).apply ρ).matrix
        (r,(outputChart {Sum.inr j}).symm
          ((wireBasisEquiv (singletonWireEquiv (Sum.inr j))).symm a,t))
        (s,(outputChart {Sum.inr j}).symm
          ((wireBasisEquiv (singletonWireEquiv (Sum.inr j))).symm b,t)))=0
    apply Finset.sum_eq_zero
    intro t _
    apply prepared_zero n ρ r s _ _ j
    have hfa : (outputChart ({Sum.inr j} : Finset (Unit ⊕ Fin (n+1)))).symm
        ((wireBasisEquiv (singletonWireEquiv (Sum.inr j))).symm a,t) (.inr j)=a () := by
      simp [outputChart,wireBasisEquiv,singletonWireEquiv]
    have hfb : (outputChart ({Sum.inr j} : Finset (Unit ⊕ Fin (n+1)))).symm
        ((wireBasisEquiv (singletonWireEquiv (Sum.inr j))).symm b,t) (.inr j)=b () := by
      simp [outputChart,wireBasisEquiv,singletonWireEquiv]
    rw [hfa,hfb]
    rcases hab with ha | hb
    · exact Or.inl (fun h=>ha ((unit_zero_iff a).mpr h))
    · exact Or.inr (fun h=>hb ((unit_zero_iff b).mpr h))
  have href : ω.marginalRight=ρ.marginalRight := by
    dsimp only [ω]
    rw [singletonQuantumOutput,realized_quantum_empty,density_marginal_reindex_prod,
      quantum_reference_marginal,quantum_reference_marginal]
    apply density_ext
    rfl
  change ω=ρ.marginalRight.tensor (basisState (zeroWord Unit))
  rw [zero_support_product ω hz,href]

/-- All fresh counts and selected wires, with every external-reference block.
No noisy-source property or code-success filter is used. -/
theorem zero_code_reference_outputs {cap : ℕ} (c : QuantumCode Unit Unit cap 0)
    (ρ : Density (R × Basis Unit)) :
    ((quantumCodeFamily c).withReference R).apply ρ=ρ ∨
      ((quantumCodeFamily c).withReference R).apply ρ=
        ρ.marginalRight.tensor (basisState (zeroWord Unit)) := by
  rw [code_reference_return]
  rcases c with ⟨⟨a,⟨w,hw⟩,out,decode⟩,e⟩
  have hw0 : w=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp
    ((mem_multiBoundedWords (W:=AncillaWires Unit a.val) w 0).mp hw))
  subst w
  obtain ⟨q,rfl⟩ := unit_output_singleton out e
  rw [singleton_wire_chart_unique q e]
  rcases a with ⟨a,ha⟩
  cases a with
  | zero =>
    cases q
    exact Or.inl (singleton_no_ancilla_output ρ)
  | succ n =>
    rcases q with u | j
    · cases u
      exact Or.inl (physical_output n ρ)
    · exact Or.inr (fresh_output n j ρ)
end Empty

/-- The original native Bell-output semantics inherits the all-cap structural
classification on an arbitrary correlated Ref/access input. -/
theorem zero_code_outputs {cap : ℕ} (c : QuantumCode Unit Unit cap 0)
    (ρ : Density (Basis Unit × Basis Unit)) :
    quantumCodeRun c ρ=ρ ∨ quantumCodeRun c ρ=
      ρ.marginalRight.tensor (basisState (zeroWord Unit)) := by
  simpa only [quantumCodeFamily_run] using zero_code_reference_outputs c ρ

/-- Same literal one-H word at every ancilla cap; no ancilla is used. -/
def hCode (cap : ℕ) : QuantumCode Unit Unit cap 1 :=
  (unitGateCode .h).weaken (Nat.zero_le cap) le_rfl

theorem hCode_return (cap : ℕ) (ρ : Density (Basis Unit × Basis Unit)) :
    (quantumCodeRun (hCode cap) ρ).reindex
      (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)=
      oneRun [.h] (ρ.reindex (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)) := by
  exact unit_gate_code_chart .h ρ

theorem hCode_bill (cap : ℕ) :
    (hCode cap).1.1.val=0 ∧ multiGateDepth (hCode cap).1.2.1.val=1 ∧
      multiMeasurementRounds (hCode cap).1.2.1.val=0 ∧
      multiDepth (hCode cap).1.2.1.val=1 ∧ (hCode cap).1.2.2.1={()} := by
  change (0 : ℕ)=0 ∧
    multiGateDepth (gateInstructions [PlacedGate.single .h ()])=1 ∧
    multiMeasurementRounds (gateInstructions [PlacedGate.single .h ()])=0 ∧
    multiDepth (gateInstructions [PlacedGate.single .h ()])=1 ∧
    ({()} : Finset Unit)={()}
  norm_num [gateInstructions,multiGateDepth,multiMeasurementRounds,multiDepth,MultiInstruction.isGate]

end SixBirdsBH.Decoding.Noisy.CodeReturn
