import SixBirdsBH.Closure.Approximate.SelectedLateRecovery
import SixBirdsBH.Decoding.QuantumEmptyOutput
import SixBirdsBH.Access.MonogamyMarginals

/-! Native realization of the late decoder with four fresh wires.
The output chart names the first fresh wire, and its spectator is traced
only after the literal native word. -/
noncomputable section
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 600000

namespace SixBirdsBH.Closure.Approximate.LateNativeDecoder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Recovery
open SixBirdsBH.Replica.Scrambling SixBirdsBH.Limits.NativeWordSource
open SixBirdsBH.Decoding.CoherentCircuit SixBirdsBH.Access PurificationOverlap LateRecoveryChannel

variable {W : Type} [Fintype W] [DecidableEq W]

private abbrev Ref := Basis (Fin 1)
private abbrev Full (W : Type) := AncillaWires W 4

def outputWire (W : Type) : Full W := Sum.inr 0

def output (W : Type) [DecidableEq W] : Finset (Full W) := {outputWire W}

private def outputWires (W : Type) [DecidableEq W] : Selected (output W) ≃ Fin 1 :=
  (singletonWireEquiv (outputWire W)).trans (Equiv.ofUnique Unit (Fin 1))

private def outputLayout (W : Type) [Fintype W] [DecidableEq W] :
    Basis (Full W) ≃ Ref × Basis (Unselected (output W)) :=
  (outputChart (output W)).trans (Equiv.prodCongr (wireBasisEquiv (outputWires W)) (Equiv.refl _))

/-- The projective covering predicate on all native words of bounded length. -/
def NativeCover (W : Type) [Fintype W] [DecidableEq W] (η : ℝ) (d : ℕ) : Prop :=
  ∀ U : Matrix.unitaryGroup (Basis (Full W)) ℂ,
    ∃ (L : ℕ), L ≤ d ∧ ∃ w : NativeWord (Full W) L, phaseClose η (nativeWordMatrix w) U.val

private theorem native_cover_exists {η : ℝ} (hη : 0 < η) : ∃ d, NativeCover W η d := by
  obtain ⟨k,len,word,select,_,hclose⟩ := native_projective_selector (outputWire W) hη
  exact ⟨Finset.univ.sup len, fun U =>
    ⟨len (select U), Finset.le_sup (Finset.mem_univ _), word (select U), hclose U⟩⟩

/-- Least depth of a uniform projective cover at the fixed late-recovery
accuracy. This depends on the wire type and the fixed radius. -/
def decoderDepth (W : Type) [Fintype W] [DecidableEq W] : ℕ := by
  classical
  exact Nat.find (native_cover_exists (W:=W) (η:=1/64) (by norm_num))

theorem decoder_depth_covers : NativeCover W (1/64) (decoderDepth W) := by
  classical
  exact Nat.find_spec (native_cover_exists (W:=W) (η:=1/64) (by norm_num))

/-- Any operator-norm cover of the special unitary group at the same
radius pays the projective length charge. -/
theorem decoder_depth_le_of_cover (d : ℕ)
    (hc : ∀ U : Matrix.unitaryGroup (Basis (Full W)) ℂ, U.val.det = 1 →
      ∃ (L : ℕ), L ≤ d ∧ ∃ w : NativeWord (Full W) L, ‖nativeWordMatrix w - U.val‖ < 1/64) :
    decoderDepth W ≤ d := by
  classical
  apply Nat.find_min' (native_cover_exists (W:=W) (η:=1/64) (by norm_num))
  intro U
  have hcard : 0 < Fintype.card (Basis (Full W)) := Fintype.card_pos
  have hnorm : ‖U.val.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.property)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq U.val.det⁻¹ hcard
  have hz1 : ‖z‖ = 1 := by
    have hn := congrArg (fun x : ℂ => ‖x‖) hz
    change ‖z ^ Fintype.card (Basis (Full W))‖ = ‖U.val.det⁻¹‖ at hn
    rw [norm_pow,norm_inv,hnorm,inv_one] at hn
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hcard.ne').mp hn
  have hzU : z • U.val ∈ Matrix.unitaryGroup (Basis (Full W)) ℂ := by
    have hp : star z*z=1 := by
      rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz1]
      norm_num
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (z • U.val)ᴴ * (z • U.val) = 1
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hp,one_smul]
    exact U.property.1
  let V : Matrix.unitaryGroup (Basis (Full W)) ℂ := ⟨z • U.val,hzU⟩
  have hv : V.val.det = 1 := by
    change (z • U.val).det = 1
    have hd : U.val.det ≠ 0 := by intro h; rw [h,norm_zero] at hnorm; norm_num at hnorm
    rw [Matrix.det_smul,hz,inv_mul_cancel₀ hd]
  obtain ⟨L,hL,w,hw⟩ := hc V hv
  exact ⟨L,hL,w,z,hz1,hw⟩

private def wordLayers {L : ℕ} (w : NativeWord (Full W) L) : List (GateLayer (Full W)) :=
  ((List.ofFn w).map NativeLetter.toPlaced).map singletonLayer

private theorem wordLayers_matrix {L : ℕ} (w : NativeWord (Full W) L) :
    layerWordMatrix (wordLayers w) = nativeWordMatrix w := by
  have hw (p : List (PlacedGate (Full W))) : layerWordMatrix (p.map singletonLayer) = placedWordMatrix p := by
    induction p with
    | nil => rfl
    | cons g p ih => simp [layerWordMatrix,placedWordMatrix,ih,gateLayerMatrix,singletonLayer_word]
  exact hw _

/-- Gate-only code with four fresh zeros and exactly the forward word's
singleton layers. The first fresh wire is the sole output. -/
def wordCode {L d : ℕ} (w : NativeWord (Full W) L) (hw : L ≤ d) : Code W (Fin 1) 4 d :=
  ofLayers ⟨4,by decide⟩ (wordLayers w) (by simpa [wordLayers] using hw) (output W) (outputWires W)

theorem word_code_bill {L d : ℕ} (w : NativeWord (Full W) L) (hw : L ≤ d) :
    let c := wordCode w hw
    c.val.1.1.val = 4 ∧ multiGateDepth c.val.1.2.1.val = L ∧
      multiMeasurementRounds c.val.1.2.1.val = 0 ∧ multiDepth c.val.1.2.1.val = L := by
  have hb := ofLayers_bill (D:=Fin 1) (cap:=4) (depth:=d) ⟨4,by decide⟩ (wordLayers w)
    (by simpa [wordLayers] using hw) (output W) (outputWires W)
  exact ⟨rfl,by simpa [wordCode,wordLayers] using hb.2⟩

private def prepared (ρ : Density (Ref × Basis W)) : Density (Ref × Basis (Full W)) :=
  (((ancillaPrepare 4).withReference Ref).apply ρ)

private def evolved (U : Matrix.unitaryGroup (Basis (Full W)) ℂ) (ρ : Density (Ref × Basis W)) :
    Density (Ref × Basis (Full W)) :=
  ((isometryFamily U.val U.property.1).withReference Ref).apply (prepared ρ)

private def outputState (σ : Density (Ref × Basis (Full W))) : Density (Ref × Ref) :=
  ((traceFamily (outputLayout W)).withReference Ref).apply σ

private def wordUnitary {L : ℕ} (w : NativeWord (Full W) L) : Matrix.unitaryGroup (Basis (Full W)) ℂ :=
  ⟨nativeWordMatrix w,Matrix.mem_unitaryGroup_iff'.mpr (native_word_isometry w)⟩

private theorem word_code_run {L d : ℕ} (w : NativeWord (Full W) L) (hw : L ≤ d)
    (ρ : Density (Ref × Basis W)) : run (wordCode w hw) ρ = outputState (evolved (wordUnitary w) ρ) := by
  have he (σ : Density (Ref × Basis (Full W))) :
      (((outputFamily (output W)).withReference Ref).apply σ).reindex
        (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (outputWires W))) = outputState σ := by
    unfold outputState
    rw [output_reference,traceFamily_reference,
      ← density_marginal_reindex_prod _ (Equiv.prodCongr (Equiv.refl Ref) (wireBasisEquiv (outputWires W)))
        (Equiv.refl (Basis (Unselected (output W)))),density_reindex_trans]
    rfl
  unfold wordCode
  rw [ofLayers_reference_return,he]
  congr 1
  apply SixBirdsBH.Evaporation.density_ext
  simp only [isometryFamily_reference, Density.encode,wordLayers_matrix,wordUnitary,evolved,prepared]

private def readoutOperator (W : Type) [Fintype W] [DecidableEq W] :
    CMatrix (Ref × Basis (Full W)) (Ref × Basis (Full W)) :=
  relocate (referenceTraceChart Ref (outputLayout W)).symm
    ((bellDensity Ref).matrix ⊗ₖ (1 : CMatrix (Basis (Unselected (output W))) (Basis (Unselected (output W)))))

private theorem output_score_identity (σ : Density (Ref × Basis (Full W))) :
    quantumBellFidelity (outputState σ) = (Matrix.trace (readoutOperator W * σ.matrix)).re := by
  let e := referenceTraceChart Ref (outputLayout W)
  unfold outputState quantumBellFidelity
  rw [traceFamily_reference,← left_effect_trace]
  change (Matrix.trace (((bellDensity Ref).matrix ⊗ₖ 1)*relocate e σ.matrix)).re = _
  rw [show (bellDensity Ref).matrix ⊗ₖ (1 : CMatrix (Basis (Unselected (output W))) _) =
      relocate e (readoutOperator W) by
        change _ = relocate e (relocate e.symm _)
        rw [relocate_trans,Equiv.symm_trans_self]
        rfl,
    ← relocate_mul, relocate_trace]

private theorem readout_projector :
    (readoutOperator W).IsHermitian ∧ readoutOperator W * readoutOperator W = readoutOperator W := by
  let e := referenceTraceChart Ref (outputLayout W)
  let P := (bellDensity Ref).matrix
  have hp : P*P=P := (show HasPureKet (bellDensity Ref) from ⟨_,rfl⟩).idempotent
  constructor
  · change (relocate e.symm (P ⊗ₖ 1))ᴴ = _
    rw [← relocate_adjoint,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      (bellDensity Ref).positive.isHermitian.eq]
    rfl
  · change relocate e.symm (P ⊗ₖ 1)*relocate e.symm (P ⊗ₖ 1)= _
    rw [← relocate_mul,← Matrix.mul_kronecker_mul,hp,Matrix.one_mul]
    rfl

private theorem readout_score_loss (ρ σ : Density (Ref × Basis (Full W))) :
    quantumBellFidelity (outputState ρ)-quantumBellFidelity (outputState σ) ≤
      traceNorm (ρ.matrix-σ.matrix)/2 := by
  let P := readoutOperator W
  let D := ρ.matrix-σ.matrix
  let S := (2:ℝ) • P-1
  have hP : P.IsHermitian ∧ P*P=P := readout_projector (W:=W)
  have hs : Sᴴ=S := by
    simp only [S,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,hP.1.eq]
    rw [star_trivial]
  have hS : Sᴴ*S=1 := by
    rw [hs]
    simp only [S,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,hP.2]
    module
  let V : Matrix.unitaryGroup (Ref × Basis (Full W)) ℂ := ⟨S,Matrix.mem_unitaryGroup_iff'.mpr hS⟩
  have ht := (trace_pair_le_traceNorm S D).trans
    (mul_le_of_le_one_left (traceNorm_nonneg_all _) (matrix_unitary_norm_le_one V))
  have hD : D.trace = 0 := by simp [D,Matrix.trace_sub,ρ.trace_one,σ.trace_one]
  have he : (Matrix.trace (S*D)).re = 2*(Matrix.trace (P*D)).re := by
    simp only [S,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_sub,Matrix.trace_smul,hD,
      sub_zero,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [he] at ht
  rw [output_score_identity,output_score_identity,← Complex.sub_re,← Matrix.trace_sub,← Matrix.mul_sub]
  linarith

private theorem evolved_difference (U V : Matrix.unitaryGroup (Basis (Full W)) ℂ)
    (ρ : Density (Ref × Basis W)) {η : ℝ} (close : phaseClose η V.val U.val) :
    traceNorm ((evolved V ρ).matrix-(evolved U ρ).matrix) ≤ 2*η := by
  let Uref : Matrix.unitaryGroup (Ref×Basis (Full W)) ℂ :=
    ⟨(1 : CMatrix Ref Ref) ⊗ₖ U.val, Matrix.mem_unitaryGroup_iff'.mpr
      (local_product_isometry _ _ (by simp [IsEncoding]) U.property.1)⟩
  let Vref : Matrix.unitaryGroup (Ref×Basis (Full W)) ℂ :=
    ⟨(1 : CMatrix Ref Ref) ⊗ₖ V.val, Matrix.mem_unitaryGroup_iff'.mpr
      (local_product_isometry _ _ (by simp [IsEncoding]) V.property.1)⟩
  obtain ⟨z,hz,hclose⟩ := close
  have hc : phaseClose η Vref.val Uref.val := by
    refine ⟨z,hz,?_⟩
    change ‖(1 : CMatrix Ref Ref) ⊗ₖ V.val-z • ((1 : CMatrix Ref Ref) ⊗ₖ U.val)‖ < η
    rw [← Matrix.kronecker_smul]
    have he : (1 : CMatrix Ref Ref) ⊗ₖ V.val - (1 : CMatrix Ref Ref) ⊗ₖ (z • U.val) =
        (1 : CMatrix Ref Ref) ⊗ₖ (V.val-z • U.val) := by
      ext ⟨i,a⟩ ⟨j,b⟩
      simp only [Matrix.kronecker_apply,Matrix.sub_apply,mul_sub]
    rw [he]
    have h₁ : ‖(1 : CMatrix Ref Ref)‖ ≤ 1 := by simp
    have h₂ : 0 ≤ ‖(V.val-z • U.val : CMatrix (Basis (Full W)) (Basis (Full W)))‖ := norm_nonneg _
    exact ((matrix_kronecker_opNorm_le (1 : CMatrix Ref Ref) (V.val-z • U.val)).trans
      (mul_le_of_le_one_left h₂ h₁)).trans_lt hclose
  have hp : traceNorm (prepared ρ).matrix = 1 := by
    rw [traceNorm,CFC.abs_of_nonneg _ (prepared ρ).positive.nonneg,(prepared ρ).trace_one]
    rfl
  have hd := phase_aligned_conjugation_difference Uref Vref (prepared ρ).matrix hc
  rw [hp,mul_one] at hd
  simpa only [evolved,isometryFamily_reference,Density.encode] using hd

/-- The literal gate word loses at most the phase-aligned approximation
radius in Bell probability, including the actual ancilla and output trace. -/
theorem word_code_score_lower {L d : ℕ} (w : NativeWord (Full W) L) (hw : L ≤ d)
    (U : Matrix.unitaryGroup (Basis (Full W)) ℂ) (ρ : Density (Ref × Basis W))
    {η : ℝ} (close : phaseClose η (nativeWordMatrix w) U.val) :
    quantumBellFidelity (outputState (evolved U ρ))-η ≤ quantumBellFidelity (run (wordCode w hw) ρ) := by
  rw [word_code_run]
  have hl := readout_score_loss (evolved U ρ) (evolved (wordUnitary w) ρ)
  have h := evolved_difference U (wordUnitary w) ρ close
  have hn : traceNorm ((evolved U ρ).matrix-(evolved (wordUnitary w) ρ).matrix) =
      traceNorm ((evolved (wordUnitary w) ρ).matrix-(evolved U ρ).matrix) := by
    conv_lhs => rw [← neg_sub]
    simp only [traceNorm,CFC.abs_neg]
  rw [hn] at hl
  linarith

private def inputBasis (b : Basis W) : Basis (Full W) :=
  (sumBasisEquiv W (Fin 4)).symm (b,zeroWord (Fin 4))

omit [Fintype W] [DecidableEq W] in
private theorem input_basis_injective : Function.Injective (inputBasis (W:=W)) := by
  intro a b h
  exact congrArg (fun p : Basis W × Basis (Fin 4) => p.1) ((sumBasisEquiv W (Fin 4)).symm.injective h)

private theorem prepared_encode (ρ : Density (Ref × Basis W)) :
    (prepared ρ).matrix =
      ((1 : CMatrix Ref Ref) ⊗ₖ basisEncoding (inputBasis (W:=W)))*ρ.matrix*
        ((1 : CMatrix Ref Ref) ⊗ₖ basisEncoding (inputBasis (W:=W)))ᴴ := by
  have he : (ancillaPrepare (W:=W) 4).op () = basisEncoding inputBasis := by
    ext i a
    change (if sumBasisEquiv W (Fin 4) i=(a,zeroWord (Fin 4)) then (1:ℂ) else 0) = _
    simp [basisEncoding,inputBasis,Equiv.apply_eq_iff_eq_symm_apply]
  simp only [prepared,KrausFamily.apply,krausMap,KrausFamily.withReference,Fintype.sum_unique,he]

private theorem installed_encode (Z : CMatrix (Basis (Full W)) (Basis W)) (ρ : Density (Ref × Basis W))
    (V : Matrix.unitaryGroup (Basis (Full W)) ℂ) (hV : V.val*basisEncoding inputBasis=Z) :
    (evolved V ρ).matrix = ((1 : CMatrix Ref Ref) ⊗ₖ Z)*ρ.matrix*((1 : CMatrix Ref Ref) ⊗ₖ Z)ᴴ := by
  rw [evolved,isometryFamily_reference]
  change ((1 : CMatrix Ref Ref) ⊗ₖ V.val)*(prepared ρ).matrix*((1 : CMatrix Ref Ref) ⊗ₖ V.val)ᴴ = _
  rw [prepared_encode]
  let A := (1 : CMatrix Ref Ref) ⊗ₖ V.val
  let B := (1 : CMatrix Ref Ref) ⊗ₖ basisEncoding (inputBasis (W:=W))
  change A*(B*ρ.matrix*Bᴴ)*Aᴴ = _
  have he : A*B = (1 : CMatrix Ref Ref) ⊗ₖ Z := by
    simp only [A,B,← Matrix.mul_kronecker_mul,Matrix.one_mul,hV]
  rw [← he,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem channel_apply_reindex_kraus {I O K J : Type} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] [Fintype K] [Fintype J] [DecidableEq J]
    (f : K → J) (hf : Function.Injective f) (M : KrausFamily I O K) (N : KrausFamily I O J)
    (hM : ∀ i, N.op (f i) = M.op i) (hN : ∀ j ∉ Set.range f, N.op j = 0) (ρ : Density I) :
    N.apply ρ = M.apply ρ := by
  apply SixBirdsBH.Evaporation.density_ext
  change (∑ j,N.op j*ρ.matrix*(N.op j)ᴴ) = ∑ i,M.op i*ρ.matrix*(M.op i)ᴴ
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (fun j _ hj => by
    rw [hN j (by simpa using hj),Matrix.zero_mul,Matrix.zero_mul]),
    Finset.sum_image (fun _ _ _ _ h => hf h)]
  simp only [hM]

private theorem embedded_decoder_output {G : Type} [Fintype G] [DecidableEq G]
    (chart : Basis W ≃ Ref×G) (U : Matrix.unitaryGroup (Basis W) ℂ)
    (f : G → Basis (Unselected (output W))) (hf : Function.Injective f)
    (ρ : Density (Ref×Basis W)) :
    ∃ V : Matrix.unitaryGroup (Basis (Full W)) ℂ,
      outputState (evolved V ρ) = (((polarDecoder chart U).withReference Ref).apply ρ) := by
  let e (b : Basis W) : Basis (Full W) := (outputLayout W).symm ((chart b).1,f (chart b).2)
  have he : Function.Injective e := by
    intro a b hab
    apply chart.injective
    have hc := (outputLayout W).symm.injective hab
    exact Prod.ext (congrArg (fun p : Ref×Basis (Unselected (output W)) => p.1) hc)
      (hf (congrArg (fun p : Ref×Basis (Unselected (output W)) => p.2) hc))
  let Z := basisEncoding e*U.valᵀ
  have hU : (U.valᵀ)ᴴ*U.valᵀ=1 := by
    change (U.valᴴ)ᵀ*U.valᵀ=1
    rw [← Matrix.transpose_mul,show U.val*U.valᴴ=1 from U.property.2,Matrix.transpose_one]
  have hZ : IsEncoding Z := by
    have hE := basisEncoding_isometry e he
    change (basisEncoding e*U.valᵀ)ᴴ*(basisEncoding e*U.valᵀ)=1
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc ((basisEncoding e)ᴴ),hE,Matrix.one_mul,hU]
  obtain ⟨V,hV⟩ := rectangular_purifier_alignment inputBasis input_basis_injective Z
  rw [show Zᴴ*Z=1 from hZ,CFC.sqrt_one,Matrix.mul_one] at hV
  have hVE : V.val*basisEncoding (inputBasis (W:=W))=Z := by
    rw [← hV,← Matrix.mul_assoc,show V.val*V.valᴴ=1 from V.property.2,Matrix.one_mul]
  let M := polarDecoder chart U
  let N := (isometryFamily Z hZ).comp (traceFamily (outputLayout W))
  have hn : outputState (evolved V ρ) = (N.withReference Ref).apply ρ := by
    unfold outputState N
    rw [KrausFamily.comp_reference_apply]
    congr 1
    apply SixBirdsBH.Evaporation.density_ext
    rw [installed_encode Z ρ V hVE]
    simp [isometryFamily,KrausFamily.withReference,KrausFamily.apply,krausMap]
  refine ⟨V, hn.trans ?_⟩
  let lift (p : Unit×G) := (p.1,f p.2)
  have hl : Function.Injective lift := fun a b hab =>
    Prod.ext (Subsingleton.elim _ _) (hf (congrArg (fun p : Unit×Basis (Unselected (output W)) => p.2) hab))
  have hNentry (j : Unit×Basis (Unselected (output W))) (r : Ref) (a : Basis W) :
      N.op j r a = Z ((outputLayout W).symm (r,j.2)) a := by
    change (∑ i, (if outputLayout W i = (r,j.2) then (1:ℂ) else 0)*Z i a) = _
    simp [Equiv.apply_eq_iff_eq_symm_apply,ite_mul]
  apply channel_apply_reindex_kraus lift hl (M.withReference Ref) (N.withReference Ref)
  · rintro ⟨⟨⟩,g⟩
    have hb : N.op ((),f g) = M.op ((),g) := by
      ext r a
      change N.op ((),f g) r a = (polarDecoder chart U).op ((),g) r a
      rw [hNentry,polar_decoder_entry]
      have hpoint : (outputLayout W).symm (r,f g) = e (chart.symm (r,g)) := by
        simp only [e,chart.apply_symm_apply]
      change Z ((outputLayout W).symm (r,f g)) a = _
      rw [hpoint]
      change (basisEncoding e * U.valᵀ) (e (chart.symm (r,g))) a = _
      rw [basisEncoding_mul_at _ he]
      rfl
    exact congrArg (fun P : CMatrix Ref (Basis W) => (1 : CMatrix Ref Ref) ⊗ₖ P) hb
  · intro j hj
    have hg : ∀ g, f g ≠ j.2 := by
      intro g h
      apply hj
      exact ⟨(j.1,g),Prod.ext rfl h⟩
    have hz : N.op j = 0 := by
      ext r a
      rw [hNentry]
      change (basisEncoding e * U.valᵀ) ((outputLayout W).symm (r,j.2)) a = 0
      simp [basisEncoding,e,Matrix.mul_apply,Prod.mk.injEq,Ne.symm (hg _)]
    change (1 : CMatrix Ref Ref) ⊗ₖ N.op j = _
    rw [hz,Matrix.kronecker_zero]

private theorem private_embed_exists {G : Type} [Fintype G] [DecidableEq G] (chart : Basis W ≃ Ref×G) :
    ∃ f : G → Basis (Unselected (output W)), Function.Injective f := by
  let E := Basis (Unselected (output W))
  have hfull := Fintype.card_congr (sumBasisEquiv W (Fin 4))
  have hv := Fintype.card_congr (outputLayout W)
  have hw := Fintype.card_congr chart
  simp only [Fintype.card_prod] at hfull hv hw
  have hr : Fintype.card Ref = 2 := by norm_num [Ref,Basis,Qubit]
  have h4 : Fintype.card (Basis (Fin 4)) = 16 := by norm_num [Basis,Qubit]
  rw [hr] at hv hw
  rw [h4] at hfull
  have hfull' : Fintype.card (Basis (Full W)) = Fintype.card (Basis W)*16 := hfull
  have hv' : Fintype.card (Basis (Full W)) = 2*Fintype.card E := hv
  rw [hfull',hw] at hv'
  have hdim : Fintype.card G ≤ Fintype.card E := by omega
  exact ⟨(Fintype.equivFin E).symm ∘ Fin.castLE hdim ∘ Fintype.equivFin G,
    (Fintype.equivFin E).symm.injective.comp ((Fin.castLE_injective hdim).comp (Fintype.equivFin G).injective)⟩

/-- The polar channel with its certified Bell margin has a literal native
realization at the fixed depth bound. The depth is uniform over the chosen
polar decoder and input density on the given carrier. -/
theorem native_polar_decoder {G : Type} [Fintype G] [DecidableEq G]
    (chart : Basis W ≃ Ref×G) (U : Matrix.unitaryGroup (Basis W) ℂ) (ρ : Density (Ref×Basis W))
    (hF : (31/32:ℝ)^2 ≤ quantumBellFidelity (((polarDecoder chart U).withReference Ref).apply ρ)) :
    ∃ c : Code W (Fin 1) 4 (decoderDepth W), c.val.1.1.val = 4 ∧
      (7/8:ℝ) ≤ quantumBellFidelity (run c ρ) := by
  obtain ⟨f,hf⟩ := private_embed_exists chart
  obtain ⟨V,hV⟩ := embedded_decoder_output chart U f hf ρ
  obtain ⟨L,hL,w,hw⟩ := decoder_depth_covers V
  have h := word_code_score_lower w hL V ρ hw
  rw [hV] at h
  refine ⟨wordCode w hL,rfl,?_⟩
  linarith

#print axioms decoder_depth_covers
#print axioms decoder_depth_le_of_cover
#print axioms word_code_bill
#print axioms word_code_score_lower
#print axioms native_polar_decoder

end SixBirdsBH.Closure.Approximate.LateNativeDecoder
