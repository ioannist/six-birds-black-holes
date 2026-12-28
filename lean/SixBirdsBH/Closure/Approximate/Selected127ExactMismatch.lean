import SixBirdsBH.Closure.Approximate.SelectedEntropy127
import SixBirdsBH.Replica.Scrambling.SelectedFirstEmission
import SixBirdsBH.Recovery.ChoiClassicalReturn

noncomputable section
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator
open MeasureTheory Set

namespace SixBirdsBH.Closure.Approximate.SelectedEntropy127
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery
open SixBirdsBH.Prediction.EntropyConditional SixBirdsBH.Limits.Hiddenness
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Limits.NativeNearestGrid SixBirdsBH.Limits.Hiddenness.NativeBinReturn
open SixBirdsBH.Limits.NativeRoundedSaturation SixBirdsBH.Limits.NativeSaturationTime
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Replica.Scrambling
open NativeLaw NativeSourceReturn SelectedNativeHistory SelectedNativePurity
open SixBirdsBH.Singularity.Crowding (TV)

private abbrev W := Physical (Fin 126)
private abbrev G := Matrix.unitaryGroup (Basis W) ℂ
local instance : MeasurableSpace (CMatrix (Basis W) (Basis W)) := borel _
local instance : IsProbabilityMeasure (frameHaar (I := Basis W)) := isProbabilityMeasure_frameHaar
local instance {L : ℕ} : MeasurableSpace (History emissionOrder L) := ⊤
local instance {L : ℕ} : MeasurableSingletonClass (History emissionOrder L) := ⟨fun _ => trivial⟩

private theorem near_word_as_reference {V : CMatrix (Basis W) (Basis W)}
    (h : phaseClose (3/512) V (1 : CMatrix (Basis W) (Basis W))) :
    phaseClose (3/512) (1 : CMatrix (Basis W) (Basis W)) V := by
  obtain ⟨z,hz,hclose⟩ := h
  refine ⟨star z,by simpa only [norm_star] using hz,?_⟩
  have hzunit : star z * z = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hEq : (1 : CMatrix (Basis W) (Basis W)) - star z • V = - (star z • (V - z • 1)) := by
    rw [smul_sub,smul_smul,hzunit,one_smul,neg_sub]
  rw [hEq,norm_neg,norm_smul,norm_star,hz,one_mul]
  exact hclose

private theorem basis_state_purity {I : Type*} [Fintype I] [DecidableEq I] (b : I) :
    purity (basisState b) = 1 := by
  have h : (basisState b).matrix = Matrix.single b b (1:ℂ) := by
    ext i j
    by_cases hi : i = b <;> by_cases hj : j = b <;>
      simp [basisState,Density.pure,Matrix.vecMulVec,Matrix.single,hi,hj] <;> aesop
  unfold purity
  rw [h,Matrix.single_mul_single_same,one_mul,Matrix.trace_single_eq_same,Complex.one_re]

private theorem near_word_positive_history (net : Source) :
    ∃ i : Fin net.size, phaseClose (3/512) (nativeWordMatrix (net.word i)) 1 ∧
      0 < (selectedLaw emissionOrder paddingWire net).mass
        (paddedHistory emissionOrder paddingWire net.length net.word i) := by
  classical
  let μ : Measure (Fin net.size) := frameHaar.map net.select
  let S : Set (Fin net.size) := {i | phaseClose (3/512) (nativeWordMatrix (net.word i)) 1}
  have hcard : Fintype.card (Basis W) = 2^127 := by
    simp [W,Basis,Qubit,Physical,ClassicalWires]
  have hclose : ∀ U, phaseClose (1/(16*Fintype.card (Basis W) : ℝ))
      (nativeWordMatrix (net.word (net.select U))) U.val := by
    simpa only [hcard,Nat.cast_pow,Nat.cast_ofNat,eta] using net.close
  obtain ⟨hb,hpos⟩ := selected_native_near_identity net.length net.word net.select
    net.measurable_select (by rw [hcard]; norm_num) hclose
  have hS : 0 < μ S := hb.trans_le hpos
  have hi : ∃ i ∈ S, 0 < μ {i} := by
    by_contra! h
    have hzero : μ S = 0 := by
      rw [← biUnion_of_singleton S, measure_biUnion_null_iff (to_countable S)]
      exact fun i hi => nonpos_iff_eq_zero.mp (h i hi)
    exact hS.ne' hzero
  obtain ⟨i,hi,hμ⟩ := hi
  let x := paddedHistory emissionOrder paddingWire net.length net.word i
  have hMap : Measurable (selectedHistory emissionOrder paddingWire net) :=
    (measurable_of_countable (paddedHistory emissionOrder paddingWire net.length net.word)).comp
      net.measurable_select
  have hRaw : 0 < selectedHistoryMeasure emissionOrder paddingWire net {x} := by
    rw [selectedHistoryMeasure,Measure.map_apply hMap (MeasurableSet.singleton x)]
    have hμ' : 0 < frameHaar (net.select ⁻¹' {i}) := by
      change 0 < (frameHaar.map net.select) {i} at hμ
      rwa [Measure.map_apply net.measurable_select (MeasurableSet.singleton i)] at hμ
    exact hμ'.trans_le (measure_mono fun U hU => by
      change net.select U = i at hU
      simp [selectedHistory,x,hU])
  letI : IsProbabilityMeasure (selectedHistoryMeasure emissionOrder paddingWire net) :=
    Measure.isProbabilityMeasure_map hMap.aemeasurable
  exact ⟨i,hi,ENNReal.toReal_pos hRaw.ne' (measure_ne_top _ _)⟩

private abbrev firstCut := physicalCut emissionOrder (1 : ℕ)

private theorem first_near_word_purity (net : Source) (i : Fin net.size)
    (hi : phaseClose (3/512) (nativeWordMatrix (net.word i)) 1) (ρ : Density (Basis W))
    (hInit : purity ((ρ.reindex (cutBasisEquiv firstCut)).marginalRight) = 1) :
    let x := paddedHistory emissionOrder paddingWire net.length net.word i
    purityThreshold 1 1 < nativePrefixPurity firstCut emissionOrder x 1 ρ := by
  intro x
  let cut := firstCut
  have hId : encodedCutPurity cut ρ (1 : G) = 1 := by
    change purity (((ρ.encode 1 _).reindex (cutBasisEquiv cut)).marginalRight) = 1
    rwa [density_encode_identity]
  have hLower := selected_cut_purity_pointwise_bound cut ρ
    (nativeGramWordUnitary net.length net.word i) (1:G) (near_word_as_reference hi)
  rw [hId] at hLower
  have hPrecise : nativePrefixPurity cut emissionOrder x 1 ρ =
      encodedCutPurity cut ρ (nativeGramWordUnitary net.length net.word i) := by
    have hm := padded_history_matrix emissionOrder paddingWire net.length net.word i 1 (by decide)
    unfold nativePrefixPurity nativePrefixDensity encodedCutPurity
    have he : ρ.encode ((nativeSampledSchedule emissionOrder x).prefixMatrix 1)
        ((nativeSampledSchedule emissionOrder x).prefix_isometry 1) =
        ρ.encode (nativeWordMatrix (net.word i)) (native_word_isometry (net.word i)) := by
      apply density_ext
      simp only [x,Density.encode,hm]
    rw [he]
    rfl
  have hthreshold : purityThreshold 1 1 < 3/4 := by
    unfold purityThreshold binDelta binMargin
    norm_num [Real.rpow_div_two_eq_sqrt]
    have hs : Real.sqrt 2 < 3/2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  rw [hPrecise]
  linarith

private theorem first_classical_near_word_mismatch (net : Source) (i : Fin net.size)
    (hi : phaseClose (3/512) (nativeWordMatrix (net.word i)) 1) (l : CCatalog) :
    let c : EvaporationClock 127 := 1
    let x := paddedHistory emissionOrder paddingWire net.length net.word i
    classicalIndex emissionOrder x c l ≠ tropicalIndex 127 0 c := by
  intro c x hEq
  let σ := classicalScheduleInitial (Z:=Fin 126) l.1 l.2
  let cut := physicalCut emissionOrder (1:ℕ)
  let ρ := σ.marginalRight
  have hId : purity ((ρ.reindex (cutBasisEquiv cut)).marginalRight) = 1 := by
    dsimp [ρ,σ,classicalScheduleInitial]
    rw [density_tensor_marginal, classicalConditioned, basisState_reindex]
    obtain ⟨a,b⟩ := cutBasisEquiv cut (flagWord (classicalFlags l.1 l.2))
    rw [← basisState_tensor,density_tensor_marginal,basis_state_purity]
  have hRound : roundedIndex 1 (by decide) emissionOrder x ρ c = tropicalBin 127 0 1 c := by
    apply Fin.ext
    simpa only [classicalIndex,indexOne,NativeRows.classicalIndex,tropicalIndex,tropicalBin,Nat.mul_one]
      using congrArg Fin.val hEq
  have hUpper := (native_index_eq_purity_iff 1 (by decide) emissionOrder x σ
    (classicalScheduleInitial_pure l.1 l.2) c).mp hRound
  change nativePrefixPurity cut emissionOrder x 1 ρ ≤ purityThreshold 1 1 at hUpper
  exact ((first_near_word_purity net i hi ρ hId).not_ge hUpper)

private theorem preceding_qubit_is_blank (d : Fin 1 → Bool) (f : QCatalog) :
    ((cutBasisEquiv firstCut) (flagWord (classicalFlags (Z:=Fin 126) d f))).1 = zeroWord _ := by
  funext r
  have hr : r.val = paddingWire := by
    apply emissionOrder.injective
    apply Fin.ext
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ r.property)
  change flagWord (classicalFlags d f) r.val = 0
  rw [hr]
  rfl

set_option maxRecDepth 4096 in
private theorem quantum_initial_first_purity (f : QCatalog) :
    let σ := quantumScheduleInitial (D:=Fin 1) (Z:=Fin 126) f
    purity ((σ.marginalRight.reindex (cutBasisEquiv firstCut)).marginalRight) = 1 := by
  classical
  intro σ
  let e := cutBasisEquiv firstCut
  let nominal := basisState (zeroWord (Radiation emissionOrder 1))
  have hClassical (d : Fin 1 → Bool) :
      (((classicalConditioned (Z:=Fin 126) d f).reindex e).marginalRight) = nominal := by
    rw [classicalConditioned,basisState_reindex]
    have hFirst := preceding_qubit_is_blank d f
    generalize h : e (flagWord (classicalFlags d f)) = pair at hFirst ⊢
    rcases pair with ⟨a,b⟩
    rw [← basisState_tensor,density_tensor_marginal]
    exact congrArg basisState hFirst
  have hPhysical : σ.marginalRight.matrix = (Fintype.card (Basis (Fin 1)) : ℂ)⁻¹ •
      ∑ d : Fin 1 → Bool, (classicalConditioned (Z:=Fin 126) d f).matrix := by
    ext p q
    change (∑ r : Basis (Fin 1), σ.matrix (p,r) (q,r)) = _
    rw [← (flagWordEquiv (Fin 1)).sum_comp (fun r => σ.matrix (p,r) (q,r))]
    simp only [flagWordEquiv_apply,σ,quantum_initial_diagonal,Matrix.smul_apply,
      Matrix.sum_apply,smul_eq_mul,Finset.mul_sum]
  have hRad : ((σ.marginalRight.reindex e).marginalRight).matrix = nominal.matrix := by
    ext i j
    change (∑ b : Basis (Hole emissionOrder 1), σ.marginalRight.matrix
      (e.symm (i,b)) (e.symm (j,b))) = _
    simp_rw [hPhysical,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
    rw [← Finset.mul_sum,Finset.sum_comm]
    change (Fintype.card (Basis (Fin 1)) : ℂ)⁻¹ *
      ∑ d : Fin 1 → Bool, ((classicalConditioned (Z:=Fin 126) d f).reindex e).marginalRight.matrix i j = _
    simp_rw [hClassical]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hc : Fintype.card (Basis (Fin 1)) = Fintype.card (Fin 1 → Bool) :=
      Fintype.card_congr (flagWordEquiv _).symm
    rw [hc,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_mul]
  change purity ((σ.marginalRight.reindex e).marginalRight) = 1
  rw [density_ext hRad]
  exact basis_state_purity _

private theorem first_quantum_near_word_mismatch (net : Source) (i : Fin net.size)
    (hi : phaseClose (3/512) (nativeWordMatrix (net.word i)) 1) (f : QCatalog) :
    let c : EvaporationClock 127 := 1
    let x := paddedHistory emissionOrder paddingWire net.length net.word i
    quantumIndex emissionOrder x c f ≠ tropicalIndex 127 1 c := by
  intro c x hEq
  let σ := quantumScheduleInitial (D:=Fin 1) (Z:=Fin 126) f
  have hRound : roundedIndex 1 (by decide) emissionOrder x σ.marginalRight c = tropicalBin 127 1 1 c := by
    apply Fin.ext
    simpa only [quantumIndex,indexOne,NativeRows.quantumIndex,tropicalIndex,tropicalBin,Nat.mul_one]
      using congrArg Fin.val hEq
  have hUpper := (native_index_eq_purity_iff 1 (by decide) emissionOrder x σ
    (quantumScheduleInitial_pure f) c).mp hRound
  change nativePrefixPurity firstCut emissionOrder x 1 σ.marginalRight ≤ purityThreshold 1 1 at hUpper
  exact (first_near_word_purity net i hi σ.marginalRight (quantum_initial_first_purity f)).not_ge hUpper

private theorem event_positive_of_witness {X : Type*} [Fintype X] (μ : FiniteLaw X)
    (P : X → Prop) (x : X) (hMass : 0 < μ.mass x) (hP : P x) : 0 < eventMass μ P := by
  classical
  unfold eventMass
  apply hMass.trans_le
  simpa only [if_pos hP] using (Finset.single_le_sum (f := fun z => if P z then μ.mass z else 0)
    (fun z _ => by dsimp only; split_ifs; exacts [μ.nonneg z, le_rfl]) (Finset.mem_univ x))

/-- Positive mismatch on the actual finite 127-wire classical law with its
original independent uniform clock and original catalogue. -/
theorem selected_classical_exact_mismatch (net : Source) :
    let μ := classicalLaw emissionOrder (selectedLaw emissionOrder paddingWire net)
      (FiniteLaw.uniform _) (FiniteLaw.uniform _)
    0 < TV (classicalJoint emissionOrder μ) (classicalCandidate emissionOrder μ) := by
  classical
  intro μ
  rw [← classical_weighted_eq_jointTV, classical_weighted_eq_mismatch]
  obtain ⟨i,hi,hx⟩ := near_word_positive_history net
  let x := paddedHistory emissionOrder paddingWire net.length net.word i
  let l : CCatalog := (fun _ => false, fun _ => false)
  let h : ClassicalHost emissionOrder _ := (0,x,l)
  have hMass : 0 < μ.mass h := by
    change 0 < (classicalLaw emissionOrder (selectedLaw emissionOrder paddingWire net)
      (FiniteLaw.uniform _) (FiniteLaw.uniform _)).mass h
    rw [classical_mass]
    exact mul_pos (inv_pos.mpr (by norm_num)) (mul_pos hx (inv_pos.mpr (by norm_num)))
  have hMismatch : classicalObservation emissionOrder (scheduleMicroNext h) ≠
      islandNext 0 (classicalObservation emissionOrder h) := by
    intro eq
    have hSecond := congrArg Prod.snd eq
    apply first_classical_near_word_mismatch net i hi l
    exact hSecond
  exact event_positive_of_witness μ _ h hMass hMismatch

/-- Positive mismatch also holds on the actual finite Bell-diary source,
with its original inaccessible reference and the same native history law. -/
theorem selected_quantum_exact_mismatch (net : Source) :
    let μ := quantumLaw emissionOrder (selectedLaw emissionOrder paddingWire net)
      (FiniteLaw.uniform _) (FiniteLaw.uniform _)
    0 < TV (quantumJoint emissionOrder μ) (quantumCandidate emissionOrder μ) := by
  classical
  intro μ
  rw [← quantum_weighted_eq_jointTV, quantum_weighted_eq_mismatch]
  obtain ⟨i,hi,hx⟩ := near_word_positive_history net
  let x := paddedHistory emissionOrder paddingWire net.length net.word i
  let f : QCatalog := fun _ => false
  let h : QuantumHost emissionOrder _ := (0,x,f)
  have hMass : 0 < μ.mass h := by
    change 0 < (quantumLaw emissionOrder (selectedLaw emissionOrder paddingWire net)
      (FiniteLaw.uniform _) (FiniteLaw.uniform _)).mass h
    rw [quantum_mass]
    exact mul_pos (inv_pos.mpr (by norm_num)) (mul_pos hx (inv_pos.mpr (by norm_num)))
  have hMismatch : quantumObservation emissionOrder (scheduleMicroNext h) ≠
      islandNext 1 (quantumObservation emissionOrder h) := by
    intro eq
    have hSecond := congrArg Prod.snd eq
    apply first_quantum_near_word_mismatch net i hi f
    exact hSecond
  exact event_positive_of_witness μ _ h hMass hMismatch

private theorem supported_row_mismatch {Y : Type*} [Fintype Y]
    (μ : FiniteLaw Y) (actual candidate : Y → FiniteLaw Y)
    (hpos : 0 < ∑ y, μ.mass y * TV (actual y) (candidate y)) :
    ∃ y, 0 < μ.mass y ∧ actual y ≠ candidate y := by
  classical
  by_contra! h
  have hzero : (∑ y, μ.mass y * TV (actual y) (candidate y)) = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    by_cases hm : 0 < μ.mass y
    · simp [h y hm, TV]
    · have hMass := le_antisymm (le_of_not_gt hm) (μ.nonneg y)
      simp [hMass]
  exact hpos.ne' hzero

theorem selected_classical_supported_row_failure (net : Source) :
    let μ := classicalLaw emissionOrder (selectedLaw emissionOrder paddingWire net)
      (FiniteLaw.uniform _) (FiniteLaw.uniform _)
    ∃ y, 0 < (μ.push (classicalObservation emissionOrder)).mass y ∧
      classicalRow emissionOrder μ y ≠ islandKernel 0 y := by
  classical
  intro μ
  have hpos := selected_classical_exact_mismatch net
  change 0 < TV (classicalJoint emissionOrder μ) (classicalCandidate emissionOrder μ) at hpos
  rw [← classical_weighted_eq_jointTV] at hpos
  exact supported_row_mismatch _ _ _ hpos

theorem selected_quantum_supported_row_failure (net : Source) :
    let μ := quantumLaw emissionOrder (selectedLaw emissionOrder paddingWire net)
      (FiniteLaw.uniform _) (FiniteLaw.uniform _)
    ∃ y, 0 < (μ.push (quantumObservation emissionOrder)).mass y ∧
      quantumRow emissionOrder μ y ≠ islandKernel 1 y := by
  classical
  intro μ
  have hpos := selected_quantum_exact_mismatch net
  change 0 < TV (quantumJoint emissionOrder μ) (quantumCandidate emissionOrder μ) at hpos
  rw [← quantum_weighted_eq_jointTV] at hpos
  exact supported_row_mismatch _ _ _ hpos

#print axioms selected_classical_exact_mismatch
#print axioms selected_quantum_exact_mismatch
#print axioms selected_classical_supported_row_failure
#print axioms selected_quantum_supported_row_failure

end SixBirdsBH.Closure.Approximate.SelectedEntropy127
