import SixBirdsBH.Closure.Approximate.SelectedReceiver127
import SixBirdsBH.Closure.Approximate.SelectedWireOutput
import SixBirdsBH.Recovery.LogicalEncoding

/-! The zero-instruction test uses the joint Ref/one-wire marginal on the
same selected 127-qubit circuit. Its union covers every original wire and
the native class also permits fresh-zero outputs. -/
noncomputable section
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator

namespace SixBirdsBH.Closure.Approximate.SelectedZeroCode127
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Closure.SourceIndependence.ZeroCodeScope
open SixBirdsBH.Closure.SourceIndependence.OneGateScope
open SixBirdsBH.Limits.NativePurityLower SixBirdsBH.Limits.NativeWordSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open NativeLaw SelectedNativeHistory SelectedEntropy127 SelectedReferencePurity
open SelectedReferenceDefect SelectedReceiver127 SelectedWireOutput

abbrev Wires := Physical (Fin 126)
private def formation : QCatalog := fun i => Fin.elim0 i
private def renameReference := wireBasisEquiv diaryWire
private def wireOutputChart : (Basis (Fin 1) × Basis Unit) ≃ (Basis Unit × Basis Unit) :=
  Equiv.prodCongr renameReference (Equiv.refl _)
private def wireEffect : Density (Basis (Fin 1) × Basis Unit) :=
  (bellDensity (Basis Unit)).reindex wireOutputChart.symm

def zeroWireScore {L : ℕ} (x : History emissionOrder L) (w : Wires) : ℝ :=
  (Matrix.trace (wireEffect.matrix *
    (referenceMarginal emissionOrder x 1 (singletonCut w) formation).matrix)).re

/-- Every wire is tested on the same retained history, including threshold
ties in the bad event. -/
theorem selected_zero_wire_failure (net : Source) :
    eventMass (selectedLaw emissionOrder paddingWire net) (fun x =>
      ∃ w, (1/2 : ℝ) ≤ zeroWireScore x w) ≤ 28*127/(2 : ℝ)^127 := by
  let ν := selectedLaw emissionOrder paddingWire net
  have hrank : HasPureKet wireEffect :=
    (show HasPureKet (bellDensity (Basis Unit)) from ⟨_,rfl⟩).reindex _
  have hcard : Fintype.card (Basis (Fin 1) × Basis Unit) = 4 := by norm_num [Basis,Qubit]
  have hwire w : eventMass ν (fun x => (1/2 : ℝ) ≤ zeroWireScore x w) ≤ 28/(2 : ℝ)^127 := by
    have h := selected_single_wire_closed_tail net 1 (by decide) (singletonCut w)
      Fintype.card_unit (z:=1/2) (by norm_num)
    refine (eventMass_mono ν _ _ ?_).trans (h.trans (by norm_num))
    intro x hx
    have hb := pure_effect_trace_defect (referenceMarginal emissionOrder x 1 (singletonCut w) formation)
      wireEffect hrank
    rw [hcard] at hb
    change (1/2 : ℝ) ≤ referenceTraceDefect emissionOrder x 1 (singletonCut w) formation
    unfold zeroWireScore at hx
    unfold referenceTraceDefect
    norm_num at hb
    linarith
  refine (finite_union_bound ν (fun x w => (1/2 : ℝ) ≤ zeroWireScore x w)).trans ?_
  calc
    _ ≤ ∑ _ : Wires, (28/(2 : ℝ)^127) := Finset.sum_le_sum (fun w _ => hwire w)
    _ = _ := by
      norm_num [Wires,Physical,ClassicalWires]

private def evolvedSource {L : ℕ} (x : History emissionOrder L) (t : ℕ) :
    Density (Basis Wires × Basis (Fin 1)) :=
  physicalEvolution (quantumScheduleInitial (D:=Fin 1) (Z:=Fin 126) formation)
    ((nativeSampledSchedule emissionOrder x).prefixMatrix t)
    ((nativeSampledSchedule emissionOrder x).prefix_isometry t)

private def refPhysicalSource {L : ℕ} (x : History emissionOrder L) (t : ℕ) :
    Density (Basis Unit × Basis Wires) :=
  (evolvedSource x t).reindex ((Equiv.prodComm _ _).trans (Equiv.prodCongr renameReference (Equiv.refl _)))

private theorem physical_source_persistent {L : ℕ} (x : History emissionOrder L) (t : ℕ) (ht : 0 < t) :
    refPhysicalSource x t = refPhysicalSource x 1 := by
  have hp (s : ℕ) (hs : 0 < s) :
      (nativeSampledSchedule emissionOrder x).prefixMatrix s = nativeWordMatrix x.1 := by
    rw [native_sampled_positive_prefix emissionOrder x s hs]
    have hempty : nativeTailPrefix emissionOrder x.2 s = [] := by
      unfold nativeTailPrefix
      apply List.flatMap_eq_nil_iff.mpr
      intro c _
      simp
    have h1 : nativeListMatrix ([] : List (NativeLetter Wires)) = 1 := rfl
    rw [hempty,h1,Matrix.one_mul]
  apply density_ext
  simp only [refPhysicalSource,evolvedSource,physicalEvolution,Density.reindex,Density.encode,
    hp t ht,hp 1 (by decide)]

private theorem radiation_cut_return {L : ℕ} (x : History emissionOrder L) (c : EvaporationClock 127) :
    radiationSource emissionOrder x c =
      ((refPhysicalSource x c.val).reindex
        (referenceTraceChart (Basis Unit) (cutBasisEquiv (physicalCut emissionOrder c.val)))).marginalRight := by
  unfold radiationSource refPhysicalSource
  rw [← density_marginal_reindex_prod _
    (Equiv.prodCongr (wireBasisEquiv diaryWire) (Equiv.refl _)) (Equiv.refl _)]
  rw [density_reindex_trans,density_reindex_trans]
  rfl

private theorem wire_score_return {L : ℕ} (x : History emissionOrder L) (w : Wires) :
    quantumBellFidelity (physicalOutput w (refPhysicalSource x 1)) = zeroWireScore x w := by
  have hs : physicalOutput w (refPhysicalSource x 1) =
      (referenceMarginal emissionOrder x 1 (singletonCut w) formation).reindex wireOutputChart := by
    rw [physical_output_trace,← singleton_basis_chart,refPhysicalSource,density_reindex_trans]
    unfold referenceMarginal
    rw [← density_marginal_reindex_prod _ wireOutputChart (Equiv.refl _),density_reindex_trans]
    rfl
  rw [hs]
  unfold quantumBellFidelity zeroWireScore
  let ρ := referenceMarginal emissionOrder x 1 (singletonCut w) formation
  change (Matrix.trace ((bellDensity (Basis Unit)).matrix * relocate wireOutputChart ρ.matrix)).re =
    (Matrix.trace (relocate wireOutputChart.symm (bellDensity (Basis Unit)).matrix * ρ.matrix)).re
  let B := (bellDensity (Basis Unit)).matrix
  have he : relocate wireOutputChart (relocate wireOutputChart.symm B) = B := by
    rw [relocate_trans,Equiv.symm_trans_self]
    rfl
  calc
    _ = (Matrix.trace (relocate wireOutputChart
        (relocate wireOutputChart.symm B * ρ.matrix))).re := by rw [relocate_mul,he]
    _ = _ := by rw [relocate_trace]

private theorem reference_flat {L : ℕ} (x : History emissionOrder L) (c : EvaporationClock 127) :
    (radiationSource emissionOrder x c).marginalRight = maximallyMixed (Basis Unit) := by
  let P := (nativeSampledSchedule emissionOrder x).prefixMatrix c.val
  let hP := (nativeSampledSchedule emissionOrder x).prefix_isometry c.val
  let C := (diaryPreparationChannel (D:=Fin 1) (Z:=Fin 126) formation).comp (isometryFamily P hP)
  have hsource : ((C.withReference (Basis (Fin 1))).apply (bellDensity (Basis (Fin 1)))) =
      (evolvedSource x c.val).reindex (Equiv.prodComm _ _) := by
    unfold C
    rw [KrausFamily.comp_reference_apply,diaryPreparationChannel_choi,isometryFamily_reference]
    unfold evolvedSource physicalEvolution
    rw [density_reindex_encode]
    apply density_ext
    simp only [Density.encode]
    rw [physical_unitary_swap]
  have hc := quantum_reference_marginal C (bellDensity (Basis (Fin 1)))
  rw [hsource,bellDensity_marginal] at hc
  have hr : (refPhysicalSource x c.val).marginalRight = maximallyMixed (Basis Unit) := by
    rw [refPhysicalSource,← density_reindex_trans,density_marginal_reindex_prod,hc]
    apply density_ext
    ext i j
    simp [Density.reindex,maximallyMixed,Matrix.diagonal_apply,Fintype.card_congr renameReference]
  have ht := quantum_reference_marginal
    (traceFamily (cutBasisEquiv (physicalCut emissionOrder c.val))) (refPhysicalSource x c.val)
  rw [traceFamily_reference,← radiation_cut_return] at ht
  exact ht.trans hr

/-- The good event excludes every depth-zero native approximation at every
clock, including arbitrary fresh counts and selectors. At clock zero no
original physical wire has yet entered the radiation. -/
theorem selected_zero_code_exclusion {L : ℕ} (x : History emissionOrder L)
    (good : ¬∃ w, (1/2 : ℝ) ≤ zeroWireScore x w) (c : EvaporationClock 127)
    (cap : ℕ) {θ : ℝ} (hθ : θ < 1/3) :
    ¬QuantumApproxAt (radiationSource emissionOrder x c) cap 0 θ := by
  refine NativeStatus.no_zero_approx _ (reference_flat x c) (1/2) θ (by norm_num) ?_
    (by linarith)
  intro q
  have ht : 0 < c.val := lt_of_le_of_lt (Nat.zero_le _) q.property
  rw [radiation_cut_return,physical_output_after_cut,physical_source_persistent x c.val ht,
    wire_score_return]
  exact (lt_of_not_ge (fun h => good ⟨_,h⟩)).le

/-- The actual native depth-zero success event is contained in the one-word
bad-wire event, even with access and fresh count chosen after the draw. -/
theorem selected_zero_code_failure (net : Source) :
    eventMass (selectedLaw emissionOrder paddingWire net) (fun x =>
      ∃ (c : EvaporationClock 127) (cap : ℕ) (θ : ℝ), θ < 1/3 ∧
        QuantumApproxAt (radiationSource emissionOrder x c) cap 0 θ) ≤ 28*127/(2 : ℝ)^127 := by
  refine (eventMass_mono _ _ _ ?_).trans (selected_zero_wire_failure net)
  intro x h
  by_contra good
  obtain ⟨c,cap,θ,hθ,hCode⟩ := h
  exact selected_zero_code_exclusion x good c cap hθ hCode

#print axioms selected_zero_wire_failure
#print axioms selected_zero_code_exclusion
#print axioms selected_zero_code_failure

end SixBirdsBH.Closure.Approximate.SelectedZeroCode127
