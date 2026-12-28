import SixBirdsBH.Decoding.Counting.CNOT
import SixBirdsBH.Decoding.Counting.RunBridge

/-! Literal SAME-code reduction from the ORIGINAL formation-purified average,
after the declared p-inverse source encoding, to every native counted catalog
row. Code/ancilla/output conventions are unchanged. This gives only coherent
success INCLUDED IN basis success; it does not identify their fibers. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix
namespace SixBirdsBH.Decoding.Counting.Reduction
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.Counting.Core SixBirdsBH.Decoding.Counting.NativeZero
open SixBirdsBH.Decoding.Counting.Source SixBirdsBH.Decoding.Counting.NativeCount
open SixBirdsBH.Decoding.Counting.Reference SixBirdsBH.Decoding.Counting.RunBridge
open SixBirdsBH.Decoding.Counting.Formation SixBirdsBH.Decoding.Counting.Fidelity

abbrev Formation := Unit → Bool

def bareAverage : Density (R × A) :=
  (terminalPurifiedInput idle).reindex (Equiv.prodCongr (Equiv.refl _) physicalBasisChart)

def averageReference (p : Label) : Density (R × A) :=
  ((reindexFamily (encoder p)).withReference R).apply bareAverage

theorem original_conditioned_reference_chart (f : Formation) :
    (terminalConditionedQuantum idle f).reindex
      (Equiv.prodCongr (Equiv.refl _) physicalBasisChart)=bareReference f := by
  rw [terminalConditionedQuantum,terminal_joint_return,idle_all_joint,density_reindex_trans]
  rfl

theorem original_average_matrix : bareAverage.matrix=
    ∑ f : Formation, ((1/2 : ℝ) : ℂ) • (bareReference f).matrix := by
  have hbase : (terminalPurifiedInput idle).matrix=
      ∑ f : Formation, ((1/2 : ℝ) : ℂ) • (terminalConditionedQuantum idle f).matrix := by
    rw [terminal_purified_input_average,←Finset.smul_sum]
    congr 1
    norm_num [Formation,Fintype.card_fun]
  ext a b
  change (terminalPurifiedInput idle).matrix
    ((Equiv.prodCongr (Equiv.refl _) physicalBasisChart).symm a)
    ((Equiv.prodCongr (Equiv.refl _) physicalBasisChart).symm b)=_
  rw [hbase]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro f _
  exact congrArg (fun rho : Density (R × A) => ((1/2 : ℝ) : ℂ)*rho.matrix a b)
    (original_conditioned_reference_chart f)

theorem actual_average_source_matrix (p : Label) : (averageReference p).matrix=
    ∑ f : Formation, ((1/2 : ℝ) : ℂ) •
      (((sourceChannel p f).withReference R).apply (bellDensity R)).matrix := by
  have h := channel_transports_mixture
    ((reindexFamily (encoder p)).withReference R) bareAverage bareReference
    (fun _ : Formation => (1/2 : ℝ)) original_average_matrix
  simpa only [averageReference,←source_reference_encoder_return,before_after_source_diagram] using h

/-- An actual basis-input chart of the constructed complete source channel. -/
def sourceBasisChart (p : Label) (d : R) (f : Formation) : A :=
  encoder p (physicalBasisChart ((sumBasisEquiv Unit (Unit ⊕ Fin 0)).symm
    (d,flagWord (formationFlags (Z:=Fin 0) f))))

theorem source_channel_basis (p : Label) (d : R) (f : Formation) :
    (sourceChannel p f).apply (basisState d)=basisState (sourceBasisChart p d f) := by
  rw [sourceChannel,KrausFamily.comp_apply,KrausFamily.comp_apply,diaryPreparationChannel,
    actual_append_basis,SixBirdsBH.Access.IslandGrowth.reindex_basis_return,
    SixBirdsBH.Access.IslandGrowth.reindex_basis_return]
  rfl

theorem source_chart_catalog (p : Label) (z : Fin 4) :
    sourceBasisChart p (flagWord (fun _ : Unit => bit0 z)) (fun _ => bit1 z)=
      catalogWord (p.symm z) := by
  have h := actual_source_basis_chart p z
  rw [source_channel_basis,actual_encoded_source_return] at h
  exact basisState_injective h

/-- Actual uniform formation weights have full support, including both
formation values. No averaged response is silently specialized. -/
theorem actual_uniform_formation_weights :
    (∑ _ : Formation,(1/2 : ℝ))=1 ∧ ∀ _ : Formation,(0 : ℝ)<1/2 := by
  constructor
  · norm_num [Formation,Fintype.card_fun]
  · intro f; norm_num

theorem actual_average_unit_fidelity_basis_correct {a d : Nat} (p : Label)
    (c : QuantumCode Bool Unit a d)
    (hf : quantumBellFidelity (quantumCodeRun c (averageReference p))=1) : BasisCorrect p c := by
  intro z
  have h := same_code_averaged_source_catalogue (sourceChannel p) c (averageReference p)
    (fun _ : Formation => (1/2 : ℝ)) (fun _ => by norm_num)
    actual_uniform_formation_weights.1 (actual_average_source_matrix p) hf
    (sourceBasisChart p) (source_channel_basis p)
    (fun _ => bit1 z) (by norm_num) (zeroWord Unit) (flagWord (fun _ : Unit => bit0 z))
  rw [source_chart_catalog] at h
  rw [actual_encoded_source_return,basisState_tensor]
  exact h

theorem actual_zero_tolerance_basis_correct {a d : Nat} (p : Label)
    (c : QuantumCode Bool Unit a d)
    (hf : QuantumApproxSuccess (averageReference p) c 0) : BasisCorrect p c := by
  apply actual_average_unit_fidelity_basis_correct p c
  have he := (quantum_zero_tolerance_iff_exact (averageReference p) c).mp hf
  rw [he,quantum_bell_fidelity_one]

def coherentZeroLabels : Finset Label := allLabels.filter
  (fun p => ∃ c : QuantumCode Bool Unit 0 0, QuantumApproxSuccess (averageReference p) c 0)

theorem actual_coherent_labels_subset_basis : coherentZeroLabels⊆successfulNativeLabels := by
  intro p hp
  obtain ⟨hp,⟨c,hc⟩⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hp,c,actual_zero_tolerance_basis_correct p c hc⟩

/-- Necessary-condition upper bound ONLY; classical targets do not determine
coherent status of their multiple physical encoders. -/
theorem actual_coherent_label_fraction_bound :
    (coherentZeroLabels.card : ℚ)/allLabels.card≤1/3 := by
  have h := Finset.card_le_card actual_coherent_labels_subset_basis
  rw [actual_native_label_count] at h
  rw [reversible_labels_count]
  have hq : (coherentZeroLabels.card : ℚ)≤8 := by exact_mod_cast h
  linarith

/-- A real coherent existence witness on the ORIGINAL averaged parity source,
using the same literal CNOT code as every conditioned formation component. -/
theorem original_averaged_parity_positive : QuantumExactSuccess
    (averageReference parityLabel) SixBirdsBH.Decoding.Counting.CNOT.code := by
  have hm : (averageReference parityLabel).matrix=
      (Fintype.card Formation : ℂ)⁻¹ • ∑ f : Formation,(sourceReference parityLabel f).matrix := by
    rw [actual_average_source_matrix,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [←before_after_source_diagram]
    congr 1
    norm_num [Formation,Fintype.card_fun]
  exact quantum_code_uniform_return SixBirdsBH.Decoding.Counting.CNOT.code
    (averageReference parityLabel) (sourceReference parityLabel) hm
    SixBirdsBH.Decoding.Counting.CNOT.original_parity_coherent_positive

theorem original_averaged_parity_zero_failure (c : QuantumCode Bool Unit 0 0) :
    ¬QuantumApproxSuccess (averageReference parityLabel) c 0 := by
  intro hc
  exact original_parity_source_zero_failure c (actual_zero_tolerance_basis_correct parityLabel c hc)

/-- Nonvacuous finite over-budget witness: no native zero-budget decoder,
with an actual one-CNOT exact decoder. No asymptotic hardness conclusion. -/
theorem original_parity_over_budget_with_existence :
    (¬∃ c : QuantumCode Bool Unit 0 0, QuantumApproxSuccess (averageReference parityLabel) c 0) ∧
    ∃ c : QuantumCode Bool Unit 0 1, QuantumExactSuccess (averageReference parityLabel) c := by
  refine ⟨?_,SixBirdsBH.Decoding.Counting.CNOT.code,original_averaged_parity_positive⟩
  rintro ⟨c,hc⟩
  exact original_averaged_parity_zero_failure c hc

#print axioms original_conditioned_reference_chart
#print axioms original_average_matrix
#print axioms actual_average_source_matrix
#print axioms source_channel_basis
#print axioms source_chart_catalog
#print axioms actual_uniform_formation_weights
#print axioms actual_average_unit_fidelity_basis_correct
#print axioms actual_zero_tolerance_basis_correct
#print axioms actual_coherent_labels_subset_basis
#print axioms actual_coherent_label_fraction_bound
#print axioms original_averaged_parity_positive
#print axioms original_averaged_parity_zero_failure
#print axioms original_parity_over_budget_with_existence
end SixBirdsBH.Decoding.Counting.Reduction
