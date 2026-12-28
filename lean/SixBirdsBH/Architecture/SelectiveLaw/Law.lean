import SixBirdsBH.Architecture.SelectiveTomography.Bill
import SixBirdsBH.Architecture.NativeReferenceAcquisition.Effect

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Architecture.SelectiveLaw
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Access SixBirdsBH.Architecture
open SixBirdsBH.Architecture.NativeTomography SixBirdsBH.Architecture.NativeReferenceAcquisition
open SixBirdsBH.Architecture.SelectiveTomography
set_option maxHeartbeats 2200000
variable {W R : Type*} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]

/-- Actual all-column Gram of the literal selective program, including A empty. -/
theorem selective_history_effect (A : Finset W) (s : Selected A → Fin 4)
    (h : MultiHistory (selectiveWord A s)) :
    ((multiProgram (selectiveWord A s)).op h ())ᴴ*(multiProgram (selectiveWord A s)).op h ()=
      (pullbackPOVM (outputFamily A) (tomographyPOVM s)).effect (selectiveOutcome A s h) := by
  apply relocate_injective (outputChart A)
  rw [relocate_mul,relocate_adjoint,selective_program_operator,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul,native_history_effect]
  have ho : nativeOutcome s (localHistory A s h)=selectiveOutcome A s h := by
    simp [localHistory]
  change (tomographyPOVM s).effect (nativeOutcome s (localHistory A s h)) ⊗ₖ
    (1 : CMatrix (Basis (Unselected A)) _)=_
  rw [ho]
  exact (trace_pullback_chart (outputChart A) (tomographyPOVM s) _).symm

theorem selective_probability (A : Finset W) (s : Selected A → Fin 4)
    (ρ : Density (Basis W)) (h : MultiHistory (selectiveWord A s)) :
    (multiProgram (selectiveWord A s)).probability h ρ=
      outcomeProbability (tomographyPOVM s) (selectiveOutcome A s h) (fewBodyDensity A ρ) := by
  change _=outcomeProbability (tomographyPOVM s) _ ((outputFamily A).apply ρ)
  rw [← pullback_probability]
  unfold Instrument.probability Instrument.branch krausMap
  simp only [Fintype.sum_unique]
  rw [Matrix.trace_mul_cycle,selective_history_effect]
  rfl

/-- Constructed from the actual native history law and its output bijection,
not assigned tomography probabilities or a desired marginal as a field. -/
def selectedLaw (A : Finset W) (s : Selected A → Fin 4) (ρ : Density (Basis W)) :=
  ((multiProgram (selectiveWord A s)).outcomeLaw ρ).push (selectiveOutcome A s)

theorem selected_law_mass (A : Finset W) (s : Selected A → Fin 4)
    (ρ : Density (Basis W)) (b : Basis (Selected A)) :
    (selectedLaw A s ρ).mass b=outcomeProbability (tomographyPOVM s) b (fewBodyDensity A ρ) := by
  change (∑ h,if selectiveOutcome A s h=b then
    (multiProgram (selectiveWord A s)).probability h ρ else 0)=_
  simp only [Equiv.apply_eq_iff_eq_symm_apply,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [selective_probability,Equiv.apply_symm_apply]

/-- Actual correlated-reference acquisition, with source-independent setting. -/
theorem selective_reference_probability (A : Finset W) (s : Selected A → Fin 4)
    (ρ : Density (R × Basis W)) (h : MultiHistory (selectiveWord A s)) :
    ((multiProgram (selectiveWord A s)).withReference R).probability h ρ=
      outcomeProbability (tomographyPOVM s) (selectiveOutcome A s h)
        (fewBodyDensity A (localMarginal ρ)) := by
  calc
    _=outcomeProbability (referencePOVM (R:=R)
        (pullbackPOVM (outputFamily A) (tomographyPOVM s))) (selectiveOutcome A s h) ρ := by
      unfold Instrument.probability Instrument.branch krausMap
      simp only [Fintype.sum_unique]
      rw [Matrix.trace_mul_cycle]
      change (Matrix.trace ((((1 : CMatrix R R) ⊗ₖ (multiProgram (selectiveWord A s)).op h ())ᴴ*
        ((1 : CMatrix R R) ⊗ₖ (multiProgram (selectiveWord A s)).op h ()))*ρ.matrix)).re=_
      rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
        Matrix.one_mul,selective_history_effect]
      rfl
    _=outcomeProbability (pullbackPOVM (outputFamily A) (tomographyPOVM s))
        (selectiveOutcome A s h) (localMarginal ρ) := reference_povm_probability _ _ _
    _=_ := pullback_probability _ _ _ _

def referenceSelectedLaw (A : Finset W) (s : Selected A → Fin 4) (ρ : Density (R × Basis W)) :=
  (((multiProgram (selectiveWord A s)).withReference R).outcomeLaw ρ).push (selectiveOutcome A s)

theorem reference_selected_law_mass (A : Finset W) (s : Selected A → Fin 4)
    (ρ : Density (R × Basis W)) (b : Basis (Selected A)) :
    (referenceSelectedLaw A s ρ).mass b=
      outcomeProbability (tomographyPOVM s) b (fewBodyDensity A (localMarginal ρ)) := by
  change (∑ h,if selectiveOutcome A s h=b then
    ((multiProgram (selectiveWord A s)).withReference R).probability h ρ else 0)=_
  simp only [Equiv.apply_eq_iff_eq_symm_apply,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [selective_reference_probability,Equiv.apply_symm_apply]

#print axioms selective_history_effect
#print axioms selective_probability
#print axioms selected_law_mass
#print axioms selective_reference_probability
#print axioms reference_selected_law_mass
end SixBirdsBH.Architecture.SelectiveLaw
