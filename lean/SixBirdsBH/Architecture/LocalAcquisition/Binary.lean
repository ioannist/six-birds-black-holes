import SixBirdsBH.Architecture.FewBodyProfile
import SixBirdsBH.Recovery.PullbackPOVM

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Architecture.LocalAcquisition
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Architecture SixBirdsBH.Access
set_option maxHeartbeats 1200000

variable {I O : Type*} [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O]

/-- Binary event of a complete test. The false branch includes every other
outcome; this is a complete measurement, never postselection. -/
def binaryEventPOVM (M : FinitePOVM I O) (target : O) : FinitePOVM I Bool where
  effect flag := if flag then M.effect target else
    ∑ h : O, if h=target then 0 else M.effect h
  positive flag := by
    cases flag
    · apply Matrix.posSemidef_sum
      intro h _
      split_ifs
      · exact Matrix.PosSemidef.zero
      · exact M.positive h
    · exact M.positive target
  complete := by
    rw [Fintype.sum_bool]
    change M.effect target+(∑ h : O, if h=target then 0 else M.effect h)=1
    rw [add_comm]
    have hs : (∑ h : O, if h=target then 0 else M.effect h)+M.effect target = ∑ h : O, M.effect h := by
      calc
        _ = (∑ h : O, if h=target then 0 else M.effect h)+
            (∑ h : O, if h=target then M.effect h else 0) := by simp
        _ = ∑ h : O, ((if h=target then 0 else M.effect h)+
            (if h=target then M.effect h else 0)) := (Finset.sum_add_distrib).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro h _
          by_cases hh : h=target <;> simp [hh]
    rw [hs,M.complete]

theorem binary_event_true (M : FinitePOVM I O) (target : O) (ρ : Density I) :
    outcomeProbability (binaryEventPOVM M target) true ρ=outcomeProbability M target ρ := rfl

theorem binary_event_effect_sum (M : FinitePOVM I O) (target : O) :
    (binaryEventPOVM M target).effect false+(binaryEventPOVM M target).effect true=1 := by
  simpa only [Fintype.sum_bool,add_comm] using (binaryEventPOVM M target).complete

theorem binary_event_probability_sum (M : FinitePOVM I Bool) (ρ : Density I) :
    outcomeProbability M false ρ+outcomeProbability M true ρ=1 := by
  unfold outcomeProbability
  rw [← Complex.add_re,← Matrix.trace_add,← Matrix.add_mul]
  have hc : M.effect false+M.effect true=1 := by
    simpa only [Fintype.sum_bool,add_comm] using M.complete
  rw [hc,Matrix.one_mul,ρ.trace_one]
  rfl

variable {W : Type*} [Fintype W] [DecidableEq W] {k : ℕ}

/-- Only actual current radiation is the input W. The selected-subset channel
is explicitly applied before the existing complete local tomography test. -/
def localBinaryPOVM (p : LocalProbe W k) : FinitePOVM (Basis W) Bool :=
  pullbackPOVM (SixBirdsBH.Decoding.outputFamily p.1.val)
    (binaryEventPOVM (tomographyPOVM p.2.1) p.2.2)

theorem local_binary_true (p : LocalProbe W k) (ρ : Density (Basis W)) :
    outcomeProbability (localBinaryPOVM p) true ρ=localProbeProbability p ρ := by
  rw [localBinaryPOVM,pullback_probability,binary_event_true]
  rfl

theorem local_binary_false (p : LocalProbe W k) (ρ : Density (Basis W)) :
    outcomeProbability (localBinaryPOVM p) false ρ=1-localProbeProbability p ρ := by
  have h := binary_event_probability_sum (localBinaryPOVM p) ρ
  rw [local_binary_true] at h
  linarith

end SixBirdsBH.Architecture.LocalAcquisition
#print axioms SixBirdsBH.Architecture.LocalAcquisition.binary_event_true
#print axioms SixBirdsBH.Architecture.LocalAcquisition.binary_event_effect_sum
#print axioms SixBirdsBH.Architecture.LocalAcquisition.binary_event_probability_sum
#print axioms SixBirdsBH.Architecture.LocalAcquisition.local_binary_true
#print axioms SixBirdsBH.Architecture.LocalAcquisition.local_binary_false
