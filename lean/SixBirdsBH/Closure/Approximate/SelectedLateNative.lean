import SixBirdsBH.Closure.Approximate.LateNativeDecoder
import Mathlib.Analysis.Real.Pi.Bounds

/-! Return the late-cut probability to charged gate-only recovery on one
retained word. All proper nested access sets use the actual physical cut. -/
noncomputable section

namespace SixBirdsBH.Closure.Approximate.SelectedLateNative
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Decoding SixBirdsBH.Decoding.CoherentCircuit SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Limits.NativeEscapeBudget (zeroFlags)
open NativeLaw SelectedNativeHistory SelectedLateDefect SelectedLateRecovery LateNativeDecoder
open SelectedReferenceDefect SelectedReferencePurity

variable {h : ℕ} (order : Physical (Fin (2*h)) ≃ Fin (2*h+1))

/-- The good late-cut event supplies an actual gate-only code on the first
`s` physical wires. Four fresh zeros and bounded length are part of its type.
The decoder's Bell fidelity is at least seven eighths. -/
theorem selected_late_native_bell {L : ℕ} (x : History order L) (w s t : ℕ)
    (hs : h+1+w ≤ s) (hs' : s < 2*h+1) (ht : 0 < t)
    (hg : ¬lateDefectFailure order w x) :
    ∃ c : Code (Radiation order s) (Fin 1) 4 (decoderDepth (Radiation order s)),
      c.val.1.1.val = 4 ∧ (7/8:ℝ) ≤ quantumBellFidelity
        (run c (referenceMarginal order x t (physicalCut order s) (zeroFlags _))) := by
  have hd : referenceDecouplingDist order x t (physicalCut order s) (zeroFlags _) ≤ 1/16 := by
    rw [late_defect_same_word order x s t ht]
    apply le_of_not_gt
    intro hb
    apply hg
    let k : Fin (2*h+1-(h+1+w)) := ⟨s-(h+1+w),by omega⟩
    refine ⟨k,?_⟩
    have he : h+1+w+k.val = s := by dsimp [k]; omega
    change (1/16:ℝ) < referenceDecouplingDist order x 1 (physicalCut order (h+1+w+k.val)) (zeroFlags _)
    rwa [he]
  obtain ⟨chart,U,hF⟩ := selected_late_polar_fidelity order x s t (by omega) hs'.le hd
  exact native_polar_decoder chart U (referenceMarginal order x t (physicalCut order s) (zeroFlags _)) hF

/-- The late profile's actual native approximation uses its original
squared Bell criterion at tolerance `π/10`. -/
theorem selected_late_native_target {L : ℕ} (x : History order L) (w s t : ℕ)
    (hs : h+1+w ≤ s) (hs' : s < 2*h+1) (ht : 0 < t)
    (hg : ¬lateDefectFailure order w x) :
    ∃ c : Code (Radiation order s) (Fin 1) 4 (decoderDepth (Radiation order s)),
      c.val.1.1.val = 4 ∧ ApproxSuccess c
        (referenceMarginal order x t (physicalCut order s) (zeroFlags _)) (Real.pi/10) := by
  obtain ⟨c,hc,hF⟩ := selected_late_native_bell order x w s t hs hs' ht hg
  refine ⟨c,hc,(approx_success_iff _ _ _).mpr ⟨by positivity,by linarith [Real.pi_lt_four],?_⟩⟩
  exact (by linarith [Real.pi_gt_three] : 1-Real.pi/10 ≤ (7/8:ℝ)).trans hF

/-- Probability of the absence of a paid native decoder on any proper
admissible nested cut of the same original selected word. -/
theorem selected_late_native_failure (q : Physical (Fin (2*h)))
    (net : SelectedExactRecovery.Source (2*h)) (w : ℕ) :
    eventMass (selectedLaw order q net) (fun x => ∃ s t : ℕ, h+1+w ≤ s ∧ s < 2*h+1 ∧ 0 < t ∧ t ≤ s ∧
      ¬∃ c : Code (Radiation order s) (Fin 1) 4 (decoderDepth (Radiation order s)),
        c.val.1.1.val = 4 ∧ ApproxSuccess c
          (referenceMarginal order x t (physicalCut order s) (zeroFlags _)) (Real.pi/10)) ≤
        min 1 (256/(4:ℝ)^w + 192/(2:ℝ)^(h+1+w)) := by
  refine (eventMass_mono _ _ (lateDefectFailure order w) ?_).trans (selected_late_defect_failure order q net w)
  rintro x ⟨s,t,hs,hs',ht,_,hn⟩
  by_contra hd
  exact hn (selected_late_native_target order x w s t hs hs' ht hd)

#print axioms selected_late_native_bell
#print axioms selected_late_native_target
#print axioms selected_late_native_failure

end SixBirdsBH.Closure.Approximate.SelectedLateNative
