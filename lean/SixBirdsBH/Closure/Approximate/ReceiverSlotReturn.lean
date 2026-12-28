import SixBirdsBH.Closure.Approximate.ReceiverFit
import SixBirdsBH.Closure.Approximate.ReceiverFineEffect

noncomputable section
namespace SixBirdsBH.Closure.Approximate.ReceiverClock
open Filter Set Real
open scoped Topology ContDiff
set_option maxHeartbeats 1300000
variable {M T t x y s V w u v d : ℝ}

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Prediction
open SixBirdsBH.Recovery SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Replica.Gravitational
open NativeLaw SelectedEntropy127 PolarReceiverAlignment PolarReceiverSpectrum
  PolarReceiverChannel PolarReceiverMetric PolarReceiverCalibration PolarReceiverNativeSynth ReceiverNumericCap
open scoped Matrix Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600

def score {R : Type} [Fintype R] [DecidableEq R]
    (X : CMatrix ((FirstCell × Inside) × R) ((FirstCell × Inside) × R)) :=
  ((read ⊗ₖ (1 : CMatrix R R)) * X).trace.re

def budget := receiverGateCap 126 (1/1024)

/-- Actual clocks, calibrated letters, all original work
branches, and the complete read on that same word. The
lamp error is precisely the separate stipulated allowance. -/
theorem selected (hm : 0 < M) (h : ℝ) (C : ℕ)
    {L : ℕ} (x : History emissionOrder L) :
    let N := pad budget C
    ∃ out : List (NativeLetter (ReceiverWorkSpace 126)),
      out.length ≤ budget ∧ bohrNativeTCount out ≤ budget ∧
      out.length + 130 + C + 16 < N ∧
      Paid (W:=ReceiverWorkSpace 126) M h N ∧
      run out = nativeListMatrix out ∧
      (∀ w, (receiver256Kraus out).op w =
        ((receiverWorkDiscardKraus 126).op w * run out *
          receiverCleanPrepMatrix 126).submatrix insideBasisEquiv insideBasisEquiv) ∧
      (entranceDefect x ≤ 1/64 →
        ∀ {R : Type} [Fintype R] [DecidableEq R] (ρ : Density (Diary × R)),
          767/1024 ≤ score (receiver256Output x out ρ.matrix) ∧
          ∀ σ, |score (R:=R) σ - score (receiver256Output x out ρ.matrix)| ≤ 1/1024 →
            383/512 ≤ score σ ∧ (7:ℝ)/10 < 383/512) := by
  intro N
  obtain ⟨out,hl,ht,_,_,hp⟩ := calibrated_receiver_explicit_cap_127.2.2 x
  obtain ⟨hk,hd,he⟩ := fits hm h budget C out hl
  refine ⟨out,hl,ht,hk,hd,he,fun w => ?_,?_⟩
  · rw [he]
    rfl
  · intro hx R _ _ ρ
    simp only [score,entered]
    exact hp hx ρ

#print axioms selected
end SixBirdsBH.Closure.Approximate.ReceiverClock
