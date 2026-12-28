import SixBirdsBH.Evaporation.GeometricFrontier.Return4
import SixBirdsBH.Prediction.EntropyAmbiguity.Source.Cut

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Prediction.EntropyAmbiguity.Source
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Evaporation.GeometricFrontier

def originalZeroInput4 : Density (Basis OriginalP4 × Basis (Fin 0)) :=
  classicalScheduleInitial (Z:=OriginalZ4) (fun _=>false) (fun _=>false)

def numericOriginalCut4 (t : ℕ) : Basis (Fin 4) ≃
    (Basis (Radiation originalOrder4 t) × Basis (Hole originalOrder4 t)) :=
  (wireBasisEquiv originalOrder4).symm.trans (cutBasisEquiv (physicalCut originalOrder4 t))

theorem original_zero_input4 : originalZeroInput4 =
    (basisState (zeroWord OriginalP4)).tensor (basisState (zeroWord (Fin 0))) := by
  have hf : flagWord (classicalFlags (Z:=OriginalZ4) (fun _ : OriginalD=>false)
      (fun _ : OriginalF=>false))=zeroWord OriginalP4 := by
    funext q
    rcases q with d|f|z <;> rfl
  unfold originalZeroInput4 classicalScheduleInitial classicalConditioned
  rw [hf]

theorem numeric_original_cut4_apply (t : ℕ) (x : Basis (Fin 4)) :
    numericOriginalCut4 t x =
      ((fun r=>x (originalOrder4 r.val)),fun h=>x (originalOrder4 h.val)) := by
  rfl

/-- Full actual original radiation marginal, through its constructed physical
chart. The environment Fin0 is retained until the owned product trace law. -/
theorem original_zero_radiation4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ) :
    ((originalNetworkSchedule4 w0 wL wR).atCut originalZeroInput4 t).marginalRight =
      ((circuitZeroDensity (prefixWord4 w0 wL wR t)).reindex (numericOriginalCut4 t)).marginalRight := by
  rw [original_zero_input4,LegalSchedule.product_radiation_marginal]
  let τ := (basisState (zeroWord OriginalP4)).encode
    ((originalNetworkSchedule4 w0 wL wR).cumulative t)
    ((originalNetworkSchedule4 w0 wL wR).cumulative_isClifford t).1
  have hτ : τ.reindex (wireBasisEquiv originalOrder4) = circuitZeroDensity (prefixWord4 w0 wL wR t) := by
    unfold τ
    rw [density_reindex_encode,basisState_reindex]
    apply density_ext
    change relocate (wireBasisEquiv originalOrder4) ((pullNumericSchedule originalOrder4 _).cumulative t) * _ *
      (relocate (wireBasisEquiv originalOrder4) ((pullNumericSchedule originalOrder4 _).cumulative t))ᴴ = _
    rw [pull_cumulative,cumulative4]
    rfl
  have hc : (wireBasisEquiv originalOrder4).trans (numericOriginalCut4 t) =
      cutBasisEquiv (physicalCut originalOrder4 t) := by
    apply Equiv.ext
    intro x
    change (cutBasisEquiv (physicalCut originalOrder4 t))
      ((wireBasisEquiv originalOrder4).symm ((wireBasisEquiv originalOrder4) x)) = _
    rw [Equiv.symm_apply_apply]
  rw [← hτ,density_reindex_trans,hc]

theorem original_zero_entropy4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ) :
    (originalNetworkSchedule4 w0 wL wR).entropy originalZeroInput4 t =
      renyiTwoBits (((circuitZeroDensity (prefixWord4 w0 wL wR (min t 4))).reindex
        (numericOriginalCut4 (min t 4))).marginalRight) := by
  unfold LegalSchedule.entropy
  rw [original_zero_radiation4]

#print axioms original_zero_input4
#print axioms numeric_original_cut4_apply
#print axioms original_zero_radiation4
#print axioms original_zero_entropy4
end SixBirdsBH.Prediction.EntropyAmbiguity.Source
