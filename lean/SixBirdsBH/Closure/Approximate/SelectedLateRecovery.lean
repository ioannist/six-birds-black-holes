import SixBirdsBH.Closure.Approximate.SelectedLateDefect
import SixBirdsBH.Closure.Approximate.LateRecoveryChannel

/-! Return the late-cut complement estimate to a complete channel on the
actual accessible part of the selected native source. -/
noncomputable section

namespace SixBirdsBH.Closure.Approximate.SelectedLateRecovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativePurityLower
open SixBirdsBH.Limits.NativeEscapeBudget (zeroFlags)
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Closure.Translation.RecoveryTolerance
open SixBirdsBH.Replica.Scrambling NativeLaw SelectedReferencePurity SelectedReferenceDefect
open SelectedNativeHistory SelectedLateDefect LateRecoveryChannel

variable {h : ℕ} (order : Physical (Fin (2*h)) ≃ Fin (2*h+1))

private abbrev Ref := Basis (Fin 1)
private abbrev Access (s : ℕ) := Basis (Radiation order s)
private abbrev Comp (s : ℕ) := Basis (Hole order s)

private def jointLayout (s : ℕ) : (Basis (Physical (Fin (2*h))) × Ref) ≃
    Ref × (Access order s × Comp order s) :=
  (Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) (cutBasisEquiv (physicalCut order s)))

private def lateJoint {L : ℕ} (x : History order L) (s t : ℕ) :
    Density (Ref × (Access order s × Comp order s)) :=
  (physicalEvolution (quantumScheduleInitial (D:=Fin 1) (Z:=Fin (2*h)) (zeroFlags (Fin 0)))
    ((nativeSampledSchedule order x).prefixMatrix t)
    ((nativeSampledSchedule order x).prefix_isometry t)).reindex (jointLayout order s)

private theorem late_joint_pure {L : ℕ} (x : History order L) (s t : ℕ) : HasPureKet (lateJoint order x s t) :=
  (physicalEvolution_pure _ (quantumScheduleInitial_pure _) _ _).reindex _

private theorem late_joint_complement {L : ℕ} (x : History order L) (s t : ℕ) :
    complementJoint (lateJoint order x s t) =
      referenceMarginal order x t ((physicalCut order s).trans (Equiv.sumComm _ _)) (zeroFlags _) := by
  have he : (jointLayout order s).trans referenceComplement =
      referenceCut ((physicalCut order s).trans (Equiv.sumComm _ _)) := by ext p <;> rfl
  unfold complementJoint lateJoint referenceMarginal
  rw [density_reindex_trans,he]

private theorem late_joint_access {L : ℕ} (x : History order L) (s t : ℕ) :
    referenceAccess (lateJoint order x s t) =
      referenceMarginal order x t (physicalCut order s) (zeroFlags _) := by
  unfold referenceAccess lateJoint referenceMarginal
  rw [density_reindex_trans]
  rfl

private theorem late_complement_defect {L : ℕ} (x : History order L) (s t : ℕ) :
    traceNorm ((complementJoint (lateJoint order x s t)).matrix -
      ((maximallyMixed Ref).tensor (complementMarginal (lateJoint order x s t))).matrix) =
    referenceDecouplingDist order x t (physicalCut order s) (zeroFlags _) := by
  unfold referenceDecouplingDist complementMarginal complementDefect
  rw [late_joint_complement]
  rfl

private theorem access_card (s : ℕ) (hs : s ≤ 2*h+1) : Fintype.card (Access order s) = 2^s := by
  simp [Access,Basis,Qubit,radiation_card order s hs]

private theorem complement_card (s : ℕ) : Fintype.card (Comp order s) = 2^(2*h+1-s) := by
  simp [Comp,Basis,Qubit,hole_card]

/-- A Bell-fidelity witness with its accessible unitary and private
output layout exposed for the native implementation. -/
theorem selected_late_polar_fidelity {L : ℕ} (x : History order L) (s t : ℕ)
    (hs : h+1 ≤ s) (hs' : s ≤ 2*h+1)
    (hd : referenceDecouplingDist order x t (physicalCut order s) (zeroFlags _) ≤ 1/16) :
    ∃ (chart : Access order s ≃ Ref × Basis (Fin (s-1))) (U : Matrix.unitaryGroup (Access order s) ℂ),
      (31/32 : ℝ)^2 ≤ (Matrix.trace ((bellDensity Ref).matrix*
        (((polarDecoder chart U).withReference Ref).apply
          (referenceMarginal order x t (physicalCut order s) (zeroFlags _))).matrix)).re := by
  let G := Basis (Fin (s-1))
  have hG : Fintype.card G = 2^(s-1) := by simp [G,Basis,Qubit]
  let chart : Access order s ≃ Ref×G := Fintype.equivOfCardEq (by
    rw [access_card order s hs',Fintype.card_prod,hG]
    have he : Fintype.card Ref = 2 := by norm_num [Ref,Basis,Qubit]
    rw [he,← pow_succ']
    congr 1
    omega)
  have hdim : Fintype.card (Comp order s) ≤ Fintype.card G := by
    rw [complement_card,hG]
    exact pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (by omega)
  let f : Comp order s → G := (Fintype.equivFin G).symm ∘ Fin.castLE hdim ∘ Fintype.equivFin _
  have hf : Function.Injective f :=
    (Fintype.equivFin G).symm.injective.comp ((Fin.castLE_injective hdim).comp (Fintype.equivFin _).injective)
  have hdefect := (late_complement_defect order x s t).trans_le hd
  obtain ⟨U,hU⟩ := decoupling_to_bell_fidelity chart f hf (lateJoint order x s t)
    (late_joint_pure order x s t) (complementMarginal (lateJoint order x s t)) (1/16) (by norm_num) hdefect
  refine ⟨chart,U,?_⟩
  rw [← late_joint_access order x s t]
  exact (by norm_num : (31/32:ℝ)^2 ≤ (1-(1/16:ℝ)/2)^2).trans hU

/-- The selected late access state admits a complete channel with the
stated squared Bell-overlap guarantee. Its receiver uses the accessible
state and leaves the original reference and complement untouched. -/
theorem selected_late_bell_fidelity {L : ℕ} (x : History order L) (s t : ℕ)
    (hs : h+1 ≤ s) (hs' : s ≤ 2*h+1)
    (hd : referenceDecouplingDist order x t (physicalCut order s) (zeroFlags _) ≤ 1/16) :
    ∃ k : ℕ, ∃ M : KrausFamily (Access order s) Ref (Fin k), (31/32 : ℝ)^2 ≤
      (Matrix.trace ((bellDensity Ref).matrix*
        ((M.withReference Ref).apply (referenceMarginal order x t (physicalCut order s) (zeroFlags _))).matrix)).re := by
  obtain ⟨chart,U,hU⟩ := selected_late_polar_fidelity order x s t hs hs' hd
  let M := polarDecoder chart U
  refine ⟨Fintype.card (Unit×Basis (Fin (s-1))),M.toFin,?_⟩
  rw [KrausFamily.withReference_toFin]
  exact hU

/-- The good late-cut event therefore pays the unrestricted channel
threshold on every proper nested access set of the retained word. -/
theorem selected_late_channel_target {L : ℕ} (x : History order L) (w s t : ℕ)
    (hs : h+1+w ≤ s) (hs' : s < 2*h+1) (ht : 0 < t)
    (hg : ¬lateDefectFailure order w x) :
    ChannelTarget (referenceMarginal order x t (physicalCut order s) (zeroFlags _)) (1/16) := by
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
  obtain ⟨k,M,hM⟩ := selected_late_bell_fidelity order x s t (by omega) hs'.le hd
  exact ⟨k,M,by norm_num,by norm_num,(by norm_num : (1:ℝ)-1/16 ≤ (31/32)^2).trans hM⟩

/-- Bound the probability that a proper late access set lacks a complete
channel at the required Bell tolerance. One selected word supplies all cuts. -/
theorem selected_late_channel_failure (q : Physical (Fin (2*h)))
    (net : SelectedExactRecovery.Source (2*h)) (w : ℕ) :
    eventMass (selectedLaw order q net) (fun x => ∃ s t : ℕ, h+1+w ≤ s ∧ s < 2*h+1 ∧ 0 < t ∧ t ≤ s ∧
      ¬ChannelTarget (referenceMarginal order x t (physicalCut order s) (zeroFlags _)) (1/16)) ≤
        min 1 (256/(4:ℝ)^w + 192/(2:ℝ)^(h+1+w)) := by
  refine (eventMass_mono _ _ (lateDefectFailure order w) ?_).trans (selected_late_defect_failure order q net w)
  rintro x ⟨s,t,hs,hs',ht,_,hn⟩
  by_contra hd
  exact hn (selected_late_channel_target order x w s t hs hs' ht hd)

#print axioms selected_late_polar_fidelity
#print axioms selected_late_bell_fidelity
#print axioms selected_late_channel_target
#print axioms selected_late_channel_failure

end SixBirdsBH.Closure.Approximate.SelectedLateRecovery
