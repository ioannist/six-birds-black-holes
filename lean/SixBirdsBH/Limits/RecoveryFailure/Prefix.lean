import SixBirdsBH.Limits.RecoveryFailure.Single
import SixBirdsBH.Evaporation.FinalChannelSource.Law

/-! UNCHECKED until focused receipt. ACTUAL POSITIVE-cut prefix law on the
retained sampled-once original schedule, not a final-channel interior return. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Limits.RecoveryFailure
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical
variable {P : Type*} [Fintype P] [DecidableEq P]
  {n : ℕ} {order : P≃Fin (n+1)}

def suffixPrefix (tail : SuffixChannels order) (c : EvaporationClock (n+1)) : PhysicalNormalizerChannel P :=
  normalizerChannel ((suffixSchedule tail).cumulative c.val) ((suffixSchedule tail).cumulative_isClifford _)

def prefixChannel (C : PhysicalNormalizerChannel P) (tail : SuffixChannels order)
    (c : EvaporationClock (n+1)) : PhysicalNormalizerChannel P :=
  normalizerChannel ((sampledSchedule C tail).cumulative c.val) ((sampledSchedule C tail).cumulative_isClifford _)

/-- Positive clock is ESSENTIAL: before clock1 the initial draw has not acted. -/
theorem actual_prefix_channel (C : PhysicalNormalizerChannel P) (tail : SuffixChannels order)
    (c : EvaporationClock (n+1)) (hc:0<c.val) :
    prefixChannel C tail c=channelMul (suffixPrefix tail c) C := by
  apply Subtype.ext
  funext M
  rw [channelMul_apply]
  have hC := congrArg (fun D : PhysicalNormalizerChannel P=>D.val M) (channelWord_channel C)
  change conjugate (cliffordCircuitMatrix (channelWord C)) M=C.val M at hC
  change conjugate _ M=conjugate _ (C.val M)
  rw [sampled_cumulative C tail c.val hc,←hC]
  simp only [conjugate,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Abstract exact change of the original initial-C/tail finite carrier;
its identification with the ACTUAL prefix is only proved at positive c. -/
def prefixChange (c : EvaporationClock (n+1)) :
    (PhysicalNormalizerChannel P × SuffixChannels order) ≃
      (PhysicalNormalizerChannel P × SuffixChannels order) where
  toFun x := (channelMul (suffixPrefix x.2 c) x.1,x.2)
  invFun x := ((channelLeftEquiv (suffixPrefix x.2 c)).symm x.1,x.2)
  left_inv x := by apply Prod.ext; exact (channelLeftEquiv _).symm_apply_apply x.1; rfl
  right_inv x := by apply Prod.ext; exact (channelLeftEquiv _).apply_symm_apply x.1; rfl

theorem prefixChange_actual (c : EvaporationClock (n+1)) (hc:0<c.val)
    (x : PhysicalNormalizerChannel P × SuffixChannels order) :
    prefixChange c x=(prefixChannel x.1 x.2 c,x.2) := by
  simp only [prefixChange,Equiv.coe_fn_mk,actual_prefix_channel x.1 x.2 c hc]

theorem prefixChange_uniform (c : EvaporationClock (n+1)) :
    (scheduleLaw (order:=order)).push (prefixChange c)=scheduleLaw := by
  apply FiniteLaw.ext
  intro y
  have he (x : PhysicalNormalizerChannel P × SuffixChannels order) :
      prefixChange c x=y ↔ x=(prefixChange c).symm y :=
    (prefixChange c).apply_eq_iff_eq_symm_apply
  simp [scheduleLaw,FiniteLaw.push,FiniteLaw.uniform,he]

/-- ACTUAL prefix marginal is uniform for EACH POSITIVE cut. No law is
conditioned on entropy or reset between inputs; the same schedule is retained. -/
theorem prefix_channel_marginal (c : EvaporationClock (n+1)) (hc:0<c.val) :
    (scheduleLaw (order:=order)).push (fun x=>prefixChannel x.1 x.2 c)=uniformChannelLaw := by
  have he : (fun x : PhysicalNormalizerChannel P × SuffixChannels order=>prefixChannel x.1 x.2 c)=
      Prod.fst ∘ prefixChange c := by
    funext x
    exact congrArg Prod.fst (prefixChange_actual c hc x).symm
  rw [he,←push_comp,prefixChange_uniform,uniformChannel_eq_uniform]
  apply FiniteLaw.ext
  intro C
  change (∑x : PhysicalNormalizerChannel P × SuffixChannels order,
      if x.1=C then (Fintype.card (PhysicalNormalizerChannel P × SuffixChannels order) : ℝ)⁻¹ else 0)=
      (Fintype.card (PhysicalNormalizerChannel P) : ℝ)⁻¹
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp [Fintype.card_prod,Nat.cast_mul,mul_inv,
    ne_of_gt (Fintype.card_pos (α:=SuffixChannels order))]

/-- The exact original compiled word's binary action, not a supplied source
or success predicate, identifies the actual current prefix. -/
theorem prefix_label_image (C : PhysicalNormalizerChannel P) (tail : SuffixChannels order)
    (c : EvaporationClock (n+1)) (v : BinaryLabel P) :
    labelImage (prefixChannel C tail c) v=wordBinary ((sampledSchedule C tail).compiled c.val) v := by
  have he : prefixChannel C tail c=
      normalizerChannel (cliffordCircuitMatrix ((sampledSchedule C tail).compiled c.val))
        (cliffordCircuit_isClifford _) := by
    apply Subtype.ext
    funext M
    change conjugate ((sampledSchedule C tail).cumulative c.val) M=
      conjugate (cliffordCircuitMatrix ((sampledSchedule C tail).compiled c.val)) M
    rw [LegalSchedule.compiled_matrix]
  rw [he,labelImage_word]

/-- Clock0 really is the identity physical channel, never the first draw. -/
theorem prefix_channel_zero (C : PhysicalNormalizerChannel P) (tail : SuffixChannels order) :
    prefixChannel C tail (0 : EvaporationClock (n+1))=normalizerChannel 1 identity_isWireClifford := by
  apply Subtype.ext
  funext M
  rfl

#print axioms actual_prefix_channel
#print axioms prefixChange_actual
#print axioms prefixChange_uniform
#print axioms prefix_channel_marginal
#print axioms prefix_label_image
#print axioms prefix_channel_zero
end SixBirdsBH.Limits.RecoveryFailure
