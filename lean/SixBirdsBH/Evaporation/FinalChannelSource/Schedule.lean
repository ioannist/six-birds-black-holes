import SixBirdsBH.Evaporation.FinalChannelSource.Retained
import SixBirdsBH.Evaporation.FinalChannelSource.Channels

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.UniformNormalizerChannels
variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P ≃ Fin (n+1)}

/-- The step-zero hole is ALL physical wires, on the ORIGINAL carrier. -/
def zeroHoleEquiv : Hole order 0 ≃ P where
  toFun := Subtype.val
  invFun p := ⟨p,Nat.zero_le _⟩
  left_inv _ := rfl
  right_inv _ := rfl

def firstHoleWord (C : PhysicalNormalizerChannel P) : List (CliffordGate (Hole order 0)) :=
  (channelWord C).map (CliffordGate.map (zeroHoleEquiv (order:=order)).symm.toEmbedding)

def SuffixChannels (order : P ≃ Fin (n+1)) :=
  (t : Fin n) → PhysicalNormalizerChannel (Hole order (t.val+1))

instance : Fintype (SuffixChannels order) := by unfold SuffixChannels; infer_instance
instance : Nonempty (SuffixChannels order) := by unfold SuffixChannels; infer_instance
instance : DecidableEq (SuffixChannels order) := Classical.decEq _

/-- Independent full physical step zero and each subsequent shrinking-hole
channel. The same drawn schedule is retained for the ENTIRE path. -/
def sampledSchedule (C : PhysicalNormalizerChannel P) (tail : SuffixChannels order) :
    LegalSchedule order where
  word := Fin.cases (firstHoleWord C) (fun t=>channelWord (tail t))

/-- A zero-head suffix schedule is only a device for the exact change of
variables; its later draws coincide literally with sampledSchedule. -/
def suffixSchedule (tail : SuffixChannels order) : LegalSchedule order where
  word := Fin.cases [] (fun t=>channelWord (tail t))

theorem firstHoleWord_lift (C : PhysicalNormalizerChannel P) :
    (firstHoleWord (order:=order) C).map
      (CliffordGate.map ⟨Subtype.val,Subtype.val_injective⟩)=channelWord C := by
  simp only [firstHoleWord,List.map_map]
  have he : (fun g : CliffordGate P=>
      (g.map (zeroHoleEquiv (order:=order)).symm.toEmbedding).map
        ⟨Subtype.val,Subtype.val_injective⟩)=id := by
    funext g; cases g <;> rfl
  simp only [Function.comp_def]
  rw [he,List.map_id]

theorem sampled_first (C : PhysicalNormalizerChannel P) (tail : SuffixChannels order) :
    (sampledSchedule C tail).stepPhysical 0=cliffordCircuitMatrix (channelWord C) := by
  rw [← LegalSchedule.compiledStep_matrix]
  change cliffordCircuitMatrix ((firstHoleWord C).map _)=_
  rw [firstHoleWord_lift]

theorem suffix_first (tail : SuffixChannels order) :
    (suffixSchedule tail).stepPhysical 0=1 := by
  rw [← LegalSchedule.compiledStep_matrix]
  rfl

theorem sampled_later (C : PhysicalNormalizerChannel P) (tail : SuffixChannels order) (t : Fin n) :
    (sampledSchedule C tail).stepPhysical t.succ=(suffixSchedule tail).stepPhysical t.succ := by
  rfl

theorem sampled_step_ne_zero (C : PhysicalNormalizerChannel P) (tail : SuffixChannels order)
    (t : Fin (n+1)) (ht : t.val≠0) :
    (sampledSchedule C tail).stepPhysical t=(suffixSchedule tail).stepPhysical t := by
  obtain ⟨s,rfl⟩ := Fin.exists_succ_eq.mpr (by simpa using ht)
  exact sampled_later C tail s

/-- Actual chronological multiplication, on ALL original physical inputs. -/
theorem sampled_cumulative (C : PhysicalNormalizerChannel P) (tail : SuffixChannels order) :
    ∀t,0<t → (sampledSchedule C tail).cumulative t=
      (suffixSchedule tail).cumulative t*cliffordCircuitMatrix (channelWord C) := by
  intro t ht
  cases t with
  | zero => omega
  | succ t =>
    induction t with
    | zero =>
      simp only [LegalSchedule.cumulative,show 0<n+1 by omega,dif_pos,Matrix.mul_one]
      change (sampledSchedule C tail).stepPhysical 0=
        (suffixSchedule tail).stepPhysical 0*cliffordCircuitMatrix (channelWord C)
      rw [sampled_first,suffix_first,Matrix.one_mul]
    | succ t ih =>
      change (if h:t+1<n+1 then
        (sampledSchedule C tail).stepPhysical ⟨t+1,h⟩*(sampledSchedule C tail).cumulative (t+1)
        else (sampledSchedule C tail).cumulative (t+1))=
        (if h:t+1<n+1 then
        (suffixSchedule tail).stepPhysical ⟨t+1,h⟩*(suffixSchedule tail).cumulative (t+1)
        else (suffixSchedule tail).cumulative (t+1))*cliffordCircuitMatrix (channelWord C)
      split_ifs with h
      · rw [sampled_step_ne_zero C tail ⟨t+1,h⟩ (by simp),ih (by omega),Matrix.mul_assoc]
      · exact ih (by omega)

def suffixFinal (tail : SuffixChannels order) : PhysicalNormalizerChannel P :=
  normalizerChannel ((suffixSchedule tail).cumulative (n+1))
    ((suffixSchedule tail).cumulative_isClifford _)

def finalChannel (C : PhysicalNormalizerChannel P) (tail : SuffixChannels order) :
    PhysicalNormalizerChannel P :=
  normalizerChannel ((sampledSchedule C tail).cumulative (n+1))
    ((sampledSchedule C tail).cumulative_isClifford _)

theorem actual_final_channel (C : PhysicalNormalizerChannel P) (tail : SuffixChannels order) :
    finalChannel C tail=channelMul (suffixFinal tail) C := by
  apply Subtype.ext
  funext M
  rw [channelMul_apply]
  have hC := congrArg (fun D : PhysicalNormalizerChannel P=>D.val M) (channelWord_channel C)
  change conjugate (cliffordCircuitMatrix (channelWord C)) M=C.val M at hC
  change conjugate _ M=conjugate _ (C.val M)
  rw [sampled_cumulative C tail (n+1) (by omega),← hC]
  simp only [normalizerChannel,conjugate,Matrix.conjTranspose_mul,Matrix.mul_assoc]

#print axioms firstHoleWord_lift
#print axioms sampled_first
#print axioms sampled_cumulative
#print axioms actual_final_channel
end SixBirdsBH.Evaporation.FinalChannelSource
