import SixBirdsBH.Limits.UniformPurity.Radiation
import SixBirdsBH.Evaporation.FinalChannelSource.Entropy
import SixBirdsBH.Architecture.PhysicalRetention
import SixBirdsBH.Prediction.ScheduleSaturation

/-! Pending focused receipt. Return the actual physical-cut mean to the
original sampled-ONCE retained schedule and its original source constructors. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Limits.UniformPurity
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P ≃ Fin (n+1)}

theorem expectation_push {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (μ : FiniteLaw A) (f : A→B) (g : B→ℝ) :
    (∑ b,(μ.push f).mass b*g b)=∑ a,μ.mass a*g (f a) := by
  simp only [FiniteLaw.push,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [ite_mul]

theorem channelSource_physical_marginal (C : PhysicalNormalizerChannel P)
    (ρ : Density (Basis P × Basis E)) :
    (channelSource C ρ).marginalRight=channelDensity C ρ.marginalRight := by
  apply density_ext
  change partialTraceRight ((_ ⊗ₖ (1 : CMatrix (Basis E) _))*ρ.matrix*
    (_ ⊗ₖ (1 : CMatrix (Basis E) _))ᴴ)=_
  rw [partialTraceRight_local_isometry _ (1 : CMatrix (Basis E) _) (by simp [IsEncoding])]
  rfl

/-- Pointwise original source return at each actual cut, with Ref/E_F initially
correlated and traced ONLY in this final radiation view. -/
theorem sampled_original_radiation (C : PhysicalNormalizerChannel P) (tail : SuffixChannels order)
    (ρ : Density (Basis P × Basis E)) (t : Fin (n+2)) :
    ((sampledSchedule C tail).atCut ρ t.val).marginalRight=
      cutRadiation (physicalCut order t.val) (finalChannel C tail) ρ.marginalRight := by
  have h := congrFun (sampled_path_return C tail ρ) t
  have hh := congrArg radiationPart h
  change radiationPart (retainedAt (order:=order) t.val ((sampledSchedule C tail).state ρ t.val))=
    radiationPart (retainedAt (order:=order) t.val (channelSource (finalChannel C tail) ρ)) at hh
  rw [retained_radiation_return,retained_radiation_return] at hh
  have hf : ((channelSource (finalChannel C tail) ρ).reindex (LegalSchedule.chart order t.val)).marginalRight=
      cutRadiation (physicalCut order t.val) (finalChannel C tail) ρ.marginalRight := by
    calc
      _=SixBirdsBH.Architecture.radiationOfPhysical order t.val
          (channelSource (finalChannel C tail) ρ).marginalRight :=
        (SixBirdsBH.Architecture.radiation_of_joint order t.val _).symm
      _=_ := by rw [channelSource_physical_marginal]; rfl
  exact hh.trans hf

/-- All-size actual original source mean, on the sampled-once schedule carrier.
Only the original arbitrary joint input appears; NO desired moment is supplied. -/
theorem original_source_mean_purity (ρ : Density (Basis P × Basis E)) (t : Fin (n+2)) :
    (∑ x : PhysicalNormalizerChannel P × SuffixChannels order,(scheduleLaw (order:=order)).mass x*
      purity (((sampledSchedule x.1 x.2).atCut ρ t.val).marginalRight))=
      (Fintype.card (Basis (Radiation order t.val)) : ℝ)⁻¹ *
        (1+((Fintype.card (Basis (Radiation order t.val)) : ℝ)^2-1)*
          (((Fintype.card (Basis P) : ℝ)*purity ρ.marginalRight-1)/
            ((Fintype.card (Basis P) : ℝ)^2-1))) := by
  letI : Nonempty P := ⟨order.symm 0⟩
  calc
    _=∑ x : PhysicalNormalizerChannel P × SuffixChannels order,(scheduleLaw (order:=order)).mass x*
        purity (cutRadiation (physicalCut order t.val) (finalChannel x.1 x.2) ρ.marginalRight) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [sampled_original_radiation]
    _=∑ C : PhysicalNormalizerChannel P,
        ((scheduleLaw (order:=order)).push (fun x=>finalChannel x.1 x.2)).mass C*
          purity (cutRadiation (physicalCut order t.val) C ρ.marginalRight) :=
      (expectation_push (A:=PhysicalNormalizerChannel P × SuffixChannels order)
        (B:=PhysicalNormalizerChannel P) (scheduleLaw (order:=order))
        (fun x : PhysicalNormalizerChannel P × SuffixChannels order=>finalChannel x.1 x.2)
        (fun C : PhysicalNormalizerChannel P=>purity (cutRadiation (physicalCut order t.val) C ρ.marginalRight))).symm
    _=∑ C : PhysicalNormalizerChannel P,(uniformChannelLaw (W:=P)).mass C*
        purity (cutRadiation (physicalCut order t.val) C ρ.marginalRight) := by
      rw [final_channel_marginal]
    _=_ := radiation_mean_purity _ _

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem hasPureKet_marginal_purity (ρ : Density (I × J)) (hρ:HasPureKet ρ) :
    purity ρ.marginalRight=purity (ρ.reindex (Equiv.prodComm I J)).marginalRight := by
  obtain ⟨v,hv⟩ := hρ
  exact pure_marginal_purity ρ (fun i j=>v (i,j)) hv

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

theorem classical_original_physical_purity (d : D→Bool) (f : F→Bool) :
    purity (classicalScheduleInitial (Z:=Z) d f).marginalRight=1 := by
  rw [classicalScheduleInitial,density_tensor_marginal]
  unfold purity
  rw [(classicalConditioned_hasPureKet d f).idempotent,(classicalConditioned d f).trace_one]
  rfl

theorem quantum_original_physical_purity (f : F→Bool) :
    purity (quantumScheduleInitial (D:=D) (Z:=Z) f).marginalRight=
      (Fintype.card (Basis D) : ℝ)⁻¹ := by
  unfold quantumScheduleInitial
  rw [← hasPureKet_marginal_purity _
    ((quantumConditioned_hasPureKet (D:=D) (Z:=Z) f).reindex quantumPhysicalReferenceEquiv)]
  unfold quantumPhysicalReferenceEquiv
  rw [← density_reindex_trans,density_marginal_reindex_prod,quantumConditioned_reference]
  change purity (maximallyMixed (Basis D))=_
  exact maximallyMixed_purity (Basis D)

#print axioms expectation_push
#print axioms channelSource_physical_marginal
#print axioms sampled_original_radiation
#print axioms original_source_mean_purity
#print axioms hasPureKet_marginal_purity
#print axioms classical_original_physical_purity
#print axioms quantum_original_physical_purity
end SixBirdsBH.Limits.UniformPurity
