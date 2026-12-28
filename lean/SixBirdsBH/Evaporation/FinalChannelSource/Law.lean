import SixBirdsBH.Evaporation.FinalChannelSource.Schedule

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.UniformNormalizerChannels
variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P ≃ Fin (n+1)}

theorem physical_reference_entry (U : CMatrix (Basis P) (Basis P)) (M : CMatrix (Basis P × Basis E) (Basis P × Basis E))
    (a b : Basis P) (e f : Basis E) :
    (((U ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))*M*
      (U ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))ᴴ) : CMatrix (Basis P × Basis E) (Basis P × Basis E)) (a,e) (b,f)=
      conjugate U (fun x y=>M (x,e) (y,f)) a b := by
  simp [conjugate,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,
    Matrix.one_apply,Fintype.sum_prod_type,ite_mul,mul_ite,apply_ite]

/-- The representative choice is prior to and independent of the correlated
input; OFF-DIAGONAL reference blocks are included. -/
def channelSource (C : PhysicalNormalizerChannel P) (ρ : Density (Basis P × Basis E)) :=
  ρ.encode (cliffordCircuitMatrix (channelWord C) ⊗ₖ (1 : CMatrix (Basis E) _))
    (local_product_isometry _ _ (cliffordCircuit_isClifford _).1 (by simp [IsEncoding]))

theorem channelSource_actual (U : CMatrix (Basis P) _) (hU : IsWireClifford U)
    (ρ : Density (Basis P × Basis E)) :
    channelSource (normalizerChannel U hU) ρ=
      ρ.encode (U ⊗ₖ (1 : CMatrix (Basis E) _))
        (local_product_isometry _ _ hU.1 (by simp [IsEncoding])) := by
  apply density_ext
  ext ⟨a,e⟩ ⟨b,f⟩
  change (_*ρ.matrix*_) (a,e) (b,f)=(_*ρ.matrix*_) (a,e) (b,f)
  rw [physical_reference_entry,physical_reference_entry]
  exact congrArg (fun C : PhysicalNormalizerChannel P=>C.val (fun x y=>ρ.matrix (x,e) (y,f)) a b)
    (channelWord_channel (normalizerChannel U hU))

def RadiationPath (order : P ≃ Fin (n+1)) (E : Type*) [Fintype E] [DecidableEq E] :=
  (t : Fin (n+2)) → Density (Basis E × Basis (Radiation order t.val))

def actualPath (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) : RadiationPath order E :=
  fun t=>retainedAt (order:=order) t.val (S.state ρ t.val)

def finalPath (C : PhysicalNormalizerChannel P) (ρ : Density (Basis P × Basis E)) : RadiationPath order E :=
  fun t=>retainedAt (order:=order) t.val (channelSource C ρ)

theorem sampled_path_return (C : PhysicalNormalizerChannel P) (tail : SuffixChannels order)
    (ρ : Density (Basis P × Basis E)) :
    actualPath (sampledSchedule C tail) ρ=finalPath (finalChannel C tail) ρ := by
  funext t
  change retainedAt (order:=order) t.val ((sampledSchedule C tail).state ρ t.val)=_
  rw [all_clock_final_return _ ρ t.val (by have := t.isLt; omega)]
  unfold finalPath finalChannel
  rw [channelSource_actual]
  rfl

/-- The ACTUAL final physical channel and the exact retained suffix. -/
def finalChange : (PhysicalNormalizerChannel P × SuffixChannels order) ≃
    (PhysicalNormalizerChannel P × SuffixChannels order) where
  toFun x := (channelMul (suffixFinal x.2) x.1,x.2)
  invFun x := ((channelLeftEquiv (suffixFinal x.2)).symm x.1,x.2)
  left_inv x := by apply Prod.ext; exact (channelLeftEquiv _).symm_apply_apply x.1; rfl
  right_inv x := by apply Prod.ext; exact (channelLeftEquiv _).apply_symm_apply x.1; rfl

theorem finalChange_actual (x : PhysicalNormalizerChannel P × SuffixChannels order) :
    finalChange x=(finalChannel x.1 x.2,x.2) := by
  simp only [finalChange,Equiv.coe_fn_mk,actual_final_channel]

def scheduleLaw : FiniteLaw (PhysicalNormalizerChannel P × SuffixChannels order) :=
  FiniteLaw.uniform _

theorem scheduleLaw_independent_mass (x : PhysicalNormalizerChannel P × SuffixChannels order) :
    scheduleLaw.mass x=(uniformChannelLaw (W:=P)).mass x.1 *
      (FiniteLaw.uniform (SuffixChannels order)).mass x.2 := by
  simp [scheduleLaw,FiniteLaw.uniform,uniformChannel_mass,Fintype.card_prod,Nat.cast_mul,mul_inv,mul_comm]

/-- One uniform law on the dependent suffix-product is exactly independent
uniform draws, with no gate-word multiplicity or state-orbit weighting. -/
theorem suffix_independent_mass (tail : SuffixChannels order) :
    (FiniteLaw.uniform (SuffixChannels order)).mass tail=
      ∏t : Fin n,(uniformChannelLaw (W:=Hole order (t.val+1))).mass (tail t) := by
  simp [FiniteLaw.uniform,uniformChannel_mass,SuffixChannels,Fintype.card_pi,Nat.cast_prod,Finset.prod_inv_distrib]

theorem finalChange_uniform : (scheduleLaw (order:=order)).push finalChange=scheduleLaw := by
  apply FiniteLaw.ext
  intro y
  have he (x : PhysicalNormalizerChannel P × SuffixChannels order) : finalChange x=y ↔ x=finalChange.symm y :=
    finalChange.apply_eq_iff_eq_symm_apply
  simp [scheduleLaw,FiniteLaw.push,FiniteLaw.uniform,he]

theorem push_comp {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C] (μ : FiniteLaw A) (f : A→B) (g : B→C) :
    (μ.push f).push g=μ.push (g∘f) := by
  apply FiniteLaw.ext
  intro c
  change (∑b,if g b=c then ∑a,if f a=b then μ.mass a else 0 else 0)=
    ∑a,if g (f a)=c then μ.mass a else 0
  calc
    _=∑b,∑a,if f a=b then (if g b=c then μ.mass a else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h:g b=c <;> simp [h]
    _=_ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp

theorem final_channel_marginal :
    (scheduleLaw (order:=order)).push (fun x=>finalChannel x.1 x.2)=uniformChannelLaw := by
  have hc : (fun x : PhysicalNormalizerChannel P × SuffixChannels order=>finalChannel x.1 x.2)=
      Prod.fst ∘ finalChange := by funext x; exact congrArg Prod.fst (finalChange_actual x).symm
  rw [hc,← push_comp,finalChange_uniform,uniformChannel_eq_uniform]
  apply FiniteLaw.ext
  intro c
  change (∑x : PhysicalNormalizerChannel P × SuffixChannels order,
    if x.1=c then (Fintype.card (PhysicalNormalizerChannel P × SuffixChannels order) : ℝ)⁻¹ else 0)=
      (Fintype.card (PhysicalNormalizerChannel P) : ℝ)⁻¹
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp [Fintype.card_prod,Nat.cast_mul,mul_inv,
    ne_of_gt (Fintype.card_pos (α:=SuffixChannels order))]

/-- ENTIRE path-law return for EVERY finite observation of the joint density
path (hence joint entropy events). No interior/cost/adaptive-access return. -/
theorem all_clock_observation_law {B : Type*} [Fintype B] [DecidableEq B]
    (ρ : Density (Basis P × Basis E)) (observe : RadiationPath order E→B) :
    scheduleLaw.push (fun x=>observe (actualPath (sampledSchedule x.1 x.2) ρ))=
      (uniformChannelLaw (W:=P)).push (fun C=>observe (finalPath C ρ)) := by
  simp_rw [sampled_path_return]
  rw [← final_channel_marginal (order:=order),push_comp]
  rfl

#print axioms physical_reference_entry
#print axioms channelSource_actual
#print axioms sampled_path_return
#print axioms finalChange_actual
#print axioms scheduleLaw_independent_mass
#print axioms suffix_independent_mass
#print axioms finalChange_uniform
#print axioms final_channel_marginal
#print axioms all_clock_observation_law
end SixBirdsBH.Evaporation.FinalChannelSource

noncomputable section
namespace SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Evaporation.UniformNormalizerChannels
variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]

/-- n=0 has no physical draw at all, not a fictitious first gate. -/
theorem zero_schedule_unique (order : P ≃ Fin 0) (S T : LegalSchedule order) : S=T := by
  cases S with
  | mk s =>
    cases T with
    | mk t =>
      congr 1
      funext i
      exact Fin.elim0 i

theorem zero_source_return (order : P ≃ Fin 0) (S : LegalSchedule order)
    (ρ : Density (Basis P × Basis E)) (t : ℕ) : S.state ρ t=ρ := by
  apply density_ext
  have hc : S.cumulative t=1 := by rw [S.cumulative_absorbing t (Nat.zero_le t)]; rfl
  simp [LegalSchedule.state,Density.encode,hc,Matrix.one_kronecker_one]

theorem zero_channel_mass (order : P ≃ Fin 0) (C : PhysicalNormalizerChannel P) :
    (uniformChannelLaw (W:=P)).mass C=1 := by
  letI : IsEmpty P := ⟨fun p=>Fin.elim0 (order p)⟩
  exact uniformChannel_empty_mass C

#print axioms zero_schedule_unique
#print axioms zero_source_return
#print axioms zero_channel_mass
end SixBirdsBH.Evaporation.FinalChannelSource
