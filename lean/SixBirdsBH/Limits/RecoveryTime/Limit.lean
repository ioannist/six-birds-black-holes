import SixBirdsBH.Limits.RecoveryTime.Profile
import Mathlib.Analysis.SpecificLimits.Basic

/-! UNCHECKED. Actual growing original-source families, varying normalized
centers. No common probability space across sizes or ratio limit is assumed. -/
noncomputable section
open scoped Topology
namespace SixBirdsBH.Limits.RecoveryTime
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open Filter SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Prediction.OriginalSaturation

theorem dyadic_profile_tail_limit (L : ℕ→ℕ) (hL:Tendsto L atTop atTop) :
    Tendsto (fun j=>3*(1/2 : ℝ)^(2*L j)) atTop (𝓝 0) := by
  have hi:Tendsto (fun j=>2*L j) atTop atTop :=
    tendsto_atTop_mono (fun j=>by omega) hL
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ)<2 by norm_num)).comp hi
  have ht : Tendsto (fun j=>(3 : ℝ)*((2 : ℝ)^(2*L j))⁻¹) atTop (𝓝 (3*0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hp)
  simpa only [div_pow,one_pow,one_div,inv_pow,mul_zero] using ht

/-- Weighted analytic intermediate only. Actual returned wrappers below earn
hbound from named source/profile theorems, not from a premise. -/
theorem shrinking_threshold_joint_limit (X : ℕ→Type*) [∀j,Fintype (X j)]
    (μ : ∀j,FiniteLaw (X j)) (A B : ∀j,X j→ℝ) (radius : ℕ→ℝ) (L : ℕ→ℕ)
    (hL:Tendsto L atTop atTop) (hRadius:Tendsto radius atTop (𝓝 0))
    (hbound:∀j,eventMass (μ j) (fun x=>radius j<A j x ∨ radius j<B j x)≤3*(1/2 : ℝ)^(2*L j))
    (ε : ℝ) (hε:0<ε) :
    Tendsto (fun j=>eventMass (μ j) (fun x=>ε<A j x∨ε<B j x)) atTop (𝓝 0) ∧
    Tendsto (fun j=>eventMass (μ j) (fun x=>ε<A j x)) atTop (𝓝 0) ∧
    Tendsto (fun j=>eventMass (μ j) (fun x=>ε<B j x)) atTop (𝓝 0) := by
  have hr : ∀ᶠ j in atTop,radius j≤ε :=
    (hRadius.eventually (eventually_lt_nhds hε)).mono (fun j hj=>hj.le)
  have hup : ∀ᶠ j in atTop,eventMass (μ j) (fun x=>ε<A j x∨ε<B j x)≤3*(1/2 : ℝ)^(2*L j) := by
    apply hr.mono
    intro j hj
    apply (event_mass_mono _ _ _ ?_).trans (hbound j)
    intro x hx
    exact hx.elim (fun h=>Or.inl (lt_of_le_of_lt hj h)) (fun h=>Or.inr (lt_of_le_of_lt hj h))
  have ht : Tendsto (fun j=>eventMass (μ j) (fun x=>ε<A j x∨ε<B j x)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun j=>event_mass_nonneg _ _)) hup (dyadic_profile_tail_limit L hL)
  refine ⟨ht,?_,?_⟩
  · exact squeeze_zero (fun j=>event_mass_nonneg _ _)
      (fun j=>event_mass_mono _ _ _ (fun x hx=>Or.inl hx)) ht
  · exact squeeze_zero (fun j=>event_mass_nonneg _ _)
      (fun j=>event_mass_mono _ _ _ (fun x hx=>Or.inr hx)) ht

universe u
variable {D F Z : ℕ→Type u} [∀j,Fintype (D j)] [∀j,DecidableEq (D j)]
  [∀j,Fintype (F j)] [∀j,DecidableEq (F j)] [∀j,Fintype (Z j)] [∀j,DecidableEq (Z j)]
  {n : ℕ→ℕ} (order : ∀j,ClassicalWires (D j) (F j) (Z j)≃Fin (n j+1))

/-- Actual named ORIGINAL laws and actual named collapse/saturation minima.
The centers vary with physical size and actual diary/formation cardinalities.
No numerical center is claimed without additional ratio limits. -/
theorem original_classical_joint_convergence (d0 : ∀j,D j) (d : ∀j,D j→Bool) (f : ∀j,F j→Bool)
    (L : ℕ→ℕ) (hN:Tendsto (fun j=>n j+1) atTop atTop) (hL:Tendsto L atTop atTop)
    (hWidth:Tendsto (fun j=>((L j+1 : ℕ) : ℝ)/(n j+1)) atTop (𝓝 0)) (ε : ℝ) (hε:0<ε) :
    let A := fun j (x : PhysicalNormalizerChannel (ClassicalWires (D j) (F j) (Z j)) × SuffixChannels (order j))=>
      |(descriptiveCollapseTime (sampledSchedule x.1 x.2) : ℝ)/(n j+1)-
        ((n j+1+Fintype.card (D j)+Fintype.card (F j) : ℕ) : ℝ)/(2*(n j+1))|
    let B := fun j (x : PhysicalNormalizerChannel (ClassicalWires (D j) (F j) (Z j)) × SuffixChannels (order j))=>
      |(classicalSaturationTime (sampledSchedule x.1 x.2) (by omega) (d j) (f j) : ℝ)/(n j+1)-
        ((n j+1 : ℕ) : ℝ)/(2*(n j+1))|
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j)) (fun x=>ε<A j x∨ε<B j x)) atTop (𝓝 0) ∧
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j)) (fun x=>ε<A j x)) atTop (𝓝 0) ∧
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j)) (fun x=>ε<B j x)) atTop (𝓝 0) := by
  dsimp only
  apply shrinking_threshold_joint_limit _ (fun j=>scheduleLaw (order:=order j)) _ _ _ L hL hWidth ?_ ε hε
  intro j
  exact original_classical_joint_normalized (order:=order j) (d0 j) (d j) (f j) (L j)

theorem original_quantum_joint_convergence (d0 : ∀j,D j) (f : ∀j,F j→Bool)
    (L : ℕ→ℕ) (hN:Tendsto (fun j=>n j+1) atTop atTop) (hL:Tendsto L atTop atTop)
    (hWidth:Tendsto (fun j=>((L j+1 : ℕ) : ℝ)/(n j+1)) atTop (𝓝 0)) (ε : ℝ) (hε:0<ε) :
    let A := fun j (x : PhysicalNormalizerChannel (ClassicalWires (D j) (F j) (Z j)) × SuffixChannels (order j))=>
      |(coherentCollapseTime (sampledSchedule x.1 x.2) : ℝ)/(n j+1)-
        ((n j+1+Fintype.card (D j)+Fintype.card (F j) : ℕ) : ℝ)/(2*(n j+1))|
    let B := fun j (x : PhysicalNormalizerChannel (ClassicalWires (D j) (F j) (Z j)) × SuffixChannels (order j))=>
      |(quantumSaturationTime (sampledSchedule x.1 x.2) (f j) : ℝ)/(n j+1)-
        ((n j+1+Fintype.card (D j) : ℕ) : ℝ)/(2*(n j+1))|
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j)) (fun x=>ε<A j x∨ε<B j x)) atTop (𝓝 0) ∧
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j)) (fun x=>ε<A j x)) atTop (𝓝 0) ∧
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j)) (fun x=>ε<B j x)) atTop (𝓝 0) := by
  dsimp only
  apply shrinking_threshold_joint_limit _ (fun j=>scheduleLaw (order:=order j)) _ _ _ L hL hWidth ?_ ε hε
  intro j
  exact original_quantum_joint_normalized (order:=order j) (d0 j) (f j) (L j)

#print axioms dyadic_profile_tail_limit
#print axioms shrinking_threshold_joint_limit
#print axioms original_classical_joint_convergence
#print axioms original_quantum_joint_convergence
end SixBirdsBH.Limits.RecoveryTime
