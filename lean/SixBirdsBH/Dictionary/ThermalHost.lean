import SixBirdsBH.Dictionary.ThermalPackages
import SixBirdsBH.Architecture.ExteriorKernel

/-! Finite Gibbs-package Markov host on the ORIGINAL native cut4→5→6→6
microtrajectory. The alphabet faithfully codes computed density objects, not
a sampled energy outcome and not a physically substituted thermal reset. -/
noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsBH.Dictionary.ThermalPackaging
open SixBirdsBH.Evaporation SixBirdsBH.Information

-- Concrete Fin-four comparisons are kernel decisions. Keeping them explicit
-- avoids a rewrite cycle between finite equality and its value equality.
private theorem key01 : (0 : Fin 4)≠1 := by decide
private theorem key02 : (0 : Fin 4)≠2 := by decide
private theorem key03 : (0 : Fin 4)≠3 := by decide
private theorem key12 : (1 : Fin 4)≠2 := by decide
private theorem key13 : (1 : Fin 4)≠3 := by decide
private theorem key23 : (2 : Fin 4)≠3 := by decide

private theorem key_cases (y : Fin 4) : y=0 ∨ y=1 ∨ y=2 ∨ y=3 := by omega

private theorem sum_four (f : Fin 4 → ℝ) :
    (∑i,f i)=f 0+(f 1+(f 2+f 3)) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;> rfl

def thermalPrior : FiniteLaw H4Host := FiniteLaw.uniform _
def thermalNextKey (x : H4Host) : Fin 4 := thermalKey (nativeWindowNext x)
def thermalMicroKernel (x : H4Host) : FiniteLaw H4Host := FiniteLaw.point (nativeWindowNext x)
def thermalFuture (x : H4Host) : FiniteLaw (Fin 4) := FiniteLaw.point (thermalNextKey x)
def thermalBayes : Fin 4 → FiniteLaw (Fin 4) := thermalPrior.conditional thermalKey thermalFuture

/-- Normalization follows from the actual uniform law, deterministic point
kernel, and constructed conditional laws; no table normalization is assumed. -/
theorem thermal_host_normalization :
    (∑x,thermalPrior.mass x)=1 ∧
      (∀x, (∑z,(thermalMicroKernel x).mass z)=1) ∧
      (∀y, (∑z,(thermalBayes y).mass z)=1) :=
  ⟨thermalPrior.total,fun x => (thermalMicroKernel x).total,fun y => (thermalBayes y).total⟩

theorem thermal_prior_mass (x : H4Host) : thermalPrior.mass x=1/6 := by
  norm_num [thermalPrior,FiniteLaw.uniform,H4Host,EvaporationClock]

/-- The source kernel is the actual deterministic native-window step, then
pushed through the already proved faithful Gibbs-description key. -/
theorem thermal_future_kernel_return (x : H4Host) :
    (thermalMicroKernel x).push thermalKey=thermalFuture x := by
  apply FiniteLaw.ext
  intro z
  classical
  change (∑a,if thermalKey a=z then (if a=nativeWindowNext x then (1:ℝ) else 0) else 0)=_
  rw [Finset.sum_eq_single (nativeWindowNext x)]
  · simp [thermalFuture,thermalNextKey,FiniteLaw.point,eq_comm]
  · intro a _ ha
    simp [ha]
  · simp

/-- The macro predictor is the Bayes pushforward of that actual microkernel. -/
theorem thermal_bayes_kernel_return :
    thermalBayes=thermalPrior.conditional thermalKey
      (fun x => (thermalMicroKernel x).push thermalKey) := by
  simp only [thermal_future_kernel_return]
  rfl

/-- Finite pushforward mass against an arbitrary exact density description.
The ambient dependent type of all density descriptions is not declared finite. -/
def decodedThermalMass (law : FiniteLaw (Fin 4)) (p : NumberPackage) : ℝ := by
  classical
  exact ∑ m,if thermalDecode m=p then law.mass m else 0

open scoped Classical in
/-- The decoded predicted law is concentrated on the next packaged ORIGINAL
source state. No sampled energy outcome is substituted for this description. -/
theorem thermal_future_actual_return (x : H4Host) (p : NumberPackage) :
    decodedThermalMass (thermalFuture x) p=
      if p=windowThermalPackage (nativeWindowNext x) then 1 else 0 := by
  classical
  unfold decodedThermalMass
  rw [Finset.sum_eq_single (thermalNextKey x)]
  · rw [window_thermal_source_return]
    simp [thermalFuture,thermalNextKey,FiniteLaw.point,eq_comm]
  · intro a _ ha
    simp [thermalFuture,FiniteLaw.point,ha]
  · simp

theorem thermal_current_mass (y : Fin 4) :
    (thermalPrior.push thermalKey).mass y=if y=0 ∨ y=3 then 1/3 else 1/6 := by
  rcases key_cases y with rfl|rfl|rfl|rfl <;>
    norm_num [thermalPrior,FiniteLaw.uniform,FiniteLaw.push,thermalKey,H4Host,EvaporationClock,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,key01,key02,key03,key12,key13,key23,Ne.symm key01,Ne.symm key02,Ne.symm key03,Ne.symm key12,Ne.symm key13,Ne.symm key23]

/-- Bayes rows are solved from finite disintegration of the actual source,
not populated as desired table fields. -/
theorem thermal_bayes_mass (y z : Fin 4) :
    (thermalBayes y).mass z=
      if y=0 then (if z=1 ∨ z=2 then 1/2 else 0) else if z=3 then 1 else 0 := by
  have hw := FiniteLaw.weighted_conditional thermalPrior thermalKey thermalFuture y z
  change (thermalPrior.push thermalKey).mass y*(thermalBayes y).mass z=
    ∑x,if thermalKey x=y then thermalPrior.mass x*(thermalFuture x).mass z else 0 at hw
  rw [thermal_current_mass] at hw
  rcases key_cases y with rfl|rfl|rfl|rfl <;>
    rcases key_cases z with rfl|rfl|rfl|rfl <;>
    norm_num [thermalFuture,thermalNextKey,thermalKey,nativeWindowNext,
      thermal_prior_mass,FiniteLaw.point,H4Host,EvaporationClock,scheduleMicroNext,nextClock,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,key01,key02,key03,key12,key13,key23,Ne.symm key01,Ne.symm key02,Ne.symm key03,Ne.symm key12,Ne.symm key13,Ne.symm key23] at hw ⊢ <;> linarith

/-- Every current description is supported by the actual pushed source law. -/
theorem thermal_current_positive (y : Fin 4) :
    0<(thermalPrior.push thermalKey).mass y := by
  rw [thermal_current_mass]
  split_ifs <;> norm_num

/-- Absolute continuity is derived from the actual Bayes construction, including
zero future entries; the scalar KL calculation never uses log(0) to hide support loss. -/
theorem thermal_future_supported (x : H4Host) :
    SupportedBy (thermalFuture x) (thermalBayes (thermalKey x)) := by
  exact micro_supported_by_conditional thermalPrior thermalKey thermalFuture x
    (by rw [thermal_prior_mass];norm_num)

theorem thermal_deficit_finite :
    intrinsicDeficit thermalPrior thermalKey thermalFuture≠∞ :=
  intrinsicDeficit_ne_top _ _ _

/-- An actual positive-source pair: same current Gibbs object and key zero,
but different next Gibbs objects and different next-description laws. -/
theorem thermal_actual_split_pair :
    ∃x x' : H4Host,0<thermalPrior.mass x ∧ 0<thermalPrior.mass x' ∧
      thermalKey x=0 ∧ thermalKey x'=0 ∧
      windowThermalPackage x=windowThermalPackage x' ∧
      windowThermalPackage (nativeWindowNext x)≠windowThermalPackage (nativeWindowNext x') ∧
      thermalFuture x≠thermalFuture x' := by
  refine ⟨(0,false),(0,true),?_,?_,rfl,rfl,?_,?_,?_⟩
  · rw [thermal_prior_mass];norm_num
  · rw [thermal_prior_mass];norm_num
  · exact (thermal_key_faithful _ _).mp rfl
  · intro he
    have hk := (thermal_key_faithful _ _).mpr he
    exact (by decide : thermalKey (nativeWindowNext ((0,false):H4Host))≠
      thermalKey (nativeWindowNext ((0,true):H4Host))) hk
  · intro he
    have hk := (point_laws_equal_iff _ _).mp he
    exact (by decide : thermalNextKey ((0,false):H4Host)≠thermalNextKey ((0,true):H4Host)) hk

/-- The actual row KL is log two on the two cut-four sources and zero
elsewhere. The support premise required by the KL logarithmic return is proved. -/
theorem thermal_row_kl_exact (x : H4Host) :
    kl (thermalFuture x) (thermalBayes (thermalKey x))=
      if x.1.val=0 then ENNReal.ofReal (Real.log 2) else 0 := by
  have hpos : 0<(thermalBayes (thermalKey x)).mass (thermalNextKey x) := by
    exact conditional_pos_of_micro_pos thermalPrior thermalKey thermalFuture x (thermalNextKey x)
      (by rw [thermal_prior_mass];norm_num)
      (by simp [thermalFuture,FiniteLaw.point])
  change kl (FiniteLaw.point (thermalNextKey x)) _=_
  rw [kl_point_of_pos _ _ hpos]
  rcases x with ⟨t,d⟩
  fin_cases t <;> cases d <;>
    norm_num [thermal_bayes_mass,thermalNextKey,thermalKey,nativeWindowNext,
      scheduleMicroNext,nextClock,Real.log_div,key01,key02,key03,key12,key13,key23,Ne.symm key01,Ne.symm key02,Ne.symm key03,Ne.symm key12,Ne.symm key13,Ne.symm key23]

theorem thermal_bayes_entropy (y : Fin 4) :
    (thermalBayes y).entropy=if y=0 then Real.log 2 else 0 := by
  rcases key_cases y with rfl|rfl|rfl|rfl <;>
    norm_num [FiniteLaw.entropy,sum_four,thermal_bayes_mass,Real.log_div,key01,key02,key03,key12,key13,key23,Ne.symm key01,Ne.symm key02,Ne.symm key03,Ne.symm key12,Ne.symm key13,Ne.symm key23] <;> ring

theorem thermal_deficit_exact :
    intrinsicDeficit thermalPrior thermalKey thermalFuture=ENNReal.ofReal (Real.log 2/3) := by
  change intrinsicDeficit thermalPrior thermalKey (fun x => FiniteLaw.point (thermalNextKey x))=_
  rw [deterministic_deficit_eq_entropy]
  congr 1
  change (∑y,(thermalPrior.push thermalKey).mass y*(thermalBayes y).entropy)=_
  simp_rw [thermal_current_mass,thermal_bayes_entropy]
  norm_num [sum_four,key01,key02,key03,key12,key13,key23,Ne.symm key01,Ne.symm key02,Ne.symm key03,Ne.symm key12,Ne.symm key13,Ne.symm key23]
  ring

theorem thermal_deficit_real :
    (intrinsicDeficit thermalPrior thermalKey thermalFuture).toReal=Real.log 2/3 := by
  rw [thermal_deficit_exact,ENNReal.toReal_ofReal (by positivity : 0≤Real.log 2/3)]

theorem thermal_real_deficit_positive : 0<Real.log 2/3 := by positivity

theorem thermal_prediction_split :
    0 < intrinsicDeficit thermalPrior thermalKey thermalFuture := by
  apply (deterministic_deficit_pos_iff_split_pair _ _ _).mpr
  refine ⟨(0,false),(0,true),?_,?_,?_,?_⟩
  · rw [thermal_prior_mass];norm_num
  · rw [thermal_prior_mass];norm_num
  · rfl
  · decide

theorem thermal_bayes_attains :
    predictiveLoss thermalPrior thermalKey thermalFuture thermalBayes=
      intrinsicDeficit thermalPrior thermalKey thermalFuture ∧
    ∀ K,predictiveLoss thermalPrior thermalKey thermalFuture thermalBayes≤
      predictiveLoss thermalPrior thermalKey thermalFuture K := by
  exact ⟨rfl,intrinsicDeficit_le_loss _ _ _⟩

/-- The clock-only ablation remains predictively closed. Together with the
separate native_current_spectra_same theorem this retains the old pure-spectrum
source-insensitivity; the lens in this theorem is explicitly the clock. -/
theorem thermal_spectral_clock_control :
    intrinsicDeficit thermalPrior (fun x : H4Host => x.1)
      (fun x => FiniteLaw.point (nativeWindowNext x).1)=0 := by
  apply (intrinsicDeficit_zero_iff_fiber_constant _ _ _).mpr
  intro x y _ _ he
  change FiniteLaw.point (nextClock x.1)=FiniteLaw.point (nextClock y.1)
  rw [he]

end SixBirdsBH.Dictionary.ThermalPackaging
