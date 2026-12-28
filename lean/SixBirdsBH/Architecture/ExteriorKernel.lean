import SixBirdsBH.Architecture.NativeExterior

noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsBH.Architecture
open SixBirdsBH.Evaporation SixBirdsBH.Information

abbrev NativeExteriorHost := EvaporationClock 1 × Bool

/-- Before emission this projection reads only the clock and a constant. At
emission it runs the previously declared exterior program on actual radiation.
The unknown diary is a source parameter, never a second program argument. -/
def nativeTimedObservation (h : NativeExteriorHost) : EvaporationClock 1 × Bool :=
  (h.1,if h.1=terminalClock 1 then
    exteriorReadout (nativeExteriorDecoder 1) (nativeExteriorView 1 h.2) else false)

def nativeCurrentLabel (h : NativeExteriorHost) : EvaporationClock 1 × Bool :=
  (h.1,if h.1=terminalClock 1 then h.2 else false)

theorem native_timed_observation_return : nativeTimedObservation=nativeCurrentLabel := by
  funext h
  simp only [nativeTimedObservation,nativeCurrentLabel,native_exterior_decoder_return 1 (by omega)]

def nativeExteriorPrior : FiniteLaw NativeExteriorHost := FiniteLaw.uniform _

theorem native_exterior_prior_mass (h : NativeExteriorHost) : nativeExteriorPrior.mass h=1/4 := by
  norm_num [nativeExteriorPrior,FiniteLaw.uniform,NativeExteriorHost,EvaporationClock]

/-- Actual Bayes rows on the existing absorbing schedule host. Unsupported
rows use FiniteLaw.posterior's declared original-prior fallback. -/
def nativeExteriorKernel : (EvaporationClock 1 × Bool) → FiniteLaw (EvaporationClock 1 × Bool) :=
  nativeExteriorPrior.conditional nativeTimedObservation
    (fun h => FiniteLaw.point (nativeTimedObservation (scheduleMicroNext h)))

theorem native_exterior_kernel_mass (y z : EvaporationClock 1 × Bool) :
    (nativeExteriorKernel y).mass z=
      if z.1=terminalClock 1 then
        (if y.1=terminalClock 1 then (if z.2=y.2 then 1 else 0) else 1/2) else 0 := by
  rcases y with ⟨t,b⟩
  rcases z with ⟨u,d⟩
  unfold nativeExteriorKernel
  rw [native_timed_observation_return]
  fin_cases t <;> cases b <;> fin_cases u <;> cases d <;>
    norm_num [FiniteLaw.conditional,FiniteLaw.posterior,FiniteLaw.mixture,FiniteLaw.push,
      FiniteLaw.point,nativeCurrentLabel,nativeExteriorPrior,FiniteLaw.uniform,
      scheduleMicroNext,nextClock,terminalClock,NativeExteriorHost,EvaporationClock,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool]

theorem native_exterior_terminal_absorbing (b : Bool) :
    nativeExteriorKernel (terminalClock 1,b)=FiniteLaw.point (terminalClock 1,b) := by
  apply FiniteLaw.ext
  rintro ⟨t,d⟩
  rw [native_exterior_kernel_mass]
  simp only [ite_true,FiniteLaw.point,Prod.mk.injEq]
  by_cases ht : t=terminalClock 1 <;> by_cases hb : d=b <;> simp [ht,hb]

theorem native_exterior_kernel_attains :
    predictiveLoss nativeExteriorPrior nativeTimedObservation
      (fun h => FiniteLaw.point (nativeTimedObservation (scheduleMicroNext h))) nativeExteriorKernel=
    intrinsicDeficit nativeExteriorPrior nativeTimedObservation
      (fun h => FiniteLaw.point (nativeTimedObservation (scheduleMicroNext h))) := rfl

theorem native_exterior_current_mass (y : EvaporationClock 1 × Bool) :
    (nativeExteriorPrior.push nativeTimedObservation).mass y=
      if y.1=terminalClock 1 then 1/4 else if y.2=false then 1/2 else 0 := by
  rw [native_timed_observation_return]
  rcases y with ⟨t,b⟩
  fin_cases t <;> cases b <;>
    norm_num [FiniteLaw.push,nativeExteriorPrior,FiniteLaw.uniform,nativeCurrentLabel,
      NativeExteriorHost,EvaporationClock,terminalClock,Fintype.sum_prod_type,
      Fin.sum_univ_succ,Fintype.sum_bool]

theorem native_exterior_kernel_entropy (y : EvaporationClock 1 × Bool) :
    (nativeExteriorKernel y).entropy=if y.1=terminalClock 1 then 0 else Real.log 2 := by
  rcases y with ⟨t,b⟩
  fin_cases t <;> cases b <;>
    norm_num [FiniteLaw.entropy,Fintype.sum_prod_type,EvaporationClock,
      Fin.sum_univ_succ,Fintype.sum_bool,native_exterior_kernel_mass,terminalClock,Real.log_div] <;> ring

theorem native_exterior_deficit_exact :
    intrinsicDeficit nativeExteriorPrior nativeTimedObservation
      (fun h => FiniteLaw.point (nativeTimedObservation (scheduleMicroNext h)))=
      ENNReal.ofReal (Real.log 2/2) := by
  rw [deterministic_deficit_eq_entropy]
  congr 1
  change (∑ y,(nativeExteriorPrior.push nativeTimedObservation).mass y*(nativeExteriorKernel y).entropy)=_
  simp_rw [native_exterior_current_mass,native_exterior_kernel_entropy]
  norm_num [Fintype.sum_prod_type,EvaporationClock,Fin.sum_univ_succ,Fintype.sum_bool,terminalClock]
  ring

/-- Completeness for current descriptions does not supply predictive closure:
the actual empty-radiation start has two different emitted futures. This
target differs from the earlier clock/entropy lens's zero-deficit result. -/
theorem native_exterior_prediction_split :
    0 < intrinsicDeficit nativeExteriorPrior nativeTimedObservation
      (fun h => FiniteLaw.point (nativeTimedObservation (scheduleMicroNext h))) := by
  apply (deterministic_deficit_pos_iff_split_pair _ _ _).mpr
  refine ⟨(0,false),(0,true),?_,?_,?_,?_⟩
  · rw [native_exterior_prior_mass]; norm_num
  · rw [native_exterior_prior_mass]; norm_num
  · rw [native_timed_observation_return]
    norm_num [nativeCurrentLabel,terminalClock]
  · rw [native_timed_observation_return]
    norm_num [nativeCurrentLabel,scheduleMicroNext,nextClock,terminalClock]

/-- The clock-only ablation has deterministic next clock on every fiber.
This is an explicit change of macro target, not hiddenness of that old lens. -/
theorem native_clock_only_deficit_zero :
    intrinsicDeficit nativeExteriorPrior (fun h : NativeExteriorHost => h.1)
      (fun h => FiniteLaw.point (scheduleMicroNext h).1)=0 := by
  apply (intrinsicDeficit_zero_iff_fiber_constant _ _ _).mpr
  intro h j _ _ he
  change FiniteLaw.point (nextClock h.1)=FiniteLaw.point (nextClock j.1)
  rw [he]

end SixBirdsBH.Architecture
