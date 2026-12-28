import SixBirdsBH.Decoding.Noisy.C1Return
import SixBirdsBH.Decoding.Noisy.ClockProfile
import SixBirdsBH.Closure.Translation.QuantumOutput

/-! Attained unrestricted-channel tolerance on actual original noisy sources.
Arbitrary sources receive no optimum value without an explicit certificate.
The actual clock certificates below are constructed by accepted complete-
channel bounds and real attaining channels, not by finite native enumeration.

Native code fidelity and all-channel fidelity remain different optimization
problems. The emitted-source bridge uses the actual noisy GateSchedule state,
its earned formation trace and radiation chart. A NativeSchedule appearing
in the at-cut return interprets DECODER instructions only: no identification
with noisy source evolution is asserted. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Closure.Translation.RecoveryTolerance

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.Counting.Fidelity
open SixBirdsBH.Decoding.Noisy
open SixBirdsBH.Research.WeakNoisyOriginal
open SixBirdsBH.Limits.NativeWordSource
attribute [local instance] Classical.propDecidable

section Certificates

variable {R A : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype A] [DecidableEq A]

/-- A mathematical optimum certificate, not an assigned value at a missing
closure port. The upper bound includes ALL finite Kraus ranks, and attainment
is an actual complete channel on the SAME reference/access source. -/
def AttainedOptimum (rho : Density (R × A)) (value : ℝ) : Prop :=
  (∀ (K : Type) [Fintype K] (M : KrausFamily A R K),
    (Matrix.trace ((bellDensity R).matrix*((M.withReference R).apply rho).matrix)).re≤value) ∧
  ∃ k : ℕ,∃ M : KrausFamily A R (Fin k),
    (Matrix.trace ((bellDensity R).matrix*((M.withReference R).apply rho).matrix)).re=value

/-- Independent physical tolerance target: an actual complete channel
recovers the entangled reference within the declared probability tolerance.
Neither an optimum value nor a residual appears in this definition. -/
def ChannelTarget (rho : Density (R × A)) (epsilon : ℝ) : Prop :=
  ∃ k : ℕ,∃ M : KrausFamily A R (Fin k),0≤epsilon ∧ epsilon≤1 ∧
    1-epsilon≤(Matrix.trace ((bellDensity R).matrix*((M.withReference R).apply rho).matrix)).re

/-- Dimensionless infidelity deficit. It is valued only after the optimum
of the actual source has been independently certified. -/
def infidelity (value : ℝ) : ℝ := max 0 (1-value)

/-- State positivity and normalization earn the probability bounds; the
certificate does not assume a normalized score as an extra field. -/
theorem certificate_bounds (rho : Density (R × A)) (value : ℝ)
    (h : AttainedOptimum rho value) :
    0≤value ∧ value≤1 ∧ 0 ≤ infidelity value ∧ infidelity value≤1 := by
  obtain ⟨k,M,hm⟩ := h.2
  have h0 : 0≤value := by
    rw [← hm]
    exact SixBirdsBH.Access.positive_trace_pairing _ _
      (bellDensity R).positive ((M.withReference R).apply rho).positive
  have h1 : value≤1 := by
    rw [← hm]
    exact pure_fidelity_upper _ _ ⟨_,rfl⟩
  exact ⟨h0,h1,le_max_left _ _,max_le (by norm_num) (by linarith)⟩

/-- Both directions use actual attainment, not just a supremum upper bound.
No finite-code maximum or approximate-to-exact completeness is substituted. -/
theorem channel_tolerance_iff (rho : Density (R × A)) (value epsilon : ℝ)
    (h : AttainedOptimum rho value) :
    ChannelTarget rho epsilon ↔ 0≤epsilon ∧ epsilon≤1 ∧ infidelity value≤epsilon := by
  constructor
  · rintro ⟨k,M,h0,h1,hf⟩
    have hu := h.1 (Fin k) M
    exact ⟨h0,h1,max_le h0 (by linarith)⟩
  · rintro ⟨h0,h1,he⟩
    obtain ⟨k,M,hm⟩ := h.2
    refine ⟨k,M,h0,h1,?_⟩
    rw [hm]
    have hh : 1-value≤epsilon := (le_max_right 0 (1-value)).trans he
    linarith

/-- Zero certified infidelity is equivalent to an actual exact Bell-recovery
channel, with the entire reference retained. Basis-only recovery is weaker. -/
theorem zero_infidelity_iff_exact (rho : Density (R × A)) (value : ℝ)
    (h : AttainedOptimum rho value) : infidelity value=0 ↔ CoherentRecovery rho := by
  have hb := certificate_bounds rho value h
  constructor
  · intro hz
    have hv : value=1 := by
      have hh : 1-value ≤ infidelity value := le_max_right 0 (1-value)
      rw [hz] at hh
      linarith
    obtain ⟨k,M,hm⟩ := h.2
    refine ⟨k,M,unit_pure_fidelity_exact _ _ ⟨_,rfl⟩ ?_⟩
    exact hm.trans hv
  · rintro ⟨k,M,hM⟩
    have hu := h.1 (Fin k) M
    rw [hM] at hu
    have hp : (Matrix.trace ((bellDensity R).matrix*(bellDensity R).matrix)).re=1 := by
      rw [(show HasPureKet (bellDensity R) from ⟨_,rfl⟩).idempotent,(bellDensity R).trace_one]
      rfl
    rw [hp] at hu
    have hv : value=1 := by linarith
    simp only [infidelity,hv,sub_self,max_self]

/-- An actual exact recovery channel constructs the unit optimum certificate.
This lets proved primary post-collapse recovery populate the tolerance port;
it assigns no value to a source without an optimum/recovery certificate. -/
theorem exact_certificate (rho : Density (R × A)) (hr : CoherentRecovery rho) :
    AttainedOptimum rho 1 := by
  refine ⟨fun K _ M => pure_fidelity_upper _ _ ⟨_,rfl⟩,?_⟩
  obtain ⟨k,M,hM⟩ := hr
  refine ⟨k,M,?_⟩
  rw [hM,(show HasPureKet (bellDensity R) from ⟨_,rfl⟩).idempotent,(bellDensity R).trace_one]
  rfl

end Certificates

/-- NONEMPTY constructed instances: actual original noisy source at all three
clocks, with the accepted actual complete-channel attainment proof. -/
theorem noisy_clock_certificate (c : Fin 3) :
    AttainedOptimum (ClockProfile.input c) (ClockProfile.optimum c) :=
  ClockProfile.actual_clock_optimum c

/-- The original unprepared emitted source also has a genuine certificate:
identity attains noisyQ at zero gates; this is not an installed output state. -/
theorem unprepared_certificate : AttainedOptimum (qubitInput false) noisyQ := by
  refine ⟨C1Return.actual_optimum.{0}.1,?_⟩
  refine ⟨Fintype.card Unit,(oneWordChannel []).toFin,?_⟩
  rw [KrausFamily.withReference_toFin]
  exact C1Return.actual_optimum.{0}.2

/-- Exact infidelity profile for the SAME original H-prepared noisy source:
zero access, emitted diary, then full emission. All are dimensionless. -/
theorem noisy_deficit_profile :
    infidelity (ClockProfile.optimum 0)=3/4 ∧
    infidelity (ClockProfile.optimum 1)=noisyP ∧
    infidelity (ClockProfile.optimum 2)=0 := by
  refine ⟨by norm_num [infidelity,ClockProfile.optimum],?_,?_⟩
  swap
  · change max 0 (1-(1 : ℝ))=0
    norm_num
  change max 0 (1-noisyQ)=noisyP
  exact max_eq_right (le_of_lt noisy_weights_probability.2.1)

theorem noisy_clock_tolerance (c : Fin 3) (epsilon : ℝ) :
    ChannelTarget (ClockProfile.input c) epsilon ↔
      0≤epsilon ∧ epsilon≤1 ∧ infidelity (ClockProfile.optimum c)≤epsilon :=
  channel_tolerance_iff _ _ _ (noisy_clock_certificate c)

/-- Actual tolerance-indexed earliest clock, with exclusions at EVERY earlier
clock. This accepted finite three-clock result makes no asymptotic claim. -/
theorem noisy_earliest_boundary (epsilon : ℝ) (h0 : 0≤epsilon) (h1 : epsilon≤1) :
    ChannelTarget (ClockProfile.input (ClockProfile.earliest epsilon)) epsilon ∧
      ∀ c : Fin 3,c.val<(ClockProfile.earliest epsilon).val →
        ¬ChannelTarget (ClockProfile.input c) epsilon :=
  ClockProfile.earliest_clock_profile epsilon h0 h1

/-- The unrestricted optimum and bounded native maximum are separate: at
the emitted source an actual one-H code meets 3/20, EVERY zero-depth code
fails it, and no finite native depth has exact recovery. Unit input is the
accepted value-preserving wire chart of the SAME physical earlyInput. -/
theorem noisy_native_separation (cap : ℕ) :
    ChannelTarget (ClockProfile.input 1) (3/20) ∧
    QuantumApproxSuccess (unitInput true) (CodeReturn.hCode cap) (3/20) ∧
    ¬QuantumApproxAt (unitInput true) cap 0 (3/20) ∧
    ∀ depth,¬QuantumExactAt (unitInput true) cap depth := by
  have ht : ChannelTarget (ClockProfile.input 1) (3/20) := by
    apply (noisy_clock_tolerance 1 (3/20)).mpr
    refine ⟨by norm_num,by norm_num,?_⟩
    rw [noisy_deficit_profile.2.1]
    have hp := noisy_weights_probability.2.2
    linarith [FidelityReturn.noisy_optimum_strict_bounds.1]
  exact ⟨ht,FidelityReturn.original_noisy_approximate_over_budget cap⟩

/-- The original noisy physical evolution with Ref first. The accepted
state_trace_formation proves this is the actual inaccessible-E_F trace of
the full source. No decoder touches E_F. Here F=Fin 0 has a trivial register. -/
def emittedPhysical (prepH : Bool) : Density (Basis (Fin 1) × Basis NoisyPhysical) :=
  ((noisySchedule prepH).state
    (coherentAveragedInitial (D:=Fin 1) (F:=Fin 0) (Z:=Fin 1)) noisyClock.val).reindex
      (Equiv.prodComm _ _)

def emittedWire : NoisyAccess ≃ Radiation noisyOrder noisyClock.val :=
  Equiv.subtypeEquivRight (fun p => by simp [accessSet,radiationSet])

/-- Literal radiation input of the actual evolved noisy physical density,
using the SAME currentChart/dropHole that the temporal decoder consumes. -/
def emittedInput (prepH : Bool) :
    Density (Basis (Fin 1) × Basis (Radiation noisyOrder noisyClock.val)) :=
  QuantumOutput.dropHole ((emittedPhysical prepH).reindex
    (QuantumOutput.currentChart (order:=noisyOrder) noisyClock))

/-- Actual source/radiation map, derived from physical evolution, the earned
formation trace, and the accepted reference/radiation chart identity. -/
theorem emitted_input_return (prepH : Bool) :
    emittedInput prepH = (earlyInput prepH).reindex
      (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv emittedWire)) := by
  have hearly : earlyInput prepH =
      (((noisySchedule prepH).state
        (coherentAveragedInitial (D:=Fin 1) (F:=Fin 0) (Z:=Fin 1)) noisyClock.val).reindex
          (referenceAccessChart (accessSet (order:=noisyOrder) noisyClock ∅))).marginalRight := by
    unfold earlyInput jointAt
    rw [coherent_trace_referenceAccess,state_trace_formation]
  have hchart : emittedInput prepH =
      ((((noisySchedule prepH).state
        (coherentAveragedInitial (D:=Fin 1) (F:=Fin 0) (Z:=Fin 1)) noisyClock.val).reindex
          (LegalSchedule.chart noisyOrder noisyClock.val)).reindex
            (jointRadiationChart _ _ (Basis (Fin 1)))).marginalRight := by
    apply density_ext
    ext ⟨r,a⟩ ⟨s,b⟩
    rfl
  have hr : (earlyInput prepH).reindex
      (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv emittedWire)) =
      ((((noisySchedule prepH).state
        (coherentAveragedInitial (D:=Fin 1) (F:=Fin 0) (Z:=Fin 1)) noisyClock.val).reindex
          (LegalSchedule.chart noisyOrder noisyClock.val)).reindex
            (jointRadiationChart _ _ (Basis (Fin 1)))).marginalRight := by
    rw [hearly]
    simpa only [emittedWire,accessSet_empty,radiationSelection] using
      reference_radiation_return (physicalOrder:=noisyOrder) noisyClock
        ((noisySchedule prepH).state
          (coherentAveragedInitial (D:=Fin 1) (F:=Fin 0) (Z:=Fin 1)) noisyClock.val)
  exact hchart.trans hr.symm

/-- Every bounded native code on the literal actual emitted radiation obeys
the unrestricted-channel bound. Only a named wire reindex precedes its actual
quantumCodeFamily; no finite-code maximum is substituted for the optimum. -/
theorem emitted_code_upper {cap depth : ℕ}
    (code : QuantumCode (Radiation noisyOrder noisyClock.val) (Fin 1) cap depth) :
    quantumBellFidelity (quantumCodeRun code (emittedInput true))≤noisyQ := by
  letI : Fintype (MultiHistory code.1.2.1.val) :=
    SixBirdsBH.Instruments.programHistoryFintype _
  letI : Fintype (Unselected code.1.2.2.1) := inferInstance
  letI : Fintype (Basis (Unselected code.1.2.2.1)) := inferInstance
  let C := reindexFamily (wireBasisEquiv emittedWire)
  let M := quantumCodeFamily code
  have h := FidelityReturn.every_actual_physical_channel_le
    (C.comp M)
  have hi : (C.withReference (Basis (Fin 1))).apply (earlyInput true)=emittedInput true :=
    (reindexFamily_reference (wireBasisEquiv emittedWire) (earlyInput true)).trans
      (emitted_input_return true).symm
  have hr := (KrausFamily.comp_reference_apply C M (earlyInput true)).trans
    ((congrArg (fun sigma => (M.withReference (Basis (Fin 1))).apply sigma) hi).trans
      (quantumCodeFamily_run code (emittedInput true)))
  exact (congrArg quantumBellFidelity hr).symm.trans_le h

section DecoderInterpretation

variable {F : Fin 3 → Type} [∀ t,Fintype (F t)]
  (Ω K : Sigma F → Type) [∀ i,Fintype (Ω i)] [∀ i,DecidableEq (Ω i)]
  [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]
  (support : Sigma F → Finset NoisyPhysical)
  (primitive : ∀ i : Sigma F,
    SixBirdsBH.Instruments.Instrument (Basis (Selected (support i)))
      (Basis (Selected (support i))) (Ω i) (K i))

/-- The native schedule is ONLY the decoder-instruction interpretation
parameter. The input is the actual noisy GateSchedule density at its earned
cut; no source-evolution equivalence between the two schedules is assumed.
The actual selected-output return, tolerance predicate, and all-channel upper
bound concern the SAME code and SAME emitted source. -/
theorem emitted_native_code_return (decoderSchedule : NativeSchedule noisyOrder)
    {cap depth : ℕ}
    (code : QuantumCode (Radiation noisyOrder noisyClock.val) (Fin 1) cap depth)
    (epsilon : ℝ) :
    QuantumOutput.dropHole
      (QuantumOutput.nativeCodeAtCut Ω K support primitive decoderSchedule noisyClock code
        (emittedPhysical true)) = quantumCodeRun code (emittedInput true) ∧
    ((0≤epsilon ∧ epsilon≤1 ∧ 1-epsilon≤quantumBellFidelity
      (QuantumOutput.dropHole
        (QuantumOutput.nativeCodeAtCut Ω K support primitive decoderSchedule noisyClock code
          (emittedPhysical true)))) ↔ QuantumApproxSuccess (emittedInput true) code epsilon) ∧
    quantumBellFidelity (QuantumOutput.dropHole
      (QuantumOutput.nativeCodeAtCut Ω K support primitive decoderSchedule noisyClock code
        (emittedPhysical true)))≤noisyQ := by
  have h := QuantumOutput.native_code_fidelity_return Ω K support primitive
    decoderSchedule noisyClock code (emittedPhysical true) epsilon
  refine ⟨h.1,h.2.2,?_⟩
  rw [h.1]
  exact emitted_code_upper code

end DecoderInterpretation

#print axioms AttainedOptimum
#print axioms ChannelTarget
#print axioms infidelity
#print axioms certificate_bounds
#print axioms channel_tolerance_iff
#print axioms zero_infidelity_iff_exact
#print axioms exact_certificate
#print axioms noisy_clock_certificate
#print axioms unprepared_certificate
#print axioms noisy_deficit_profile
#print axioms noisy_clock_tolerance
#print axioms noisy_earliest_boundary
#print axioms noisy_native_separation
#print axioms emittedPhysical
#print axioms emittedWire
#print axioms emittedInput
#print axioms emitted_input_return
#print axioms emitted_code_upper
#print axioms emitted_native_code_return

end SixBirdsBH.Closure.Translation.RecoveryTolerance
