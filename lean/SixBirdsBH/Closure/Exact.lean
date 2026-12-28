import SixBirdsBH.Closure.Exact.Law
import SixBirdsBH.Closure.SourceIndependence
import SixBirdsBH.Closure.Translation

/-! Exact finite conditional closure with actual sufficient inputs.
The exact row-recognition premise is explicit. It is constructed from raw
entropy on the finite witness below, not deduced from the selected MM design.
All resource and recovery coordinates use the original source and language.
Optional physical/operational certificates keep their own matching gates. -/
noncomputable section
open scoped BigOperators ENNReal Matrix Kronecker

namespace SixBirdsBH.Closure.Exact
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.Decoding.PartialCutCoherentCompiler
attribute [local instance] Classical.propDecidable

variable {D F Z E H : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] [Fintype E] [DecidableEq E]
  [Fintype H] [DecidableEq H] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- This is a CONCLUSION on the actual original sources, not a supplied A
field. It includes a literal attained decoder and every-smaller-budget
exclusion, and never calls pre-boundary semantic absence over-budget. -/
def ResourceReturn (S : LegalSchedule order) (cap : ℕ) : Prop :=
  ∀ c : EvaporationClock n,
    (CoherentRecovery (Translation.Status.source S c) ↔ coherentCollapseTime S≤c.val) ∧
    (Translation.Status.optionalDepth cap (Translation.Status.source S c)=none ↔
      c.val<coherentCollapseTime S) ∧
    (coherentCollapseTime S≤c.val →
      ∃ d,Translation.Status.optionalDepth cap (Translation.Status.source S c)=some d ∧
        d≤compilationBound (order:=order) c ∅ ∧
        ∃ code : CoherentCircuit.Code (Selected (accessSet (order:=order) c ∅)) D cap d,
          CoherentCircuit.ExactSuccess code (Translation.Status.source S c) ∧
          multiGateDepth code.val.1.2.1.val=d ∧
          (∀ b,b<d → ¬∃ other : CoherentCircuit.Code
            (Selected (accessSet (order:=order) c ∅)) D cap b,
              CoherentCircuit.ExactSuccess other (Translation.Status.source S c)) ∧
          ∀ budget,
            (Translation.Status.status cap budget (Translation.Status.source S c) .overBudget ↔
              budget<d) ∧
            (Translation.Status.status cap budget (Translation.Status.source S c) .accessible ↔
              d≤budget))

theorem resource_return (S : LegalSchedule order) (cap : ℕ) (hcap : Fintype.card D≤cap) :
    ResourceReturn S cap := by
  intro c
  refine ⟨(Translation.Recovery.coherent_radiation_channel_boundary S c).1,
    (Translation.Status.sufficient_cap_boundary S c cap hcap).2,?_⟩
  intro hc
  obtain ⟨d,hd,hbound⟩ := Translation.Status.after_collapse_minimum S c cap hcap hc
  obtain ⟨code,hcode,hbill,hexclude⟩ :=
    Translation.Status.optionalDepth_some_witness cap (Translation.Status.source S c) d hd
  refine ⟨d,hd,hbound,code,hcode,hbill,hexclude,?_⟩
  intro budget
  constructor
  · simpa [hd] using (Translation.Status.status_cases cap budget
      (Translation.Status.source S c)).2.2.1
  · simpa [hd] using (Translation.Status.status_cases cap budget
      (Translation.Status.source S c)).2.2.2

/-- Core exact conditional theorem. The statistical source premise is
separate from actual recovery minima and a justified actual Born readout.
No CoreTargets or zero residual is assumed as a field. -/
theorem conditional_closure (S : LegalSchedule order)
    (rho : H → Density (Basis (ClassicalWires D F Z) × Basis E))
    (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ)
    (hGamma : Law.Gamma S rho mu m)
    (t : EvaporationClock n) (h0 : H)
    (out : Radiation order t.val) (inside : Hole order t.val)
    (theta : ℝ) (htheta : 0≤theta ∧ theta≤1)
    (hBorn : 1-theta≤
      ((luders SixBirdsBH.Access.binaryBellPOVM SixBirdsBH.Access.binary_bell_projective).withReference
        (Basis E)).probability true
          (Translation.Smoothness.retainedPair S (rho h0) t out inside))
    (cap : ℕ) (hcap : Fintype.card D≤cap) :
    Translation.CoreTargets S rho mu (islandKernel m) t
      (descriptiveBudget S t) (operationalBudget S t) (coherentBudget S t)
      h0 out inside theta ∧
    Translation.coreResidual S rho mu (islandKernel m) t
      (descriptiveBudget S t) (operationalBudget S t) (coherentBudget S t)
      h0 out inside theta=(0,0,0,0,0,0) ∧
    ResourceReturn S cap ∧
    (∀ candidate : GridState n → FiniteLaw (GridState n),
      (∀ other,Law.loss S rho mu candidate≤Law.loss S rho mu other) ↔
        ∀ y,0<(mu.push (Translation.EntropyLaw.observation S rho)).mass y →
          candidate y=islandKernel m y) := by
  have hHidden := Law.hiddenness_zero S rho mu m hGamma
  have hSmooth : Translation.Smoothness.Threshold S (rho h0) t out inside theta := by
    refine ⟨htheta.1,htheta.2,?_⟩
    rwa [Translation.Smoothness.actual_bell_probability] at hBorn
  have hTargets : Translation.CoreTargets S rho mu (islandKernel m) t
      (descriptiveBudget S t) (operationalBudget S t) (coherentBudget S t)
      h0 out inside theta := by
    exact ⟨(Translation.EntropyLaw.hiddenness_zero_iff S rho mu).mp hHidden,hGamma,
      ((Translation.Recovery.targets_iff_minima S t (descriptiveBudget S t)).1).mpr le_rfl,
      ((Translation.Recovery.targets_iff_minima S t (operationalBudget S t)).2.1).mpr le_rfl,
      ((Translation.Recovery.targets_iff_minima S t (coherentBudget S t)).2.2).mpr le_rfl,hSmooth⟩
  exact ⟨hTargets,(Translation.core_translation S rho mu (islandKernel m) t
    (descriptiveBudget S t) (operationalBudget S t) (coherentBudget S t)
    h0 out inside theta htheta.1 htheta.2).mpr hTargets,
    resource_return S cap hcap,
    fun candidate=>Law.predictive_minimum_iff S rho mu m hGamma candidate⟩

section ActualInstance
open SourceIndependence

/-- Exact statistical input is earned from the actual ORIGINAL raw quantum
entropy path. This witness is a separate source from the selected MM prior. -/
theorem original_quantum_gamma (mu : FiniteLaw (EvaporationClock 5 × Unit)) :
    Law.Gamma RainbowFiveOriginal.schedule originalQuantumSource mu 1 := by
  apply Law.gamma_of_entropy_path RainbowFiveOriginal.schedule originalQuantumSource mu 1
  intro u c
  rw [originalQuantumSource,RainbowFiveOriginal.quantum_entropy]
  fin_cases c <;> norm_num

theorem original_classical_gamma (mu : FiniteLaw (EvaporationClock 5 × Fin 2)) :
    Law.Gamma RainbowFiveOriginal.schedule originalClassicalSource mu 0 := by
  apply Law.gamma_of_entropy_path RainbowFiveOriginal.schedule originalClassicalSource mu 0
  intro d c
  rw [originalClassicalSource,RainbowFiveOriginal.classical_entropy]
  fin_cases c <;> norm_num

/-- The actual reference-bearing named-pair probability supplies the smoothness
input; it is not inferred from the universal monogamy inequality. -/
theorem original_Born_input :
    1-(3/10 : ℝ)≤
      ((luders SixBirdsBH.Access.binaryBellPOVM SixBirdsBH.Access.binary_bell_projective).withReference
        (Basis (Fin 1))).probability true
          (Translation.Smoothness.retainedPair RainbowFiveOriginal.schedule
            (originalQuantumSource ()) RainbowFivePair.clock
              RainbowFivePair.originalOutgoing RainbowFivePair.originalInterior) := by
  rw [Translation.Smoothness.actual_bell_probability]
  change 1-(3/10 : ℝ)≤Translation.Smoothness.fidelity RainbowFiveOriginal.schedule
    (quantumScheduleInitial (D:=Fin 1) (Z:=Fin 4) RainbowFiveOriginal.formation)
      RainbowFivePair.clock RainbowFivePair.originalOutgoing RainbowFivePair.originalInterior
  rw [RainbowFivePair.original_fidelity]
  norm_num

/-- A genuine nonempty exact original finite instance, with full-support
clock prior and actual original budget values at the declared pre-Page pair.
No MM/exposure or optional physical certificate is assigned to this witness. -/
theorem original_complete_instance :
    let mu := FiniteLaw.uniform (EvaporationClock 5 × Unit)
    Law.Gamma RainbowFiveOriginal.schedule originalQuantumSource mu 1 ∧
    Translation.CoreTargets RainbowFiveOriginal.schedule originalQuantumSource mu
      (islandKernel 1) RainbowFivePair.clock 1 1 1 ()
        RainbowFivePair.originalOutgoing RainbowFivePair.originalInterior (3/10) ∧
    ResourceReturn RainbowFiveOriginal.schedule 1 ∧
    (∀ candidate : GridState 5 → FiniteLaw (GridState 5),
      (∀ other,Law.loss RainbowFiveOriginal.schedule originalQuantumSource mu candidate≤
        Law.loss RainbowFiveOriginal.schedule originalQuantumSource mu other) ↔
      ∀ y,0<(mu.push (Translation.EntropyLaw.observation RainbowFiveOriginal.schedule
        originalQuantumSource)).mass y → candidate y=islandKernel 1 y) := by
  let mu := FiniteLaw.uniform (EvaporationClock 5 × Unit)
  have h := conditional_closure RainbowFiveOriginal.schedule originalQuantumSource mu 1
    (original_quantum_gamma mu) RainbowFivePair.clock ()
    RainbowFivePair.originalOutgoing RainbowFivePair.originalInterior (3/10)
    (by norm_num) original_Born_input 1 (by decide)
  have hb := RainbowFiveOriginal.original_budgets RainbowFivePair.clock
  have ht : (if RainbowFivePair.clock.val≤2 then 1 else 0)=(1 : ℕ) := by decide
  rw [ht] at hb
  rw [hb.1,hb.2.1,hb.2.2] at h
  exact ⟨original_quantum_gamma mu,h.1,h.2.2.1,h.2.2.2⟩

end ActualInstance

#print axioms resource_return
#print axioms conditional_closure
#print axioms original_quantum_gamma
#print axioms original_classical_gamma
#print axioms original_Born_input
#print axioms original_complete_instance

end SixBirdsBH.Closure.Exact
