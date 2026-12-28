import SixBirdsBH.Closure.Approximate.NativeMomentTail
import SixBirdsBH.Closure.Approximate.NativeSourceReturn
import SixBirdsBH.Closure.Approximate.NativePersistence
import SixBirdsBH.Closure.Approximate.NativeMinimum
import SixBirdsBH.Closure.Translation.QuantumOutput

/-! Approximate closure on the actual retained native source.

The law endpoint starts from RAW purity means, not desired entropy or TV.
The recovery endpoint uses the original Ref and actual emitted wires, a
literal paid code and its score, and complete all-output zero-code bounds.
The original saturation time and clamped Hawking successor are retained.

The MM/Haar mean and coupling estimates, native positive-gap synthesis,
and prescribed field/polar receiver are proved in the companion mathematical
returns at the accepted source/analytic boundary. They are not new kernel
probability, diamond-norm or PDE formalizations. Optional physical readouts
retain their exact matching certificates; this root does not value them.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.Approximate
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Prediction SixBirdsBH.Prediction.EntropyConditional
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Limits.NativeSaturationTime SixBirdsBH.Limits.NativeRoundedSaturation
open SixBirdsBH.Limits.NativePurityLower SixBirdsBH.Limits.UniformPurity
open SixBirdsBH.Limits.Hiddenness.NativeBinReturn
open NativeLaw NativeSourceReturn
open SixBirdsBH.Singularity.Crowding (TV)
attribute [local instance] Classical.propDecidable

variable {Z : Type} [Fintype Z] [DecidableEq Z] {n L : ℕ}
local instance : Nonempty (Physical Z) := ⟨.inl 0⟩
variable (order : Physical Z ≃ Fin (n+1))

def momentTail (N ell t : ℕ) (mean : ℝ) : ℝ :=
  ((2 : ℝ)^tropicalCeiling N ell t * mean-1)/binDelta 2

def classicalMomentSum (W : Finset (EvaporationClock (n+1)))
    (mean : EvaporationClock (n+1) → CCatalog → ℝ) : ℝ :=
  ∑ c,if c∈W then 0 else ∑ l,momentTail (n+1) 0 c.val (mean c l)
def quantumMomentSum (W : Finset (EvaporationClock (n+1)))
    (mean : EvaporationClock (n+1) → QCatalog → ℝ) : ℝ :=
  ∑ c,if c∈W then 0 else ∑ f,momentTail (n+1) 1 c.val (mean c f)

/-- The original classical source under an arbitrary NONUNIFORM word law. -/
theorem classical_raw_mean_return (nu : FiniteLaw (History order L))
    (W : Finset (EvaporationClock (n+1)))
    (mean : EvaporationClock (n+1) → CCatalog → ℝ)
    (hmean : ∀ c l,(∑ x,nu.mass x *
      nativePrefixPurity (physicalCut order c.val) order x c.val
        (classicalScheduleInitial (Z:=Z) l.1 l.2).marginalRight) ≤ mean c l) :
    classicalDeficitSum order nu W ≤ classicalMomentSum W mean := by
  unfold classicalDeficitSum classicalMomentSum
  apply Finset.sum_le_sum
  intro c _
  by_cases hc : c∈W
  · simp only [if_pos hc,le_refl]
  · simp only [if_neg hc]
    apply Finset.sum_le_sum
    intro l _
    simpa only [ClassicalBad,not_lt,Fintype.card_fin,add_zero,momentTail] using
      NativeMomentTail.arbitrary_law_quarter_tail order nu
        (classicalScheduleInitial (Z:=Z) l.1 l.2)
        (classicalScheduleInitial_pure l.1 l.2) c (mean c l) 0
        (by simpa only [add_zero] using hmean c l)

/-- Original quantum source: the diary reference remains in the complement. -/
theorem quantum_raw_mean_return (nu : FiniteLaw (History order L))
    (W : Finset (EvaporationClock (n+1)))
    (mean : EvaporationClock (n+1) → QCatalog → ℝ)
    (hmean : ∀ c f,(∑ x,nu.mass x *
      nativePrefixPurity (physicalCut order c.val) order x c.val
        (quantumScheduleInitial (D:=Fin 1) (Z:=Z) f).marginalRight) ≤ mean c f) :
    quantumDeficitSum order nu W ≤ quantumMomentSum W mean := by
  unfold quantumDeficitSum quantumMomentSum
  apply Finset.sum_le_sum
  intro c _
  by_cases hc : c∈W
  · simp only [if_pos hc,le_refl]
  · simp only [if_neg hc]
    apply Finset.sum_le_sum
    intro f _
    simpa only [QuantumBad,not_lt,Fintype.card_fin,add_zero,momentTail] using
      NativeMomentTail.arbitrary_law_quarter_tail order nu
        (quantumScheduleInitial (D:=Fin 1) (Z:=Z) f)
        (quantumScheduleInitial_pure f) c (mean c f) 0
        (by simpa only [add_zero] using hmean c f)

/-- RAW source means earn BOTH actual joint and weighted conditional TV.
The clock denominator includes the absorbing terminal. -/
theorem classical_mean_to_law (nu : FiniteLaw (History order L))
    (kappa : FiniteLaw CCatalog) (W : Finset (EvaporationClock (n+1)))
    (hterminal : terminalClock (n+1)∉W)
    (mean : EvaporationClock (n+1) → CCatalog → ℝ)
    (hmean : ∀ c l,(∑ x,nu.mass x *
      nativePrefixPurity (physicalCut order c.val) order x c.val
        (classicalScheduleInitial (Z:=Z) l.1 l.2).marginalRight) ≤ mean c l) :
    TV (classicalJoint order (classicalLaw order nu kappa (FiniteLaw.uniform _)))
        (classicalCandidate order (classicalLaw order nu kappa (FiniteLaw.uniform _))) ≤
        ((W.card : ℝ)+classicalMomentSum W mean)/(n+2) ∧
      classicalWeightedTV order (classicalLaw order nu kappa (FiniteLaw.uniform _)) ≤
        ((W.card : ℝ)+classicalMomentSum W mean)/(n+2) := by
  have h := (classical_uniform_return order nu kappa W hterminal).trans
    (div_le_div_of_nonneg_right
      (add_le_add (le_refl _) (classical_raw_mean_return order nu W mean hmean))
      (by positivity : (0 : ℝ)≤n+2))
  exact ⟨h,by rw [classical_weighted_eq_jointTV]; exact h⟩

theorem quantum_mean_to_law (nu : FiniteLaw (History order L))
    (kappa : FiniteLaw QCatalog) (W : Finset (EvaporationClock (n+1)))
    (hterminal : terminalClock (n+1)∉W)
    (mean : EvaporationClock (n+1) → QCatalog → ℝ)
    (hmean : ∀ c f,(∑ x,nu.mass x *
      nativePrefixPurity (physicalCut order c.val) order x c.val
        (quantumScheduleInitial (D:=Fin 1) (Z:=Z) f).marginalRight) ≤ mean c f) :
    TV (quantumJoint order (quantumLaw order nu kappa (FiniteLaw.uniform _)))
        (quantumCandidate order (quantumLaw order nu kappa (FiniteLaw.uniform _))) ≤
        ((W.card : ℝ)+quantumMomentSum W mean)/(n+2) ∧
      quantumWeightedTV order (quantumLaw order nu kappa (FiniteLaw.uniform _)) ≤
        ((W.card : ℝ)+quantumMomentSum W mean)/(n+2) := by
  have h := (quantum_uniform_return order nu kappa W hterminal).trans
    (div_le_div_of_nonneg_right
      (add_le_add (le_refl _) (quantum_raw_mean_return order nu W mean hmean))
      (by positivity : (0 : ℝ)≤n+2))
  exact ⟨h,by rw [quantum_weighted_eq_jointTV]; exact h⟩

/-- Only a named-wire chart, preserving bit values. No rotation is free. -/
def diaryWire : Fin 1 ≃ Unit where
  toFun _ := ()
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

def originalReferenceCut (c : EvaporationClock (n+1)) :
    (Basis (Physical Z) × Basis (Fin 1)) ≃
      ((Basis (Fin 1) × Basis (Radiation order c.val)) × Basis (Hole order c.val)) :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (cutBasisEquiv (physicalCut order c.val))).trans
      (Equiv.prodAssoc _ _ _).symm)

/-- Actual original Ref/radiation density, with ALL unavailable Hole traced.
The same sampled native source is retained; clock zero precedes its first word. -/
def radiationSource (x : History order L) (c : EvaporationClock (n+1)) :
    Density (Basis Unit × Basis (Radiation order c.val)) :=
  (((physicalEvolution
      (quantumScheduleInitial (D:=Fin 1) (Z:=Z) (fun i : Fin 0=>Fin.elim0 i))
      ((nativeSampledSchedule order x).prefixMatrix c.val)
      ((nativeSampledSchedule order x).prefix_isometry c.val)).reindex
        (originalReferenceCut order c)).marginalRight).reindex
          (Equiv.prodCongr (wireBasisEquiv diaryWire) (Equiv.refl _))

/-- Genuine paid over-budget return on THIS emitted source. Its inputs are
a literal code's numerical Bell score and all-wire zero-code tests. -/
theorem original_zero_over_budget (x : History order L) (c : EvaporationClock (n+1))
    {cap depth : ℕ} (code : CoherentCircuit.Code (Radiation order c.val) Unit cap depth)
    (theta : ℝ) (htheta : 3/10<theta ∧ theta<1/3)
    (href : (radiationSource order x c).marginalRight=maximallyMixed (Basis Unit))
    (hwire : ∀ q : Radiation order c.val,
      quantumBellFidelity (SourceIndependence.ZeroCodeScope.physicalOutput q
        (radiationSource order x c))≤1/2)
    (hscore : 7/8≤quantumBellFidelity
      (quantumCodeRun code.val (radiationSource order x c))) :
    NativeStatus.status cap 0 (radiationSource order x c) theta .overBudget := by
  have hc : CoherentCircuit.ApproxSuccess code (radiationSource order x c) theta := by
    refine ⟨by linarith [htheta.1],by linarith [htheta.2],?_⟩
    linarith [htheta.1]
  exact NativeStatus.zero_over_budget _ theta code hc
    (NativeStatus.no_zero_approx _ href (1/2) theta (by norm_num) hwire
      (by linarith [htheta.2]))

/-- Original quantum saturation clock, including its actual physical purity.
Every post-hit active transition disagrees with the CLAMPED Hawking rule. -/
theorem original_quantum_hawking_wrong (x : History order L)
    (f : QCatalog) (t : ℕ)
    (hst : roundedTime 1 (by decide) order x
      (quantumScheduleInitial (D:=Fin 1) (Z:=Z) f)
      (by simpa only [one_div] using
        quantum_original_physical_purity (D:=Fin 1) (Z:=Z) f) ≤ t)
    (ht : t<n+1) :
    roundedEntropy 1 order x
        (quantumScheduleInitial (D:=Fin 1) (Z:=Z) f).marginalRight (t+1) <
      min (roundedEntropy 1 order x
        (quantumScheduleInitial (D:=Fin 1) (Z:=Z) f).marginalRight t+1) (n+1 : ℝ) :=
  NativePersistence.roundedTime_hawking_wrong 1 (by decide) order x
    (quantumScheduleInitial (D:=Fin 1) (Z:=Z) f) (quantumScheduleInitial_pure f)
    (by simpa only [one_div] using
      quantum_original_physical_purity (D:=Fin 1) (Z:=Z) f) t hst ht

/-- End-to-end finite conditional return: independent raw means, actual
same-source wire tests and a literal paid code give law AND access results.
The support subtype makes the operational word an atom of the SAME law.
Source-specific estimates and positive-gap compilation construct the inputs
in the companion return; no target predicate is an admission field. -/
theorem original_conditional_return (nu : FiniteLaw (History order L))
    (kC : FiniteLaw CCatalog) (kQ : FiniteLaw QCatalog)
    (W : Finset (EvaporationClock (n+1))) (hterminal : terminalClock (n+1)∉W)
    (meanC : EvaporationClock (n+1) → CCatalog → ℝ)
    (meanQ : EvaporationClock (n+1) → QCatalog → ℝ)
    (hC : ∀ c l,(∑ x,nu.mass x *
      nativePrefixPurity (physicalCut order c.val) order x c.val
        (classicalScheduleInitial (Z:=Z) l.1 l.2).marginalRight) ≤ meanC c l)
    (hQ : ∀ c f,(∑ x,nu.mass x *
      nativePrefixPurity (physicalCut order c.val) order x c.val
        (quantumScheduleInitial (D:=Fin 1) (Z:=Z) f).marginalRight) ≤ meanQ c f)
    (x : {x : History order L // 0<nu.mass x}) (c : EvaporationClock (n+1))
    {cap depth : ℕ} (code : CoherentCircuit.Code (Radiation order c.val) Unit cap depth)
    (theta : ℝ) (htheta : 3/10<theta ∧ theta<1/3)
    (href : (radiationSource order x.val c).marginalRight=maximallyMixed (Basis Unit))
    (hwire : ∀ q : Radiation order c.val,
      quantumBellFidelity (SourceIndependence.ZeroCodeScope.physicalOutput q
        (radiationSource order x.val c))≤1/2)
    (hscore : 7/8≤quantumBellFidelity
      (quantumCodeRun code.val (radiationSource order x.val c))) :
    classicalWeightedTV order (classicalLaw order nu kC (FiniteLaw.uniform _)) ≤
        ((W.card : ℝ)+classicalMomentSum W meanC)/(n+2) ∧
      quantumWeightedTV order (quantumLaw order nu kQ (FiniteLaw.uniform _)) ≤
        ((W.card : ℝ)+quantumMomentSum W meanQ)/(n+2) ∧
      ∃ hex : NativeMinimum.HasFiniteDecoder cap (radiationSource order x.val c) theta,
        1≤NativeMinimum.minimumDepth cap (radiationSource order x.val c) theta hex ∧
        NativeMinimum.minimumDepth cap (radiationSource order x.val c) theta hex≤depth ∧
        ∀ budget,NativeStatus.status cap budget (radiationSource order x.val c) theta .overBudget ↔
          budget<NativeMinimum.minimumDepth cap (radiationSource order x.val c) theta hex := by
  refine ⟨(classical_mean_to_law order nu kC W hterminal meanC hC).2,
    (quantum_mean_to_law order nu kQ W hterminal meanQ hQ).2,?_⟩
  have hc : CoherentCircuit.ApproxSuccess code (radiationSource order x.val c) theta := by
    refine ⟨by linarith [htheta.1],by linarith [htheta.2],?_⟩
    linarith [htheta.1]
  let hex : NativeMinimum.HasFiniteDecoder cap (radiationSource order x.val c) theta :=
    ⟨depth,code,hc⟩
  have hzero := original_zero_over_budget order x.val c code theta htheta href hwire hscore
  have hpos := (NativeMinimum.over_budget_iff cap 0 _ theta hex).mp hzero
  exact ⟨hex,hpos,NativeMinimum.minimum_le_success cap _ theta hex code hc,
    fun budget=>NativeMinimum.over_budget_iff cap budget _ theta hex⟩

#print axioms classical_raw_mean_return
#print axioms quantum_raw_mean_return
#print axioms classical_mean_to_law
#print axioms quantum_mean_to_law
#print axioms radiationSource
#print axioms original_zero_over_budget
#print axioms original_quantum_hawking_wrong
#print axioms original_conditional_return

end SixBirdsBH.Closure.Approximate
