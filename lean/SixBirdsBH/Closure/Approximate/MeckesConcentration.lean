import SixBirdsBH.Closure.Approximate.SelectedInstanceChecks
import SixBirdsBH.Closure.Approximate.SelectedBudgetLimit
import Mathlib.Probability.Independence.Basic

/-! Meckes–Meckes, arXiv:1210.2681v3, Corollary 17. The external
statement uses independent Haar matrices and the product Hilbert–Schmidt
metric. Its specialization below uses the declared physical basis. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory

namespace SixBirdsBH.Closure.Approximate.MeckesConcentration
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open NativeLaw SelectedEarlyEstimate SelectedEarlyFailure

local instance matrixMeasurable (I : Type) [Fintype I] [DecidableEq I] :
    MeasurableSpace (CMatrix I I) := borel _
local instance matrixBorel (I : Type) [Fintype I] [DecidableEq I] :
    BorelSpace (CMatrix I I) := ⟨rfl⟩

/-- Corollary 17 in random-variable form. The finite nonempty family of
nonempty matrix index sets specifies the dimensions without choosing bases. -/
def MeckesMeckesCor17 : Prop :=
  ∀ (k : Type) [Fintype k] [Nonempty k] (I : k → Type)
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] [∀ j, Nonempty (I j)]
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : ∀ j, Ω → Matrix.unitaryGroup (I j) ℂ),
    (∀ j, MeasurePreserving (U j) μ (frameHaar (I := I j))) →
    iIndepFun U μ →
    ∀ (F : (∀ j, Matrix.unitaryGroup (I j) ℂ) → ℝ) (L : ℝ), 0 < L →
    (∀ u v, |F v - F u| ≤ L * Real.sqrt (∑ j, hsNorm ((v j).val - (u j).val) ^ 2)) →
    ∀ t : ℝ, 0 < t →
    (μ {ω | (∫ x, F (fun j => U j x) ∂μ) + t ≤ F (fun j => U j ω)}).toReal ≤
      Real.exp (-(↑(Finset.univ.inf' Finset.univ_nonempty (fun j => Fintype.card (I j))) : ℝ) *
        t ^ 2 / (12 * L ^ 2))

open scoped Matrix.Norms.Frobenius in
private theorem hsNorm_nonneg {I : Type} [Fintype I] [DecidableEq I] (A : CMatrix I I) :
    0 ≤ hsNorm A := norm_nonneg A

theorem selected_haar_concentration (published : MeckesMeckesCor17)
    (Z : Type) [Fintype Z] [DecidableEq Z] : HaarConcentration Z := by
  let I := Basis (Physical Z)
  let μ := frameHaar (I := I)
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_frameHaar
  intro F _ hLip t ht
  have h := published Unit (fun _ => I) (SourceUnitary Z) μ (fun _ => id)
    (fun _ => MeasurePreserving.id μ) iIndepFun.of_subsingleton
    (fun u => F (u ())) 2 (by norm_num) (by
      intro u v
      have hn : 0 ≤ hsNorm ((v ()).val - (u ()).val) := hsNorm_nonneg _
      simpa [Real.sqrt_sq hn] using hLip (u ()) (v ())) t ht
  norm_num [I, μ, Finset.inf'_const] at h ⊢
  exact h

open SelectedInstanceChecks SelectedEntropy127 SelectedNativeHistory
open SixBirdsBH.Limits.EarlyClassical

/-- On one retained native draw all six tests pass with probability above 99%. -/
theorem six_checks_from_cor17 (published : MeckesMeckesCor17) :
    ∃ net : Source, (99/100:ℝ) < eventMass (selectedLaw emissionOrder paddingWire net)
      (fun x => ∀ i, ¬failedCheck x i) := by
  obtain ⟨net⟩ := source_exists
  exact ⟨net, selected_six_checks_pass net (selected_haar_concentration published _)⟩

open Filter SelectedBudgetLimit SelectedEarlyOperational
open scoped Topology

/-- The same product concentration theorem pays the bracket input at every width. -/
theorem bracket_limit_from_cor17 (published : MeckesMeckesCor17)
    (order : ∀ h : ℕ, Physical (Fin (2*h)) ≃ Fin (2*h+1))
    (q : ∀ h : ℕ, Physical (Fin (2*h))) (net : ∀ h : ℕ, SelectedExactRecovery.Source (2*h)) :
    Tendsto (fun h => eventMass (selectedLaw (order h) (q h) (net h))
      (fun x => ¬operationalBudgetBracket (order h) x (buffer h))) atTop (𝓝 0) :=
  selected_bracket_probability_limit order q net (fun _ => selected_haar_concentration published _)

#print axioms six_checks_from_cor17
#print axioms bracket_limit_from_cor17
#print axioms selected_haar_concentration
end SixBirdsBH.Closure.Approximate.MeckesConcentration
