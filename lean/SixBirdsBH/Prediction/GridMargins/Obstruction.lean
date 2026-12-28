import SixBirdsBH.Prediction.GridMargins.Control

noncomputable section
open scoped ENNReal
namespace SixBirdsBH.Prediction.GridMargins
open SixBirdsBH.Evaporation SixBirdsBH.Information SixBirdsBH.Prediction
open Filter

/-- Literal original m=1,k=0 source, with j fixed blank physical wires. -/
def exampleOrder (j : ℕ) : ClassicalWires (Fin 1) (Fin 0) (Fin j) ≃ Fin (j+1) :=
  Fintype.equivOfCardEq (by simp [ClassicalWires,Nat.add_comm])

def exampleSchedule (j : ℕ) : LegalSchedule (exampleOrder j) := ⟨fun _=>[]⟩
def exampleSchedules (j : ℕ) (_ : Unit) : LegalSchedule (exampleOrder j) := exampleSchedule j

def exampleLaw : FiniteLaw (Unit × ((Fin 1→Bool)×(Fin 0→Bool))) := FiniteLaw.uniform _

/-- This is the actual conditional KL of the original source, not a custom score. -/
def exampleLoss (j r : ℕ) (η : ℝ) (hη : 0<η) (hη1 : η<1) : ℝ≥0∞ :=
  misspecification (exampleLaw.atClock (lastClock (j+1))) (classicalHidden (exampleSchedules j) r)
    (fun h => FiniteLaw.point (classicalHidden (exampleSchedules j) r (scheduleMicroNext h)))
    (kernel η hη hη1)

theorem example_loss_exact (j r : ℕ) (hr : 0<r) (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (exampleLoss j r η hη hη1).toReal=Real.log ((r*(j+1)+1:ℕ)/η) :=
  classical_last_KL (exampleSchedules j) exampleLaw (by omega) hr η hη hη1

theorem example_loss_finite (j r : ℕ) (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    exampleLoss j r η hη hη1≠∞ :=
  classical_last_KL_finite (exampleSchedules j) exampleLaw (by omega) η hη hη1

/-- At fixed physical N=1, finer allowed grids make the original loss unbounded. -/
theorem no_grid_independent_bound (η : ℝ) (hη : 0<η) (hη1 : η<1) (B : ℝ) :
    ∃ r : ℕ, 0<r ∧ B<(exampleLoss 0 r η hη hη1).toReal := by
  obtain ⟨M,hM,hB⟩ := mismatch_cost_unbounded η hη B
  refine ⟨M-1,by omega,?_⟩
  rw [example_loss_exact 0 (M-1) (by omega) η hη hη1]
  have he : (M-1)*(0+1)+1=M := by omega
  simpa only [he,mismatchCost] using hB

/-- At epsilon=1, actual original sources of increasing physical size also diverge. -/
theorem no_size_independent_bound (η : ℝ) (hη : 0<η) (hη1 : η<1) (B : ℝ) :
    ∃ j : ℕ, B<(exampleLoss j 1 η hη hη1).toReal := by
  obtain ⟨M,hM,hB⟩ := mismatch_cost_unbounded η hη B
  refine ⟨M-2,?_⟩
  rw [example_loss_exact (M-2) 1 (by omega) η hη hη1]
  have he : 1*(M-2+1)+1=M := by omega
  simpa only [he,mismatchCost] using hB

private theorem log_sequence (η : ℝ) (hη : 0<η) :
    Tendsto (fun j : ℕ => Real.log (((j:ℝ)+2)/η)) atTop atTop := by
  have hn : Tendsto (fun j : ℕ => (j:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun _=>by linarith) tendsto_natCast_atTop_atTop
  exact Real.tendsto_log_atTop.comp (hn.atTop_div_const hη)

theorem grid_loss_tends_infinity (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    Tendsto (fun j : ℕ => (exampleLoss 0 (j+1) η hη hη1).toReal) atTop atTop := by
  convert log_sequence η hη using 1
  funext j
  rw [example_loss_exact 0 (j+1) (by omega) η hη hη1]
  congr 2
  push_cast
  ring

theorem size_loss_tends_infinity (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    Tendsto (fun j : ℕ => (exampleLoss j 1 η hη hη1).toReal) atTop atTop := by
  convert log_sequence η hη using 1
  funext j
  rw [example_loss_exact j 1 (by omega) η hη hη1]
  congr 2
  push_cast
  ring

variable {D F Z : Type*} {N r : ℕ} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {order : ClassicalWires D F Z ≃ Fin N}

/-- Known fixed S: the zero Shannon term is earned from actual source symmetry. -/
theorem fixed_classical_predictive (S : LegalSchedule order)
    (μ : FiniteLaw ((D→Bool)×(F→Bool))) (c : EvaporationClock N) (hc : c.val<N)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (predictiveLoss (μ.atClock c) (classical S r)
      (fun h=>FiniteLaw.point (classical S r (scheduleMicroNext h))) (kernel η hη hη1)).toReal=
    mismatchProbability (μ.atClock c) (fun h=>FiniteLaw.point (classical S r (scheduleMicroNext h)))
      (hawkNext ∘ classical S r)*mismatchCost (r*N+1) η+
    (1-mismatchProbability (μ.atClock c) (fun h=>FiniteLaw.point (classical S r (scheduleMicroNext h)))
      (hawkNext ∘ classical S r))*matchCost (r*N+1) η := by
  rw [markov_kl_decomposition,classical_intrinsic_zero,zero_add,
    emitting_KL_formula μ c hc _ (fun _=>rfl) η hη hη1,
    conditionalEntropy_zero_of_intrinsic_zero _ _ _ (classical_intrinsic_zero S r _),sub_zero]

theorem fixed_quantum_predictive (S : LegalSchedule order)
    (μ : FiniteLaw (F→Bool)) (c : EvaporationClock N) (hc : c.val<N)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (predictiveLoss (μ.atClock c) (quantum S r)
      (fun h=>FiniteLaw.point (quantum S r (scheduleMicroNext h))) (kernel η hη hη1)).toReal=
    mismatchProbability (μ.atClock c) (fun h=>FiniteLaw.point (quantum S r (scheduleMicroNext h)))
      (hawkNext ∘ quantum S r)*mismatchCost (r*N+1) η+
    (1-mismatchProbability (μ.atClock c) (fun h=>FiniteLaw.point (quantum S r (scheduleMicroNext h)))
      (hawkNext ∘ quantum S r))*matchCost (r*N+1) η := by
  rw [markov_kl_decomposition,quantum_intrinsic_zero,zero_add,
    emitting_KL_formula μ c hc _ (fun _=>rfl) η hη hη1,
    conditionalEntropy_zero_of_intrinsic_zero _ _ _ (quantum_intrinsic_zero S r _),sub_zero]

#print axioms example_loss_exact
#print axioms example_loss_finite
#print axioms no_grid_independent_bound
#print axioms no_size_independent_bound
#print axioms grid_loss_tends_infinity
#print axioms size_loss_tends_infinity
#print axioms fixed_classical_predictive
#print axioms fixed_quantum_predictive
end SixBirdsBH.Prediction.GridMargins
