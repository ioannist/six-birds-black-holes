import SixBirdsBH.Prediction.GridTailCost

noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsBH.Prediction
open SixBirdsBH.Evaporation SixBirdsBH.Information

variable {n : ℕ} {L I : Type*} [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]

/-- The sampled schedule index is a microstate coordinate, preserved by dynamics. -/
theorem sampled_schedule_retained (h : EvaporationClock n × (I × L)) :
    (scheduleMicroNext h).2.1=h.2.1 := rfl

def sampledCatalogLaw [Nonempty I] [Nonempty L] (c : EvaporationClock n) :
    FiniteLaw (EvaporationClock n × (I × L)) :=
  (FiniteLaw.uniform (I × L)).atClock c

theorem grid_conditional_terminal (μ : FiniteLaw (EvaporationClock n × L))
    (q : EvaporationClock n × L → GridState n) (hq : ∀ h,(q h).1=h.1)
    (y : GridState n) (hy : 0<(μ.push q).mass y) (ht : y.1=terminalClock n) :
    μ.conditional q (fun h => FiniteLaw.point (q (scheduleMicroNext h))) y=FiniteLaw.point y := by
  apply FiniteLaw.ext
  intro z
  apply mul_left_cancel₀ (ne_of_gt hy)
  rw [FiniteLaw.weighted_conditional]
  change (∑ x,if q x=y then μ.mass x*(FiniteLaw.point (q (scheduleMicroNext x))).mass z else 0)=
    (∑ x,if q x=y then μ.mass x else 0)*(FiniteLaw.point y).mass z
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with he
  · have hc : x.1=terminalClock n := (hq x).symm.trans ((congrArg Prod.fst he).trans ht)
    have hn : scheduleMicroNext x=x := by
      rcases x with ⟨c,l⟩
      dsimp only at hc
      subst c
      exact scheduleMicroNext_terminal l
    rw [hn,he]
  · simp

/-- Actual Bayes rows on emitting clocks, with an absorbing total extension.
No island identity or zero ensemble deficit is assumed. -/
def absorbingConditionalKernel (μ : FiniteLaw (EvaporationClock n × L))
    (q : EvaporationClock n × L → GridState n) (y : GridState n) : FiniteLaw (GridState n) :=
  if y.1=terminalClock n then FiniteLaw.point y else
    μ.conditional q (fun h => FiniteLaw.point (q (scheduleMicroNext h))) y

theorem absorbingConditionalKernel_terminal (μ : FiniteLaw (EvaporationClock n × L))
    (q : EvaporationClock n × L → GridState n) (s : EntropyGrid n) :
    absorbingConditionalKernel μ q (terminalClock n,s)=FiniteLaw.point (terminalClock n,s) := by
  simp [absorbingConditionalKernel]

theorem absorbingConditionalKernel_supported (μ : FiniteLaw (EvaporationClock n × L))
    (q : EvaporationClock n × L → GridState n) (hq : ∀ h,(q h).1=h.1)
    (y : GridState n) (hy : 0<(μ.push q).mass y) :
    absorbingConditionalKernel μ q y=
      μ.conditional q (fun h => FiniteLaw.point (q (scheduleMicroNext h))) y := by
  unfold absorbingConditionalKernel
  split_ifs with ht
  · exact (grid_conditional_terminal μ q hq y hy ht).symm
  · rfl

theorem absorbingConditionalKernel_misspecification_zero (μ : FiniteLaw (EvaporationClock n × L))
    (q : EvaporationClock n × L → GridState n) (hq : ∀ h,(q h).1=h.1) :
    misspecification μ q (fun h => FiniteLaw.point (q (scheduleMicroNext h)))
      (absorbingConditionalKernel μ q)=0 := by
  apply (weightedKL_eq_zero_iff _ _ _).mpr
  intro y hy
  exact (absorbingConditionalKernel_supported μ q hq y hy).symm

theorem absorbingConditionalKernel_attains (μ : FiniteLaw (EvaporationClock n × L))
    (q : EvaporationClock n × L → GridState n) (hq : ∀ h,(q h).1=h.1) :
    predictiveLoss μ q (fun h => FiniteLaw.point (q (scheduleMicroNext h)))
      (absorbingConditionalKernel μ q)=
        intrinsicDeficit μ q (fun h => FiniteLaw.point (q (scheduleMicroNext h))) := by
  rw [markov_kl_decomposition,absorbingConditionalKernel_misspecification_zero μ q hq,add_zero]

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {order : ClassicalWires D F Z ≃ Fin n}

def classicalEnsembleGridObservation (S : I → LegalSchedule order)
    (h : EvaporationClock n × (I × ((D → Bool) × (F → Bool)))) : GridState n :=
  classicalGridObservation (S h.2.1) (h.1,h.2.2)

def quantumEnsembleGridObservation (S : I → LegalSchedule order)
    (h : EvaporationClock n × (I × (F → Bool))) : GridState n :=
  quantumGridObservation (S h.2.1) (h.1,h.2.2)

theorem classicalEnsembleGridObservation_clock (S : I → LegalSchedule order)
    (h : EvaporationClock n × (I × ((D → Bool) × (F → Bool)))) :
    (classicalEnsembleGridObservation S h).1=h.1 := rfl

theorem quantumEnsembleGridObservation_clock (S : I → LegalSchedule order)
    (h : EvaporationClock n × (I × (F → Bool))) :
    (quantumEnsembleGridObservation S h).1=h.1 := rfl

/-- Generic emitting ensemble return. Its conditional entropy is retained. -/
theorem schedule_grid_regularized_general (μ : FiniteLaw L) (c : EvaporationClock n) (hc : c.val<n)
    (q : EvaporationClock n × L → GridState n) (hq : ∀ h,(q h).1=h.1)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (misspecification (μ.atClock c) q (fun h => FiniteLaw.point (q (scheduleMicroNext h)))
      (regularizedHawkingKernel η hη hη1)).toReal=
      mismatchProbability (μ.atClock c) (fun h => FiniteLaw.point (q (scheduleMicroNext h)))
        (hawkingNext ∘ q)*mismatchCost (n+1) η+
      (1-mismatchProbability (μ.atClock c) (fun h => FiniteLaw.point (q (scheduleMicroNext h)))
        (hawkingNext ∘ q))*matchCost (n+1) η-
      conditionalEntropy (μ.atClock c) q (fun h => FiniteLaw.point (q (scheduleMicroNext h))) :=
  grid_regularized_formula _ _ _ η hη hη1 (schedule_grid_active μ c hc q hq)
    (schedule_grid_clock _ q hq)

end SixBirdsBH.Prediction
