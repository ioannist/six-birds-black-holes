import SixBirdsBH.Prediction.GridMargins.Source
import SixBirdsBH.Information.PointMismatch

noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsBH.Prediction.GridMargins
open SixBirdsBH.Evaporation SixBirdsBH.Information SixBirdsBH.Prediction
variable {N r : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

/-- The hidden label is retained; only the physical clock advances. -/
theorem clock_support (μ : FiniteLaw (EvaporationClock N × L))
    (q : EvaporationClock N × L → State N r) (hq : ∀ h,(q h).1=h.1) :
    ∀ h,0<μ.mass h → ∀ z,(FiniteLaw.point (q (scheduleMicroNext h))).mass z≠0 →
      z.1=nextClock (q h).1 := by
  intro h _ z hz
  have he : z=q (scheduleMicroNext h) := by
    by_contra hn
    exact hz (by simp [FiniteLaw.point,hn])
  rw [he,hq,hq]
  rfl

theorem emitting_support (μ : FiniteLaw L) (c : EvaporationClock N) (hc : c.val<N)
    (q : EvaporationClock N × L → State N r) (hq : ∀ h,(q h).1=h.1) :
    ∀ h,0<(μ.atClock c).mass h → (q h).1≠terminalClock N := by
  intro h hh he
  rw [hq,μ.atClock_support c h hh] at he
  have hv := congrArg Fin.val he
  dsimp [terminalClock] at hv
  omega

theorem emitting_KL_finite (μ : FiniteLaw L) (c : EvaporationClock N) (hc : c.val<N)
    (q : EvaporationClock N × L → State N r) (hq : ∀ h,(q h).1=h.1)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    misspecification (μ.atClock c) q
      (fun h => FiniteLaw.point (q (scheduleMicroNext h))) (kernel η hη hη1)≠∞ := by
  exact clock_regularized_misspecification_ne_top _ q _ _ (fun y => nextClock y.1) (fun y => hawkEntropy y.2) η hη hη1
    (clock_support _ q hq) (fun y hy => by
      have ht := (μ.atClock c).push_support q
        (fun y => y.1≠terminalClock N) (emitting_support μ c hc q hq) y hy
      simp only [kernel,if_neg ht])

theorem emitting_KL_formula (μ : FiniteLaw L) (c : EvaporationClock N) (hc : c.val<N)
    (q : EvaporationClock N × L → State N r) (hq : ∀ h,(q h).1=h.1)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (misspecification (μ.atClock c) q
      (fun h => FiniteLaw.point (q (scheduleMicroNext h))) (kernel η hη hη1)).toReal=
      mismatchProbability (μ.atClock c) (fun h => FiniteLaw.point (q (scheduleMicroNext h)))
        (hawkNext ∘ q)*mismatchCost (r*N+1) η+
      (1-mismatchProbability (μ.atClock c) (fun h => FiniteLaw.point (q (scheduleMicroNext h)))
        (hawkNext ∘ q))*matchCost (r*N+1) η-
      conditionalEntropy (μ.atClock c) q (fun h => FiniteLaw.point (q (scheduleMicroNext h))) := by
  have ha := emitting_support μ c hc q hq
  have hr := clock_regularized_misspecification (μ.atClock c) q
    (fun h => FiniteLaw.point (q (scheduleMicroNext h))) (kernel η hη hη1)
    (fun y => nextClock y.1) (fun y => hawkEntropy y.2) η hη hη1
    (clock_support _ q hq) (fun y hy => by
      have ht := (μ.atClock c).push_support q (fun y => y.1≠terminalClock N) ha y hy
      simp only [kernel,if_neg ht])
  have hp : mismatchProbability (μ.atClock c)
      (fun h => FiniteLaw.point (q (scheduleMicroNext h))) (hawkNext ∘ q)=
    mismatchProbability (μ.atClock c) (fun h => FiniteLaw.point (q (scheduleMicroNext h)))
      (fun h => (nextClock (q h).1,hawkEntropy (q h).2)) := by
    apply Finset.sum_congr rfl
    intro h _
    by_cases hh : (μ.atClock c).mass h=0
    · simp [hh]
    · simp [hawkNext,ha h (lt_of_le_of_ne ((μ.atClock c).nonneg h) (Ne.symm hh))]
  simpa only [hp,Fintype.card_fin] using hr

theorem emitting_KL_eq (μ : FiniteLaw L) (c : EvaporationClock N) (hc : c.val<N)
    (q : EvaporationClock N × L → State N r) (hq : ∀ h,(q h).1=h.1)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    misspecification (μ.atClock c) q
      (fun h => FiniteLaw.point (q (scheduleMicroNext h))) (kernel η hη hη1)=
      ENNReal.ofReal (mismatchProbability (μ.atClock c)
        (fun h => FiniteLaw.point (q (scheduleMicroNext h))) (hawkNext ∘ q)*mismatchCost (r*N+1) η+
      (1-mismatchProbability (μ.atClock c)
        (fun h => FiniteLaw.point (q (scheduleMicroNext h))) (hawkNext ∘ q))*matchCost (r*N+1) η-
      conditionalEntropy (μ.atClock c) q (fun h => FiniteLaw.point (q (scheduleMicroNext h)))) := by
  rw [← emitting_KL_formula μ c hc q hq η hη hη1]
  exact (ENNReal.ofReal_toReal (emitting_KL_finite μ c hc q hq η hη hη1)).symm

theorem terminal_loss (μ : FiniteLaw L) (q : EvaporationClock N × L → State N r)
    (hq : ∀ h,(q h).1=h.1) (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    predictiveLoss (μ.atClock (terminalClock N)) q
      (fun h => FiniteLaw.point (q (scheduleMicroNext h))) (kernel η hη hη1)=0 := by
  apply (weightedKL_eq_zero_iff _ _ _).mpr
  intro h hh
  have hc := μ.atClock_support (terminalClock N) h hh
  have hm : scheduleMicroNext h=h := by
    rcases h with ⟨c,l⟩
    dsimp only at hc
    subst c
    exact scheduleMicroNext_terminal l
  have hy : q h=(terminalClock N,(q h).2) := Prod.ext ((hq h).trans hc) rfl
  rw [hm,hy,kernel_terminal]

variable {D F Z I : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]
  {order : ClassicalWires D F Z ≃ Fin N}

def classicalHidden (S : I→LegalSchedule order) (r : ℕ)
    (h : EvaporationClock N × (I × ((D→Bool)×(F→Bool)))) : State N r :=
  classical (S h.2.1) r (h.1,h.2.2)

def quantumHidden (S : I→LegalSchedule order) (r : ℕ)
    (h : EvaporationClock N × (I × (F→Bool))) : State N r :=
  quantum (S h.2.1) r (h.1,h.2.2)

theorem classical_hidden_KL (S : I→LegalSchedule order)
    (μ : FiniteLaw (I × ((D→Bool)×(F→Bool)))) (c : EvaporationClock N) (hc : c.val<N)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (misspecification (μ.atClock c) (classicalHidden S r)
      (fun h => FiniteLaw.point (classicalHidden S r (scheduleMicroNext h))) (kernel η hη hη1)).toReal=
      mismatchProbability (μ.atClock c)
        (fun h => FiniteLaw.point (classicalHidden S r (scheduleMicroNext h)))
        (hawkNext ∘ classicalHidden S r)*mismatchCost (r*N+1) η+
      (1-mismatchProbability (μ.atClock c)
        (fun h => FiniteLaw.point (classicalHidden S r (scheduleMicroNext h)))
        (hawkNext ∘ classicalHidden S r))*matchCost (r*N+1) η-
      conditionalEntropy (μ.atClock c) (classicalHidden S r)
        (fun h => FiniteLaw.point (classicalHidden S r (scheduleMicroNext h))) :=
  emitting_KL_formula μ c hc _ (fun _ => rfl) η hη hη1

theorem quantum_hidden_KL (S : I→LegalSchedule order)
    (μ : FiniteLaw (I × (F→Bool))) (c : EvaporationClock N) (hc : c.val<N)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (misspecification (μ.atClock c) (quantumHidden S r)
      (fun h => FiniteLaw.point (quantumHidden S r (scheduleMicroNext h))) (kernel η hη hη1)).toReal=
      mismatchProbability (μ.atClock c)
        (fun h => FiniteLaw.point (quantumHidden S r (scheduleMicroNext h)))
        (hawkNext ∘ quantumHidden S r)*mismatchCost (r*N+1) η+
      (1-mismatchProbability (μ.atClock c)
        (fun h => FiniteLaw.point (quantumHidden S r (scheduleMicroNext h)))
        (hawkNext ∘ quantumHidden S r))*matchCost (r*N+1) η-
      conditionalEntropy (μ.atClock c) (quantumHidden S r)
        (fun h => FiniteLaw.point (quantumHidden S r (scheduleMicroNext h))) :=
  emitting_KL_formula μ c hc _ (fun _ => rfl) η hη hη1

#print axioms clock_support
#print axioms emitting_support
#print axioms emitting_KL_finite
#print axioms emitting_KL_formula
#print axioms emitting_KL_eq
#print axioms terminal_loss
#print axioms classical_hidden_KL
#print axioms quantum_hidden_KL
end SixBirdsBH.Prediction.GridMargins
