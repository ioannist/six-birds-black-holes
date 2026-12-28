import SixBirdsBH.Prediction.GridMargins.Predictive

noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Prediction.GridMargins
open SixBirdsBH.Evaporation SixBirdsBH.Information SixBirdsBH.Prediction Filter

/-- At the last active cut the classical source's target is entropy zero.
Smooth its entropy bin at the next clock, with the terminal clock absorbing. -/
def lastMatchingKernel {N r : ℕ} (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (y : State N r) : FiniteLaw (State N r) :=
  if y.1 = terminalClock N then FiniteLaw.point y
  else clockRegularized (nextClock y.1) 0 η hη hη1

variable {N r : ℕ} {D F Z I : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]
  {order : ClassicalWires D F Z ≃ Fin N}

/-- The two losses under the clock-preserving smoothing of the actual next
row, for an arbitrary prior over the very same schedules and labels. -/
theorem classical_last_matching_losses (S : I → LegalSchedule order)
    (μ : FiniteLaw (I × ((D → Bool) × (F → Bool)))) (hN : 0 < N)
    (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    let q := classicalHidden S r
    let P := fun h => FiniteLaw.point (q (scheduleMicroNext h))
    let K := lastMatchingKernel η hη hη1
    predictiveLoss (μ.atClock (lastClock N)) q P K = ENNReal.ofReal (matchCost (r*N+1) η) ∧
    misspecification (μ.atClock (lastClock N)) q P K = ENNReal.ofReal (matchCost (r*N+1) η) := by
  let law := μ.atClock (lastClock N)
  let q := classicalHidden S r
  let P := fun h => FiniteLaw.point (q (scheduleMicroNext h))
  let K := lastMatchingKernel (N:=N) (r:=r) η hη hη1
  let target : State N r := (terminalClock N, 0)
  change predictiveLoss law q P K = _ ∧ misspecification law q P K = _
  have hdef : intrinsicDeficit law q P = 0 := by
    apply (intrinsicDeficit_zero_iff_fiber_constant _ _ _).mpr
    intro x y hx hy _
    exact congrArg FiniteLaw.point
      ((classical_last_future S μ hN x hx).trans (classical_last_future S μ hN y hy).symm)
  have hmass (x) (hx : 0 < law.mass x) :
      (K (q x)).mass target = 1 - η + η / (r*N+1 : ℕ) := by
    have hc : (q x).1 = lastClock N := μ.atClock_support (lastClock N) x hx
    have ht : lastClock N ≠ terminalClock N := by
      intro he
      have ha := lastClock_emits hN
      rw [he] at ha
      exact (lt_irrefl N) ha
    simp [K, target, lastMatchingKernel, hc, ht, lastClock_next hN,
      clockRegularized_mass, regularizedPoint, Entropy]
  have hpredict : predictiveLoss law q P K = ENNReal.ofReal (matchCost (r*N+1) η) := by
    unfold predictiveLoss weightedKL
    calc
      _ = ∑ x, ENNReal.ofReal (law.mass x) * ENNReal.ofReal (matchCost (r*N+1) η) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hz : law.mass x = 0
        · simp [hz]
        have hx := lt_of_le_of_ne (law.nonneg x) (Ne.symm hz)
        have hp : P x = FiniteLaw.point target := congrArg FiniteLaw.point (classical_last_future S μ hN x hx)
        have hpos : 0 < (K (q x)).mass target := by
          rw [hmass x hx]
          exact add_pos_of_pos_of_nonneg (sub_pos.mpr hη1) (by positivity)
        rw [hp, kl_point_of_pos _ _ hpos, hmass x hx]
        rfl
      _ = _ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => law.nonneg x),
          law.total, ENNReal.ofReal_one, one_mul]
  refine ⟨hpredict, ?_⟩
  rwa [markov_kl_decomposition, hdef, zero_add] at hpredict

/-- The matching kernel also has zero predictive and conditional KL loss on
the actual terminal source. -/
theorem classical_terminal_matching_losses (S : I → LegalSchedule order)
    (μ : FiniteLaw (I × ((D → Bool) × (F → Bool))))
    (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    let q := classicalHidden S r
    let P := fun h => FiniteLaw.point (q (scheduleMicroNext h))
    let K := lastMatchingKernel η hη hη1
    predictiveLoss (μ.atClock (terminalClock N)) q P K = 0 ∧
    misspecification (μ.atClock (terminalClock N)) q P K = 0 := by
  dsimp only
  have hp : predictiveLoss (μ.atClock (terminalClock N)) (classicalHidden S r)
      (fun x => FiniteLaw.point (classicalHidden S r (scheduleMicroNext x)))
      (lastMatchingKernel η hη hη1) = 0 := by
    apply (weightedKL_eq_zero_iff _ _ _).mpr
    rintro ⟨c, label⟩ hx
    have hc := μ.atClock_support (terminalClock N) ⟨c, label⟩ hx
    dsimp only at hc
    subst c
    rw [scheduleMicroNext_terminal]
    have hClock : (classicalHidden S r (terminalClock N, label)).1 = terminalClock N := rfl
    rw [lastMatchingKernel, if_pos hClock]
  have hd := markov_kl_decomposition (μ.atClock (terminalClock N)) (classicalHidden S r)
    (fun x => FiniteLaw.point (classicalHidden S r (scheduleMicroNext x)))
    (lastMatchingKernel η hη hη1)
  rw [hp] at hd
  exact ⟨hp, (add_eq_zero.mp hd.symm).2⟩

/-- At any positive fixed grid precision, the common last-emission loss
diverges as the number of physical wires tends to infinity. -/
theorem last_loss_size_tendsto (r : ℕ) (hr : 0 < r) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun N : ℕ => Real.log ((r*N+1 : ℕ) / η)) atTop atTop := by
  have h : Tendsto (fun N : ℕ => ((r*N+1 : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro N
    exact_mod_cast (show N ≤ r*N+1 from calc
      N = 1*N := (one_mul N).symm
      _ ≤ r*N := Nat.mul_le_mul_right N hr
      _ ≤ r*N+1 := Nat.le_succ _)
  exact Real.tendsto_log_atTop.comp (h.atTop_div_const hη)

/-- At any positive fixed wire count, the common loss diverges as the
reciprocal grid spacing tends to infinity. -/
theorem last_loss_grid_tendsto (N : ℕ) (hN : 0 < N) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun r : ℕ => Real.log ((r*N+1 : ℕ) / η)) atTop atTop := by
  simpa only [Nat.mul_comm] using last_loss_size_tendsto N hN η hη

#print axioms classical_last_matching_losses
#print axioms classical_terminal_matching_losses
#print axioms last_loss_size_tendsto
#print axioms last_loss_grid_tendsto
#print axioms classical_last_KL
#print axioms classical_last_predictive
#print axioms baseline_bounds
#print axioms terminal_loss
#print axioms terminal_conditional_KL_zero

end SixBirdsBH.Prediction.GridMargins
