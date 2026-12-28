import SixBirdsBH.Prediction.GridSaturation

noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsBH.Examples
open SixBirdsBH.Information SixBirdsBH.Prediction SixBirdsBH.Evaporation

theorem grid_fair_entropy : (FiniteLaw.uniform (Fin 2)).entropy=Real.log 2 := by
  simp [FiniteLaw.entropy,FiniteLaw.uniform,Fin.sum_univ_two,Real.log_inv]
  <;> ring

theorem positive_baseline : 0 < matchCost 3 (1/4) :=
  regularization_baseline_pos 3 (by norm_num) (1/4) (by norm_num) (by norm_num)

theorem fixed_entropy_alphabet :
    (regularizedHawkingKernel (1/4) (by norm_num) (by norm_num)
      ((0 : Fin 3),(0 : Fin 3))).mass ((1 : Fin 3),(1 : Fin 3))=5/6 := by
  norm_num [regularizedHawkingKernel,terminalClock,clockRegularized_mass,nextClock,
    hawkingEntropy,regularizedPoint]

theorem no_clock_smoothing :
    (regularizedHawkingKernel (1/4) (by norm_num) (by norm_num)
      ((0 : Fin 3),(0 : Fin 3))).mass ((0 : Fin 3),(0 : Fin 3))=0 := by
  norm_num [regularizedHawkingKernel,terminalClock,clockRegularized_mass,nextClock]

theorem absorbing_regularized_loss (n : ℕ) (s : EntropyGrid n) :
    kl (FiniteLaw.point (terminalClock n,s))
      (regularizedHawkingKernel (1/4) (by norm_num) (by norm_num) (terminalClock n,s))=0 := by
  rw [regularizedHawking_terminal,kl_self]

theorem one_point_alphabet_baseline : matchCost 1 (1/4)=0 := by norm_num [matchCost]

end SixBirdsBH.Examples
