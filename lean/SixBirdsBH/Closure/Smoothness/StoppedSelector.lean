import SixBirdsBH.Closure.Smoothness.CoherentSelectorWord
import SixBirdsBH.Closure.Smoothness.CompleteSuffix

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.StoppedSource
open scoped Matrix Kronecker Matrix.Norms.L2Operator
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {R : Type} [Fintype R] [DecidableEq R]

open CalibratedPulses PeriodMatchedSelector ControlledWordBounds SelectiveReadout
open CoherentSelectorWord
open scoped Real

/-- Work at the published apparatus setting, on every oscillator sector. -/
theorem arc (z : ℝ) : ‖phase z - 1‖ ≤ |z| := by
  rw [CalibratedPulses.phase,mul_comm,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : |Real.sin (z/2)| ≤ |z/2| := Real.abs_sin_le_abs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  linarith

theorem fixed (n j : ℕ) :
    Close (contact ((n:ℝ)-j) 1000) (target n j) (π/4000) := by
  refine ⟨SpectralContact.unitary (hermitian _ _) _ _,target_unit _ _,?_⟩
  by_cases hn : n=j
  · subst j
    rw [target,if_pos rfl,sub_self,resonant_flip (by norm_num),sub_self,norm_zero]
    positivity
  rw [target,if_neg hn]
  let q : ℕ := 1000
  let m := (n:ℤ) - j
  have hm : (m:ℝ) = (n:ℝ)-j := by unfold m; push_cast; rfl
  have hq : (q:ℝ) = 1000 := by norm_num [q]
  have hs : |phaseShift m q| ≤ π/4000 := by
    rw [hm]
    have hh := uniform_phase_bound _ (q:ℝ) (by norm_num [q])
      (integer_detuning_gap n j hn)
    rw [abs_of_nonneg hh.1]
    convert hh.2 using 1
    norm_num [q]
  rw [← hm,← hq,contact,SpectralContact.form (hermitian m q)]
  apply SpectralContact.norm_one _ _ (by positivity)
  intro i
  rcases signed_shift q (by decide : 4 ∣ 1000) m _ (signs m q i) with h|h
  · rw [h]; exact (arc _).trans hs
  · rw [h]; exact (arc _).trans (by rwa [abs_neg])

def control (n : ℕ) :=
  X * (contact ((n:ℝ)-1) 1000 * contact ((n:ℝ)-0) 1000)

theorem filtered (N : ℕ) :
    Close (Matrix.blockDiagonal fun n : Fin (N+1) => control n)
      (Matrix.blockDiagonal fun n : Fin (N+1) => flags n) (π/2000) := by
  apply parallel _ _ (by positivity)
  intro n
  have h := (ControlledWordBounds.exact flip_unit).mul ((fixed n 1).mul (fixed n 0))
  norm_num only [Nat.cast_one, Nat.cast_zero] at h
  exact h.weaken (by linarith)

theorem paid (N : ℕ) (ρ : Density (R × (Qubit × Fin (N+1)))) :
    let U := (1 : CMatrix R R) ⊗ₖ Matrix.blockDiagonal fun n : Fin (N+1) => control n
    let V := (1 : CMatrix R R) ⊗ₖ Matrix.blockDiagonal fun n : Fin (N+1) => flags n
    (1/2:ℝ)*traceNorm (U * ρ.matrix * Uᴴ - V * ρ.matrix * Vᴴ) ≤ π/2000 :=
  ((filtered N).ref R).state ρ

#print axioms arc
#print axioms fixed
#print axioms control
#print axioms filtered
#print axioms paid
end SixBirdsBH.Closure.Smoothness.StoppedSource
