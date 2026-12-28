import SixBirdsBH.Replica.Gravitational.QuenchedTelescope
import SixBirdsBH.Replica.Gravitational.CenteredEditDual
import Mathlib.Analysis.Normed.Lp.lpSpace

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


open scoped ENNReal
local instance nonzero_dim (n : ℕ) : NeZero (dim n) := ⟨by simp⟩
variable {N p : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)}
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

abbrev Fields (N : ℕ → ℕ) := lp (fun i => Coupling (dim (N i))) ∞
abbrev Pairing (N : ℕ → ℕ) (B : Type*) := Fields N × B

theorem avgbound (X : Coupling D) : ‖avg X‖ ≤ ‖X‖ := by
  by_cases hd : D = 0
  · simp [avg,hd]
  rw [avg,norm_div,Real.norm_natCast,div_le_iff₀ (by positivity : 0 < (D:ℝ)),mul_comm]
  exact (Complex.abs_re_le_norm X.trace).trans (CenteredEdit.dim X)

def Passing (φ : B →L[ℝ] ℝ) (X : Pairing N B) :=
  Tendsto (fun j => avg (X.1 j)) atTop (𝓝 (φ X.2))

theorem closed (φ : B →L[ℝ] ℝ) : IsClosed {X : Pairing N B | Passing φ X} := by
  have he : UniformEquicontinuous (fun j (X : Pairing N B) => avg (X.1 j)) := by
    refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ⟨ε,hε,?_⟩
    intro X Y hxy j
    rw [dist_eq_norm] at hxy ⊢
    have hu : avg (X.1 j) - avg (Y.1 j) = avg ((X-Y).1 j) := by
      change _ = avg (X.1 j - Y.1 j)
      rw [avg,avg,avg,trace_sub,Complex.sub_re,sub_div]
    rw [hu]
    exact lt_of_le_of_lt ((avgbound _).trans ((lp.norm_apply_le_norm ENNReal.top_ne_zero
      (X-Y).1 j).trans (norm_fst_le _))) hxy
  exact he.equicontinuous.isClosed_setOf_tendsto (φ.continuous.comp continuous_snd)

#print axioms avgbound
#print axioms closed
end SixBirdsBH.Replica.Gravitational.Quenched
