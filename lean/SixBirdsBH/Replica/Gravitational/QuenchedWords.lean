import SixBirdsBH.Replica.Gravitational.QuenchedClip

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


variable {X Y Z : Coupling D} {u v : ListOf D}

variable (R : Reference D) {N p : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)}

variable (w z : List (Fin 2))

theorem append (P : Fin 2 → Coupling D) (w z : List (Fin 2)) :
    prod P (w++z) = prod P w * prod P z := by simp [prod]

theorem reverse_raw : (prod (rawPair R) w)ᴴ = prod (rawPair R) w.reverse := by
  induction w with
  | nil => simp [prod]
  | cons i w ih =>
    rw [List.reverse_cons,append]
    change (rawPair R i * prod (rawPair R) w)ᴴ = _ * (rawPair R i * 1)
    rw [Matrix.conjTranspose_mul,raw_star,ih,mul_one]

theorem word_cost (H : Frozen N p (mixed l) F) :
    Tendsto (fun j => squaredHS (prod (rawPair (slot H j)) w)) atTop
      (𝓝 (target (mixed l) (w++w.reverse))) := by
  simp_rw [←squared,reverse_raw,←append]
  exact initial H _

def bound (l : ℝ) (w : List (Fin 2)) := (w.map (boundary l)).prod

theorem word_norm (hl : 0 < l) : ‖prod (clipped l R) w‖ ≤ bound l w := by
  induction w with
  | nil => exact SixBirdsBH.Replica.Scrambling.matrix_unitary_norm_le_one (1 : U D)
  | cons i w ih =>
    change ‖clipped l R i * prod (clipped l R) w‖ ≤ boundary l i * bound l w
    exact (norm_mul_le _ _).trans (mul_le_mul (clip_norm R hl i) ih
      (norm_nonneg _) (boundary_pos hl i).le)

theorem discrepancy (X Y Z : Coupling D) (hb : ‖Z‖ ≤ b) :
    |avg (X * (Y * Z))| ≤ Real.sqrt (b^2 * squaredHS X * squaredHS Y) := by
  have he : avg (X * (Y * Z)) = avg (Z * X * Y) := by rw [avg,avg,trace_mul_cycle',mul_assoc]
  rw [he]
  refine Real.le_sqrt_of_sq_le ((cauchy _ _).trans (mul_le_mul_of_nonneg_right
    ((cost_prod Z X).trans ?_) (cost_nn _)))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb _) (cost_nn _)

#print axioms word_cost
#print axioms word_norm
#print axioms discrepancy
end SixBirdsBH.Replica.Gravitational.Quenched
