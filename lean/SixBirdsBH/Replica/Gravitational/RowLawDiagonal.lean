import SixBirdsBH.Replica.Gravitational.RowLawStable

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open SixBirdsBH.Evaporation Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles Fermion Quenched
open SourceLimit hiding X
open Polynomial
variable {N P : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)} {D : ℕ} {l : ℝ} {x : Alg} {p y : ℝ[X]}
variable (h : 0 < l) (H : Frozen N P (mixed l) F)

theorem energy_image (l : ℝ) (R : Reference D) :
    realize l R (Sym A) = Quenched.diag (oldLevel l R.r) := by
  rw [image];rfl

theorem matter_image (l : ℝ) (R : Reference D) :
    realize l R (Sym B) = bare l R := by
  rw [image];rfl

theorem fixed (l r : ℝ) (R : Reference D) (x : Alg) (m : ℕ) (i : Fin D) :
    realize l R (power r x m) i i = realize l R x i i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [power,Function.iterate_succ_apply',reduce,map_sub,map_smul,Matrix.sub_apply,Matrix.smul_apply,
      gap,map_sub,map_mul,map_mul,energy_image,Quenched.diag,Matrix.sub_apply,
      diagonal_mul,mul_diagonal,mul_comm,sub_self,smul_zero,sub_zero]
    exact ih

theorem pinched (l r : ℝ) (R : Reference D) (x : Alg) (m : ℕ) :
    diagonalMass (realize l R x) ≤ squaredHS (realize l R (power r x m)) := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [←fixed l r R x m i]
  exact Finset.single_le_sum (f := fun j => ‖realize l R (power r x m) i j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

include h in
theorem diagonal_limit (hx : x ∈ plain Cc) (ht : fades l x) :
    Tendsto (fun j => diagonalMass (realize l (slot H j) x)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨m,hm⟩ := (ht.eventually_lt_const hε).exists
  filter_upwards [(finite_norm h H (closed_power hx (rate l) m)).eventually_lt_const hm] with j hj
  rw [dist_zero_right,Real.norm_of_nonneg (by unfold diagonalMass; positivity)]
  exact (pinched _ _ _ _ _).trans_lt hj

#print axioms energy_image
#print axioms matter_image
#print axioms fixed
#print axioms pinched
#print axioms diagonal_limit
end SixBirdsBH.Replica.Gravitational.Pinch
