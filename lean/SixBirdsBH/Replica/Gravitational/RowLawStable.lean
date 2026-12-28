import SixBirdsBH.Replica.Gravitational.RowLawTrace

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

theorem closed_star (hx : x ∈ plain Cc) : star x ∈ plain Cc := by
  refine outside (P := fun z => star z ∈ plain Cc) hx ?_ ?_ ?_ ?_
  · intro w hw
    induction w with
    | nil => simp [letters,synchronizedPolynomialWord]
    | cons i w ih =>
      change star (Sym i * letters w) ∈ plain Cc
      rw [StarMul.star_mul,FreeAlgebra.star_ι]
      simp only [List.mem_cons,not_or] at hw
      exact mul_mem (ih hw.2) (present (Ne.symm hw.1))
  · simp
  · intro f g hf hg
    rw [star_add]
    exact add_mem hf hg
  · intro a f hf
    rw [star_real]
    exact Subalgebra.smul_mem _ hf _

theorem closed_gap (hx : x ∈ plain Cc) : gap x ∈ plain Cc :=
  sub_mem (mul_mem (present (by decide : A ≠ Cc)) hx)
    (mul_mem hx (present (by decide : A ≠ Cc)))

theorem closed_power (hx : x ∈ plain Cc) (r : ℝ) (m : ℕ) :
    power r x m ∈ plain Cc := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [power,Function.iterate_succ_apply']
    exact sub_mem ih (Subalgebra.smul_mem _ (closed_gap (closed_gap ih)) _)

include h in
theorem finite_norm (hx : x ∈ plain Cc) :
    Tendsto (fun j => squaredHS (realize l (slot H j) x)) atTop
      (𝓝 (state (canonicalHeatQ l) (star x * x))) := by
  have ht := finite_trace h H (mul_mem (closed_star hx) hx)
  simp only [map_mul,image_star] at ht
  have he {D : ℕ} (M : Coupling D) : avg (Mᴴ*M) = squaredHS M := by
    rw [←Quenched.squared,avg,avg,trace_mul_comm]
  simpa only [he] using ht

#print axioms closed_star
#print axioms closed_gap
#print axioms closed_power
#print axioms finite_norm
end SixBirdsBH.Replica.Gravitational.Pinch
