import SixBirdsBH.Closure.Smoothness.HeldWriter
import SixBirdsBH.Closure.Smoothness.HeldReference

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.HeldDiary
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 750000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

abbrev Quad (H : Type) := PiLp 2 (fun _ : Pair => H)

/- Rotating a total-one input produces a pair of rows per rail.
The diagonal number probabilities use the full, potentially mixed code. -/
omit [NormedSpace ℝ H] in
theorem rms (x : Quad H) (ρ : Density Qubit)
    (hx : ∀ i j, ‖x (i,j)‖^2 = (ρ.matrix i i).re + 1/2) :
    ‖x‖ = 2 := by
  have ht := congrArg Complex.re ρ.trace_one
  simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,Complex.add_re,Complex.one_re] at ht
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,hx]
  linarith

/-- For a correlated prefix, use the two unnormalized branches of
the B-filtered code. No independence of B and the unknown input. -/
theorem conditional {p q M N ε : ℝ} (_hp : 0 ≤ p) (hq : 0 ≤ q)
    (hM : p + q = M) (hN : N = ε^2 * (3/2*p + 1/2*q)) :
    N ≤ 3/2 * ε^2 * M := by
  rw [hN,← hM]
  nlinarith [mul_nonneg (sq_nonneg ε) hq]

theorem two_errors {p q : ℝ} (h : 0 ≤ p) (h' : 0 ≤ q) :
    Real.sqrt p + Real.sqrt q ≤ Real.sqrt (2*(p+q)) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [Real.sq_sqrt h,Real.sq_sqrt h',sq_nonneg (Real.sqrt p - Real.sqrt q)]

omit [NormedSpace ℝ H] in
theorem compare_rows (x a b c y : Quad H) {u v w z : ℝ}
    (hx : ‖x‖ = 2) (ha : ‖a-x‖ ≤ u) (hb : ‖b-a‖ ≤ v)
    (hc : ‖c-b‖ ≤ w) (hy : ‖y-c‖ ≤ z) :
    Real.sqrt (mass fun i => y i) ≤ 2+u+v+w+z := by
  rw [mass,← PiLp.norm_eq_of_L2 y]
  linarith [norm_le_norm_sub_add y c, norm_le_norm_sub_add c b,
    norm_le_norm_sub_add b a,norm_le_norm_sub_add a x]

#print axioms rms
#print axioms conditional
#print axioms two_errors
#print axioms compare_rows
end SixBirdsBH.Closure.Smoothness.HeldDiary
