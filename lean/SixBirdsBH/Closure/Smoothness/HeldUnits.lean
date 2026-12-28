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

open scoped ComplexOrder MatrixOrder CStarAlgebra
variable {A D : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
variable (ι : D →⋆ₐ[ℂ] A) (ref : Mat Qubit →⋆ₐ[ℂ] A)
    (M : CStarMatrix Qubit Qubit ℂ →CP D)

def unit (i j : Qubit) : Mat Qubit := Matrix.single i j 1
def op (i j : Qubit) : CStarMatrix Qubit Qubit ℂ := CStarMatrix.ofMatrix (unit i j)

omit [PartialOrder A] [StarOrderedRing A] in
theorem isometry_bound (x : A) (h : x * star x * x = x) : ‖x‖ ≤ 1 := by
  let y := star x * x
  have he : star y * y = y := by
    dsimp [y]
    rw [star_mul,star_star,← mul_assoc, mul_assoc (star x) x (star x),
      mul_assoc (star x) (x * star x), h]
  have hq : ‖y‖ ≤ 1 := by
    have hu : ‖star y * y‖ = ‖y‖ * ‖y‖ := CStarRing.norm_star_mul_self
    rw [he] at hu
    nlinarith
  have hx : ‖y‖ = ‖x‖ * ‖x‖ := CStarRing.norm_star_mul_self
  nlinarith

omit [PartialOrder A] [StarOrderedRing A] in
theorem ref_cost (i j : Qubit) : ‖ref (unit i j)‖ ≤ 1 := by
  apply isometry_bound
  rw [← map_star,← map_mul,← map_mul]
  simp [unit,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single,Matrix.single_mul_single_same]

theorem op_cost (i j : Qubit) : ‖op i j‖ ≤ 1 := by
  apply isometry_bound
  change CStarMatrix.ofMatrix (unit i j * star (unit i j) * unit i j) = _
  simp [op,unit,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single,Matrix.single_mul_single_same]

/-- Four positive parts give a uniform bound without an assumption
about the norm of the completed map or a decoder. -/
theorem cp_price (hM : M 1 = 1) (i j : Qubit) : ‖M (op i j)‖ ≤ 4 := by
  nontriviality D
  let L : CStarMatrix Qubit Qubit ℂ →ₚ[ℂ] D := M
  have hL : L 1 = 1 := hM
  change ‖L (op i j)‖ ≤ _
  obtain ⟨y, hp, hn, he⟩ := CStarAlgebra.exists_sum_four_nonneg (op i j)
  conv_lhs => rw [he]
  simp only [map_sum,map_smul]
  apply (norm_sum_le _ _).trans
  simp only [norm_smul,norm_pow,Complex.norm_I,one_pow,one_mul]
  apply (Finset.sum_le_sum (g:=fun _ => (1:ℝ)) (fun k _ => ?_)).trans (by norm_num)
  apply (L.norm_apply_le_of_nonneg _ (hp k)).trans
  rw [hL,norm_one,one_mul]
  exact (hn k).trans (op_cost i j)

#print axioms isometry_bound
#print axioms ref_cost
#print axioms op_cost
#print axioms cp_price
end SixBirdsBH.Closure.Smoothness.HeldDiary
