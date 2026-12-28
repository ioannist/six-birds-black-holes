import SixBirdsBH.Closure.Smoothness.TrainEigenlaw

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
  {D C X : ℝ}

def form (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :=
  (A *ᵥ v.ofLp) ⬝ᵥ star v.ofLp

theorem read (h : A.IsHermitian) (i : ι) :
    form A (h.eigenvectorBasis i) = h.eigenvalues i := by
  rw [form,h.mulVec_eigenvectorBasis,smul_dotProduct,
    ← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,
    OrthonormalBasis.norm_eq_one]
  simp

theorem spectral_affine (h : A.IsHermitian) (a b : ℝ) :
    (a • (1 : Matrix ι ι ℝ) + b • A).det = ∏ i, (a + b*h.eigenvalues i) := by
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) h.eigenvectorUnitary
  have he : e (diagonal h.eigenvalues) = A := by simpa [e] using h.spectral_theorem.symm
  have hm : e (a • (1 : Matrix ι ι ℝ) + b • diagonal h.eigenvalues) = a • 1 + b • A := by
    rw [map_add,map_smul,map_smul,map_one,he]
  rw [← hm,Matrix.det_map]
  rw [← diagonal_one,← diagonal_smul,← diagonal_smul,diagonal_add,det_diagonal]
  simp

theorem log_diag (h : A.IsHermitian) (hp : ∀ i, 0 < h.eigenvalues i) :
    A.det = exp (∑ i, log (h.eigenvalues i)) := by
  rw [h.det_eq_prod_eigenvalues,exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [exp_log (hp i)]
  simp

theorem excess (h : A.IsHermitian) :
    (∑ i, (h.eigenvalues i-1)) = A.trace - (Fintype.card ι : ℝ) := by
  rw [Finset.sum_sub_distrib,h.trace_eq_sum_eigenvalues]
  simp

#print axioms read
#print axioms spectral_affine
#print axioms log_diag
#print axioms excess
end SixBirdsBH.Closure.Smoothness.CompactReader
