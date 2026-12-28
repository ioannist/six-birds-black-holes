import SixBirdsBH.Closure.Smoothness.TrainQuadrature

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
  {D C X : ℝ}
variable {m : ℕ} {q : Law}

def pair (A : Matrix ι ι ℝ) (z : ℝ) :=
  ((1/2:ℝ) • (1 : Matrix ι ι ℝ) + A) + ((1+z)/(2*(1-z))) • (1 : Matrix ι ι ℝ)

/-- The normalized Fock thermal overlap, only on the trace-class
side of z=1. A is the full covariance defect from vacuum. -/
def Overlap (q : Law) (A : Matrix ι ι ℝ) (m : ℕ) :=
  ∀ z ∈ Ioo (0:ℝ) 1, ((1-z)^m*q.pg z)^2 * (pair A z).det = 1

theorem affine_pair {z : ℝ} (hz : z < 1) :
    (1-z) • pair A z = (1:ℝ) • (1 : Matrix ι ι ℝ) + (1-z) • A := by
  rw [pair,add_right_comm,← add_smul,smul_add,smul_smul]
  have he : (1-z)*(1/2+(1+z)/(2*(1-z))) = 1 := by
    have := sub_pos.mpr hz
    field_simp
    <;> ring
  rw [he]

theorem normalized (h : A.IsHermitian) (hm : Fintype.card ι = 2*m)
    (ho : Overlap q A m) : q.Thermal h.eigenvalues := by
  intro z hz
  simp only [factor,Finset.prod_inv_distrib]
  apply eq_inv_of_mul_eq_one_left
  rw [← spectral_affine h 1 (1-z),← affine_pair hz.2,det_smul,hm,pow_mul',← mul_assoc,
    mul_comm ((q.pg z)^2),← mul_pow]
  exact ho z hz

theorem reference (h : A.IsHermitian) (hm : Fintype.card ι = 2*m)
    (ho : Overlap q A m) (hs : D ≤ 1/8) (hb : 2*(Fintype.card ι : ℝ)*D ≤ 1)
    (hc : ∀ v, ‖v‖ = 1 → |form A v| ≤ D) :
    ∃ Z : ℝ, HasSum (fun n : ℕ => q.p n*exp n) Z ∧ Z ≤ 3 := by
  refine q.moment (normalized h hm ho) (fun i => ?_) hs hb
  rw [← read h i]
  exact hc _ (h.eigenvectorBasis.norm_eq_one i)

#print axioms affine_pair
#print axioms normalized
#print axioms reference
end SixBirdsBH.Closure.Smoothness.CompactReader
