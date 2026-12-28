import SixBirdsBH.Replica.Gravitational.SoftClockCovariance
import SixBirdsBH.Replica.Gravitational.BohrGaussianPrices

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open ProbabilityTheory

variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def draw (v : I → E) (z : I → ℝ) (i : I) := ∑ k, factor (gram ℝ v) i k * z k

theorem draw_meas {X : Type*} [MeasurableSpace X] (v : X → I → E)
    (hv : ∀ i j, Measurable fun x => inner ℝ (v x i) (v x j)) (i : I) :
    Measurable fun p : X × (I → ℝ) => draw (v p.1) p.2 i := by
  have hm := factor_meas (fun x => gram ℝ (v x)) (fun x => posSemidef_gram ℝ _) hv
  exact Finset.measurable_sum _ fun k _ => ((hm i k).comp measurable_fst).mul
    ((measurable_pi_apply k).comp measurable_snd)

theorem projection (v : I → E) (c : I → ℝ) :
    let a (k : I) := ∑ i, c i * factor (gram ℝ v) i k
    (variance a : ℝ) = ‖∑ i, c i • v i‖^2 := by
  intro a
  let R := factor (gram ℝ v)
  have he (i j) : (∑ k, R i k * R j k) = gram ℝ v i j :=
    factor_cov (posSemidef_gram ℝ v) i j
  rw [variance_eq,← real_inner_self_eq_norm_sq,← star_dotProduct_gram_mulVec]
  simp only [dotProduct,mulVec,Pi.star_apply,star_trivial]
  calc
    ∑ k, a k ^ 2 = ∑ i, c i * (∑ k, R i k * a k) := by
      have ha (k : I) : a k ^ 2 = ∑ i, c i * (R i k * a k) := by
        simp_rw [← mul_assoc,← Finset.sum_mul]
        exact sq _
      simp_rw [ha,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
      calc
        _ = ∑ j, (∑ k, R i k * R j k) * c j := by
          simp only [a,Finset.mul_sum,Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
            unfold R; ring
        _ = _ := by simp only [he]

/-- Joint isonormal law at all requested features. Every real linear
combination evaluates on its corresponding Hilbert vector. -/
theorem isonormal (v : I → E) (c : I → ℝ) :
    (iid I).map (fun z => ∑ i, c i * draw v z i) =
      gaussianReal 0 ⟨‖∑ i, c i • v i‖^2,sq_nonneg _⟩ := by
  let a (k : I) := ∑ i, c i * factor (gram ℝ v) i k
  have he : (fun z => ∑ i, c i * draw v z i) =
      (fun z => ∑ k, a k * z k) := by
    funext z
    simp only [a,draw,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm
  rw [he,normal_sum]
  exact congrArg (gaussianReal 0) (NNReal.eq (projection v c))

theorem component (v : I → E) (i : I) :
    (iid I).map (fun z => draw v z i) = gaussianReal 0 ⟨‖v i‖^2,sq_nonneg _⟩ := by
  simpa [Pi.single_apply,ite_smul] using isonormal v (Pi.single i 1)

theorem draw_moment (v : I → E) (i : I) :
    (∫⁻ z, ENNReal.ofReal ((draw v z i)^2) ∂iid I) = ENNReal.ofReal (‖v i‖^2) := by
  have hm : Measurable (fun z => draw v z i) :=
    Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).const_mul _
  rw [bohr_centered_gaussian_square (iid I) _ hm _ (component v i)]
  rw [← ENNReal.ofReal_coe_nnreal]
  rfl

#print axioms draw_meas
#print axioms projection
#print axioms isonormal
#print axioms component
#print axioms draw_moment
end SixBirdsBH.Replica.Gravitational.SoftClock
