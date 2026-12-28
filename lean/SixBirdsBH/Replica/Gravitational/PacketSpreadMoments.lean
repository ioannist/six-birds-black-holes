import SixBirdsBH.Replica.Gravitational.PacketSpreadProducts

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Chart
variable (A : Chart ι) (σ τ : Equiv.Perm ι)

theorem centered :
    (∫ x, A.pair σ τ x * (A.statistic x - A.center) ∂A.b.joint ι) = 0 := by
  have hi (i : ι) : Integrable (fun x => A.pair σ τ x * A.dev (σ i) (x i)) (A.b.joint ι) :=
    A.b.joint_ok ((A.pair_cont σ τ).mul ((A.dev_cont _).comp (continuous_apply i)))
  simp only [A.enc σ, Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  exact Finset.sum_eq_zero fun i _ => A.centered_one σ τ i

theorem paired_square :
    (∫ x, A.pair σ τ x * (A.statistic x - A.center)^2 ∂A.b.joint ι) =
      if σ = τ then A.spread else 0 := by
  have hi (i j : ι) : Integrable (fun x => A.pair σ τ x *
      (A.dev (σ i) (x i) * A.dev (σ j) (x j))) (A.b.joint ι) :=
    A.b.joint_ok ((A.pair_cont σ τ).mul (((A.dev_cont _).comp (continuous_apply i)).mul
      ((A.dev_cont _).comp (continuous_apply j))))
  simp only [A.enc σ, sq, Finset.sum_mul,Finset.mul_sum]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  have hh (i : ι) :
      (∫ x, ∑ j, A.pair σ τ x * (A.dev (σ i) (x i) * A.dev (σ j) (x j))
            ∂A.b.joint ι) = if σ = τ then A.price (σ i) else 0 := by
    rw [integral_finset_sum _ (fun j _ => hi i j), Finset.sum_eq_single i]
    · exact A.diagonal_pair σ τ i
    · exact fun j _ h => A.cross σ τ h.symm
    · simp
  simp_rw [hh]
  split
  · rename_i h
    simpa [h,spread] using Equiv.sum_comp σ A.price
  · rename_i h
    simp [h]

local notation "ε " σ:arg => ((Equiv.Perm.sign σ : ℤ) : ℝ)

theorem split_det {F : (ι → ℝ) → ℝ} (hf : Continuous F) :
    (∫ x, (detAt A.p x)^2 * F x ∂A.b.joint ι) =
      ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι, ε σ * ε τ *
        ∫ x, A.pair σ τ x * F x ∂A.b.joint ι := by
  have he (x : ι → ℝ) : (detAt A.p x)^2 * F x =
      ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι, ε σ * ε τ * (A.pair σ τ x * F x) := by
    rw [sq,detAt, Matrix.det_apply',Finset.sum_mul]
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    simp only [pair, Finset.prod_mul_distrib, Matrix.of_apply]
    ring
  have hi (σ τ : Equiv.Perm ι) : Integrable
      (fun x => ε σ * ε τ * (A.pair σ τ x * F x)) (A.b.joint ι) :=
    A.b.joint_ok (continuous_const.mul ((A.pair_cont σ τ).mul hf))
  simp_rw [he]
  rw [integral_finset_sum _ (fun σ _ => integrable_finset_sum _ (fun τ _ => hi σ τ))]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_finset_sum _ (fun τ _ => hi σ τ)]
  simp only [integral_const_mul]

theorem mean :
    (∫ x, (detAt A.p x)^2 * (A.statistic x - A.center) ∂A.b.joint ι) = 0 := by
  rw [A.split_det (F := fun x => A.statistic x - A.center) (A.total_cont.sub continuous_const)]
  simp [A.centered]

theorem variance :
    (∫ x, (detAt A.p x)^2 * (A.statistic x - A.center)^2 ∂A.b.joint ι) =
      ((Fintype.card ι).factorial : ℝ) * A.spread := by
  rw [A.split_det (F := fun x => (A.statistic x - A.center)^2)
    ((A.total_cont.sub continuous_const).pow 2)]
  have he (σ : Equiv.Perm ι) : ε σ * ε σ = 1 := by
    have hh := Units.mul_inv (Equiv.Perm.sign σ)
    rw [← map_inv, Equiv.Perm.sign_inv] at hh
    exact_mod_cast hh
  simp only [A.paired_square, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    he,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul]

end Chart

#print axioms Chart.centered
#print axioms Chart.paired_square
#print axioms Chart.split_det
#print axioms Chart.mean
#print axioms Chart.variance
end SixBirdsBH.Replica.Gravitational.PacketSpread
