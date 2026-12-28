import SixBirdsBH.Replica.Gravitational.PacketSpreadTilt

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Chart
variable (A : Chart ι) (σ τ : Equiv.Perm ι)

variable {R : ℝ}

theorem point_variance (hf : ∀ x, A.f x ∈ Icc 0 R) (i : ι) :
    A.price i ≤ R*A.m i := by
  have hm := A.cen_range hf i
  have h0 := A.one i i
  rw [if_pos rfl] at h0
  have hsq : Integrable (fun x => A.p i x * A.p i x * (A.dev i x)^2) A.b.μ :=
    A.b.ok (((A.hp i).mul (A.hp i)).mul ((A.dev_cont i).pow 2))
  have hl : Integrable (fun x => A.p i x * A.p i x * A.dev i x) A.b.μ :=
    A.b.ok (((A.hp i).mul (A.hp i)).mul (A.dev_cont i))
  have hi : Integrable (fun x => A.p i x * A.p i x) A.b.μ := A.b.ok ((A.hp i).mul (A.hp i))
  have he : (∫ x, A.p i x*A.p i x*(A.dev i x)^2 ∂A.b.μ) ≤
      ∫ x, (R-2*A.m i)*(A.p i x*A.p i x*A.dev i x) + R*A.m i*(A.p i x*A.p i x) ∂A.b.μ := by
    refine integral_mono hsq ((hl.const_mul _).add (hi.const_mul _)) (fun x => ?_)
    have hx : (A.dev i x)^2 ≤ (R-2*A.m i)*A.dev i x + R*A.m i := by
      unfold dev
      nlinarith [mul_nonneg (hf x).1 (sub_nonneg.2 (hf x).2),sq_nonneg (A.m i)]
    exact (mul_le_mul_of_nonneg_left hx (mul_self_nonneg (A.p i x))).trans_eq (by ring)
  rw [integral_add (hl.const_mul _) (hi.const_mul _),integral_const_mul,
    integral_const_mul,A.mark,h0,mul_zero,zero_add,mul_one] at he
  exact he

theorem upper (hf : ∀ x, A.f x ∈ Icc 0 R) : A.spread ≤ R*A.center := by
  rw [spread,center,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => A.point_variance hf i

end Chart

#print axioms Chart.point_variance
#print axioms Chart.upper
end SixBirdsBH.Replica.Gravitational.PacketSpread
