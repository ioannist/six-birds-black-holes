import SixBirdsBH.Replica.Gravitational.PacketSpreadChart

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Chart
variable (A : Chart ι) (σ τ : Equiv.Perm ι)

variable {R t : ℝ}

theorem cen_range (hf : ∀ x, A.f x ∈ Icc 0 R) (i : ι) : A.m i ∈ Icc 0 R := by
  have he : (∫ x, A.p i x * A.p i x * A.f x ∂A.b.μ) = A.m i := by
    simpa [Band.moments] using congrArg (fun M => M i i) A.h1
  rw [← he]
  refine ⟨integral_nonneg (fun x => mul_nonneg (mul_self_nonneg _) (hf x).1),?_⟩
  have h0 := A.one i i
  rw [if_pos rfl] at h0
  calc
    _ ≤ ∫ x, A.p i x * A.p i x * R ∂A.b.μ := integral_mono
      (A.b.ok (((A.hp i).mul (A.hp i)).mul A.hf))
      (A.b.ok (((A.hp i).mul (A.hp i)).mul continuous_const))
      (fun x => mul_le_mul_of_nonneg_left (hf x).2 (mul_self_nonneg _))
    _ = _ := by rw [integral_mul_const,h0,one_mul]

def tilt (t : ℝ) (i : ι) (x : ℝ) := A.p i x * Real.exp (t*A.dev i x/2)

theorem tilt_cont (t : ℝ) (i : ι) : Continuous (A.tilt t i) :=
  (A.hp i).mul ((continuous_const.mul (A.dev_cont i)).div_const _).rexp

theorem tilt_diag (hf : ∀ x, A.f x ∈ Icc 0 R) (ht : |t| * R ≤ 1) (i : ι) :
    (A.b.mass (A.tilt t)) i i ≤ 1 + t^2*A.price i := by
  have hm := A.cen_range hf i
  have hi : Integrable (fun x => A.p i x * A.p i x) A.b.μ := A.b.ok ((A.hp i).mul (A.hp i))
  have hd : Integrable (fun x => A.p i x * A.p i x * A.dev i x) A.b.μ :=
    A.b.ok (((A.hp i).mul (A.hp i)).mul (A.dev_cont i))
  have hs : Integrable (fun x => A.p i x * A.p i x * (A.dev i x)^2) A.b.μ :=
    A.b.ok (((A.hp i).mul (A.hp i)).mul ((A.dev_cont i).pow 2))
  have hw : Integrable (fun x => A.tilt t i x * A.tilt t i x) A.b.μ :=
    A.b.ok ((A.tilt_cont t i).mul (A.tilt_cont t i))
  simp only [Band.mass,Band.moments,Matrix.of_apply,mul_one]
  calc
    _ ≤ ∫ x, (A.p i x*A.p i x + t*(A.p i x*A.p i x*A.dev i x)) +
        t^2*(A.p i x*A.p i x*(A.dev i x)^2) ∂A.b.μ := by
      apply integral_mono hw ((hi.add (hd.const_mul t)).add (hs.const_mul _))
      intro x
      have hdev : |A.dev i x| ≤ R := by
        rw [dev,abs_le]; constructor <;> linarith [hm.1,hm.2,(hf x).1,(hf x).2]
      have hsmall : |t*A.dev i x| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hdev (abs_nonneg _)).trans ht
      have he := mul_le_mul_of_nonneg_left (scalar_tilt hsmall) (mul_self_nonneg (A.p i x))
      change A.tilt t i x * A.tilt t i x ≤ A.p i x*A.p i x +
        t*(A.p i x*A.p i x*A.dev i x)+t^2*(A.p i x*A.p i x*(A.dev i x)^2)
      rw [tilt,mul_mul_mul_comm,← Real.exp_add, add_halves]
      exact he.trans_eq (by ring)
    _ = _ := by
      have hb : Integrable (fun x => A.p i x*A.p i x + t*(A.p i x*A.p i x*A.dev i x))
          A.b.μ := hi.add (hd.const_mul t)
      rw [integral_add hb (hs.const_mul (t^2)),integral_add hi (hd.const_mul t),
        integral_const_mul,integral_const_mul,A.mark,A.one,if_pos rfl,mul_zero,add_zero,price]

theorem tilt_cost (hf : ∀ x, A.f x ∈ Icc 0 R) (ht : |t| * R ≤ 1) :
    (A.b.mass (A.tilt t)).det ≤ Real.exp (t^2*A.spread) := by
  refine (det_price (A.b.positive (A.tilt_cont t))).trans (Real.exp_le_exp.2 ?_)
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => A.tilt_diag hf ht i
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    ← Finset.mul_sum] at he
  rw [Matrix.trace,spread]
  exact sub_le_iff_le_add'.2 he

theorem tilt_det (x : ι → ℝ) (t : ℝ) :
    detAt (A.tilt t) x = Real.exp (t*(A.statistic x-A.center)/2)*detAt A.p x := by
  let L (i : ι) := Real.exp (-t*A.m i/2)
  let R (i : ι) := Real.exp (t*A.f (x i)/2)
  have he : Matrix.of (fun i j => A.tilt t i (x j)) =
      diagonal L * Matrix.of (fun i j => A.p i (x j)) * diagonal R := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.of_apply, tilt, L, R, dev]
    rw [mul_comm (Real.exp _),mul_assoc,← Real.exp_add]
    congr 2
    ring
  rw [detAt,he,det_mul,det_mul,det_diagonal,det_diagonal,detAt]
  unfold L R statistic center
  rw [← Real.exp_sum,← Real.exp_sum,mul_right_comm,← Real.exp_add,
    ← Finset.sum_div,← Finset.sum_div,← Finset.mul_sum,← Finset.mul_sum]
  congr 2
  ring

theorem tilt_sq (x : ι → ℝ) (t : ℝ) :
    (detAt A.p x)^2 * Real.exp (t*(A.statistic x-A.center)) = (detAt (A.tilt t) x)^2 := by
  rw [A.tilt_det,mul_pow, sq (Real.exp _),← Real.exp_add,add_halves,mul_comm]

end Chart

#print axioms Chart.cen_range
#print axioms Chart.tilt_cont
#print axioms Chart.tilt_diag
#print axioms Chart.tilt_cost
#print axioms Chart.tilt_det
#print axioms Chart.tilt_sq
end SixBirdsBH.Replica.Gravitational.PacketSpread
