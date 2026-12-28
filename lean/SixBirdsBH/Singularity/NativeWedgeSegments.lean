import SixBirdsBH.Singularity.TypeAHighArmWedge
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The two native past segments with a variable first-order coefficient.
Every estimate below is pointwise on the prescribed wedge. -/
noncomputable section
open MeasureTheory Set
namespace SixBirdsBH.Singularity.NativeWedge
set_option maxHeartbeats 1300000


def Segment (t B A w : ℝ) : Prop :=
  ∃ (f v dv a : ℝ → ℝ) (x z : ℝ),
    z ≤ x ∧ 2*t-1 ≤ x-z ∧ Continuous a ∧
    (∀ s ∈ Icc (z-3/2) x, |f s| ≤ B) ∧
    (∀ s ∈ Icc (z-3/2) x, HasDerivAt f (v s) s) ∧
    (∀ s ∈ Icc (z-3/2) x, HasDerivAt v (dv s) s) ∧
    (∀ s ∈ Icc (z-3/2) x, 7/8 ≤ a s ∧ dv s + a s * v s ≤ A) ∧ w = 2 * v x

/-- Select one point on the fixed seed, without any initial slope assumption. -/
theorem seed (f v : ℝ → ℝ) (B z : ℝ) (h : ∀ s ∈ Icc (z-3/2) z, |f s| ≤ B)
    (d : ∀ s ∈ Icc (z-3/2) z, HasDerivAt f (v s) s) :
    ∃ c ∈ Ioo (z-3/2) z, v c ≤ 4*B/3 := by
  have hp : z-3/2 < z := by linarith
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f v hp
    (fun s hs => (d s hs).continuousAt.continuousWithinAt)
    (fun s hs => d s (Ioo_subset_Icc_self hs))
  refine ⟨c,hc,?_⟩
  rw [he,show z-(z-3/2)=(3:ℝ)/2 by ring]
  linarith [(abs_le.mp (h z ⟨hp.le,le_rfl⟩)).2,
    (abs_le.mp (h (z-3/2) ⟨le_rfl,hp.le⟩)).1]

theorem comparison (v dv a : ℝ → ℝ) (x c A B : ℝ)
    (h : c ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : Continuous a) (hc : v c ≤ 4*B/3)
    (d : ∀ s ∈ Icc c x, HasDerivAt v (dv s) s)
    (u : ∀ s ∈ Icc c x, 7/8 ≤ a s ∧ dv s + a s * v s ≤ A) :
    v x ≤ 2*A + (4*B/3)*Real.exp (-(7/8)*(x-c)) := by
  let F (t : ℝ) := ∫ r in c..t, a r
  let J (t : ℝ) := Real.exp (F t)
  have he (t : ℝ) : HasDerivAt J (J t * a t) t :=
    (intervalIntegral.integral_hasDerivAt_right (a := c)
      (ha.intervalIntegrable c t) ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt).exp
  have dec : AntitoneOn (fun s => J s * (v s - 2*A)) (Icc c x) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c x)
      (fun s hs => ((he s).mul ((d s hs).sub_const (2*A))).continuousAt.continuousWithinAt)
      (fun s hs => ((he s).mul ((d s (interior_subset hs)).sub_const (2*A))).hasDerivWithinAt)
      (fun s hs => ?_)
    have hf := u s (interior_subset hs)
    have hh : a s * (v s - 2*A) + dv s ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_right hf.1 hA]
    have hj : 0 < J s := Real.exp_pos _
    convert mul_nonpos_of_nonneg_of_nonpos hj.le hh using 1
    ring
  have hi := dec (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  dsimp only at hi
  rw [show J c = 1 by simp [J,F],one_mul] at hi
  have hf : 7/8*(x-c) ≤ F x := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) h
      (continuous_const.intervalIntegrable c x) (ha.intervalIntegrable c x)
      (fun s hs => (u s hs).1)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hh
    simpa only [F,mul_comm (7/8:ℝ)] using hh
  have hp : 0 < J x := Real.exp_pos _
  have hx : v x - 2*A ≤ 4*B/3 / J x := by rw [le_div_iff₀ hp]; linarith
  dsimp only [J] at hx
  rw [div_eq_mul_inv,← Real.exp_neg] at hx
  have hs : -F x ≤ -(7/8)*(x-c) := by linarith
  linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by positivity : 0 ≤ 4*B/3)]

def K (B : ℝ) := 4*B*Real.exp (-2*(1/16)) / (1-Real.exp (-2*(1/16)))

theorem seed_price {B : ℝ} (hb : 0 ≤ B) : 8*B ≤ K B := by
  have h : Real.exp (-2*(1/16)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [K,le_div_iff₀ (sub_pos.mpr h)]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-2*(1/16))) hb]

theorem ray {t B A w : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (h : Segment t B A w) :
    w ≤ K B * Real.exp (-(7/4)*t) + 4*A := by
  obtain ⟨f,v,dv,a,x,z,hz,hl,ha,hf,hd,hv,hu,rfl⟩ := h
  have hz' : Icc (z-3/2) z ⊆ Icc (z-3/2) x := Icc_subset_Icc_right hz
  obtain ⟨c,hc,hcv⟩ := seed f v B z (fun s hs => hf s (hz' hs)) (fun s hs => hd s (hz' hs))
  have sub : Icc c x ⊆ Icc (z-3/2) x := Icc_subset_Icc_left hc.1.le
  have cmp := comparison v dv a x c A B (hc.2.le.trans hz) hA hB ha hcv
    (fun s hs => hv s (sub hs)) (fun s hs => hu s (sub hs))
  have he : Real.exp (-(7/8)*(x-c)) ≤ 3 * Real.exp (-(7/4)*t) := by
    refine le_trans (b := Real.exp 1 * Real.exp (-(7/4)*t)) ?_ (mul_le_mul_of_nonneg_right
      (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hc.2])
  linarith [mul_le_mul_of_nonneg_left he hB,
    mul_le_mul_of_nonneg_right (seed_price hB) (Real.exp_pos (-(7/4)*t)).le]

#print axioms seed
#print axioms comparison
#print axioms seed_price
#print axioms ray
end SixBirdsBH.Singularity.NativeWedge
