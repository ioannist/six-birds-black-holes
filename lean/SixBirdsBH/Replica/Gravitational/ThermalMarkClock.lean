import SixBirdsBH.Replica.Gravitational.ThermalMarkField

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def window (μ : ℝ) := exp (π^2*μ/4)
def rate (μ : ℝ) := exp (-(π^2*μ))
def loss (μ : ℝ) := 36*exp (-(π^2*μ/2))

theorem rate_zero : Tendsto rate atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity))

theorem loss_zero : Tendsto loss atTop (𝓝 0) := by
  have ht : Tendsto (fun μ : ℝ => -(π^2*μ/2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_id.const_mul_atTop (show 0 < π^2 by positivity)).atTop_div_const
      (show (0:ℝ) < 2 by norm_num))
  simpa only [loss,mul_zero] using (tendsto_exp_atBot.comp ht).const_mul 36

namespace Field
variable {α : ℝ} {g : Grades H} {x : H} {m : Meter g α} {b : Body m}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (w : Field b F)

theorem propagate (h : b.Birth) (hx : x ∈ w.vac) (ht : 0 ≤ T) :
    ‖m.T (w.U T x) - w.U T (m.T x)‖ ≤ |w.q| * (12*α*((1+2*|w.q| *T)*‖x‖))*T := by
  let y (s : ℝ) := w.U (T-s) (m.T (w.U s x))
  let v (s : ℝ) := (-Complex.I * w.q) • w.U (T-s)
    (bracket m.T (b.L+b.R) (w.a s x + w.create s x))
  have hd : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt y (v s) (Set.Icc 0 T) s :=
    fun s _ => (w.path x hx T s).hasDerivWithinAt
  have ha := m.pos
  have hn : ∀ s ∈ Set.Ico 0 T, ‖v s‖ ≤ |w.q| * (12*α*((1+2*|w.q| *T)*‖x‖)) := by
    rintro s ⟨hs,hst⟩
    simp only [v,norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,LinearIsometryEquiv.norm_map]
    refine mul_le_mul_of_nonneg_left ((b.all h _).trans ?_) (abs_nonneg _)
    apply mul_le_mul_of_nonneg_left ((w.noise hx hs).trans ?_) (by positivity)
    gcongr
  have he := norm_image_sub_le_of_norm_deriv_le_segment' hd hn T (Set.right_mem_Icc.mpr ht)
  simpa only [y,sub_zero,sub_self,w.zero] using he

theorem uniform (h : b.Birth) (hx : x ∈ w.vac) (ht : 0 ≤ T)
    (hu : T ≤ window μ) (hr : α = rate μ) (hm : 0 ≤ μ) (hq : |w.q| ≤ 1) :
    ‖m.T (w.U T x) - w.U T (m.T x)‖ ≤ loss μ * ‖x‖ := by
  have hk : 1 ≤ window μ := Real.one_le_exp_iff.mpr (by positivity)
  have hc : 1+2*|w.q| *T ≤ 3*window μ := by nlinarith
  refine (w.propagate h hx ht).trans ?_
  have ha := m.pos
  calc
    _ ≤ 1 * (12*α*((3*window μ)*‖x‖))*window μ := by gcongr
    _ = _ := by
      have he : α*window μ*window μ = exp (-(π^2*μ/2)) := by
        rw [hr,rate,window,← exp_add,← exp_add]; congr 1;ring
      rw [loss,← he];ring
end Field

#print axioms window
#print axioms rate
#print axioms loss
#print axioms rate_zero
#print axioms loss_zero
#print axioms Field.propagate
#print axioms Field.uniform
end SixBirdsBH.Replica.Gravitational.ThermalMark
