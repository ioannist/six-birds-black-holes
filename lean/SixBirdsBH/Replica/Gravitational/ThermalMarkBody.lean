import SixBirdsBH.Replica.Gravitational.ThermalMarkTaper
import SixBirdsBH.Replica.Gravitational.ThermalMarkAdjoint

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Body {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {α : ℝ} {g : Grades H} (m : Meter g α) where
  L : H →ₗ[ℂ] H
  R : H →ₗ[ℂ] H
  adj : ∀ x y, inner ℂ (L x) y = inner ℂ x (R y)
  grows : ∀ {i x}, x ∈ g.row i → L x ∈ g.row (i+1)
  unit : ∀ u, ‖L u‖ ≤ ‖u‖
  core : ∀ x : H, ∃ f : ℕ → H, (∀ i, f i ∈ g.cap i) ∧ Tendsto f atTop (𝓝 x)
  bounded : Continuous L
  tested : Continuous m.T

namespace Body
variable {α : ℝ} {g : Grades H} {x : H} {m : Meter g α} (b : Body m)

def Birth (b : Body m) := ∀ n : ℕ, ∀ u ∈ g.row n,
  ‖m.test.Q (n+1) (b.L u) - b.L (m.test.Q n u)‖ ≤ ((n+1:ℕ) * α^2) * ‖u‖

theorem grade (h : b.Birth) (hx : x ∈ g.row n) :
    ‖bracket m.T b.L x‖ ≤ 6*α*‖x‖ := by
  have ha := m.pos
  have hd := damp_pos ha (n+1)
  have hc := m.test.commute hx (by positivity) (fun _ hu => b.grows hu) (h n)
  have hu := mul_le_mul_of_nonneg_left hc hd.le
  rw [← mul_assoc] at hu
  have hw := hu.trans (mul_le_mul_of_nonneg_right (damp_grade ha n) (norm_nonneg x))
  have hk := b.unit (m.test.Y x)
  have hm := mul_le_mul (damp_jump ha n) (hk.trans (m.test.norm_Y hx))
    (norm_nonneg _) ha.le
  have he : bracket m.T b.L x =
      damp α (n+1) • (m.test.Y (b.L x) - b.L (m.test.Y x)) +
      (damp α (n+1) - damp α n) • b.L (m.test.Y x) := by
    change m.T (b.L x) - b.L (m.T x) = _
    rw [m.grade (b.grows hx),m.grade hx,LinearMap.map_smul_of_tower,smul_sub,sub_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hd,Real.norm_eq_abs]
  linarith

theorem up (h : b.Birth) (x : H) :
    ‖bracket m.T b.L x‖ ≤ 6*α*‖x‖ := by
  obtain ⟨f,hf,ht⟩ := b.core x
  have hc : Continuous (bracket m.T b.L) := (b.tested.comp b.bounded).sub (b.bounded.comp b.tested)
  apply le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp ht |>.norm)
    (ht.norm.const_mul (6*α))
  have ha := m.pos
  refine Eventually.of_forall fun i => g.up _ (hf i) ?_ (by positivity)
  intro j _ u hu
  refine ⟨?_,b.grade h hu⟩
  change m.T (b.L u) - b.L (m.T u) ∈ _
  rw [m.grade (b.grows hu),m.grade hu]
  exact Submodule.sub_mem _ (Submodule.smul_of_tower_mem _ _ (m.test.reduce (b.grows hu)))
    (b.grows (Submodule.smul_of_tower_mem _ _ (m.test.reduce hu)))

theorem all (h : b.Birth) (x : H) :
    ‖bracket m.T (b.L+b.R) x‖ ≤ 12*α*‖x‖ := by
  have ha := m.pos
  rw [show (12:ℝ)*α = 2*(6*α) by ring]
  exact full_bracket m.sym b.adj (by positivity) (b.up h x) (b.up h _)

end Body

#print axioms Body.Birth
#print axioms Body.grade
#print axioms Body.up
#print axioms Body.all
end SixBirdsBH.Replica.Gravitational.ThermalMark
