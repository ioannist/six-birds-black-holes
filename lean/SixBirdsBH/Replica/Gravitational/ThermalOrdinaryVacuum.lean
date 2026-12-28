import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryPowers

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalOrdinary
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
open ThermalMark ThermalWindow
variable {x y u h s a b d φ κ β C R q : ℝ}
variable {μ t T δ ε : ℝ} {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {η Ω : ℝ}

theorem squared_cost {H : Type} [NormedAddCommGroup H] {x y : H}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |‖x‖^2-‖y‖^2| ≤ 2*‖x-y‖ := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith) (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by norm_num)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable [CompleteSpace H]


def population {w : Row H F (qscale η μ)} (p : Trial w κ β μ (width μ)) :=
  ‖w.M (duration κ β η μ) 0 (p.e 0)‖^2

theorem survival (hk : 0 < κ) (hb : 0 < β) (hη : 0 < η) (he : 0 < ε) :
    ∀ᶠ μ in atTop, ∀ {w : Row H F (qscale η μ)} (p : Trial w κ β μ (width μ)),
      |population p - 1/2| ≤ ε := by
  have hh : 0 < ε/4 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),final_span hk hb hη,
    (error_zero hk hb hη).eventually (gt_mem_nhds hh),diagonal hk hb (half_pos he)]
    with μ hm ht hx hd
  intro w p
  have hp := one_pos.trans_le hm
  have hu : 0 < μ^8 := by positivity
  have hw : 0 < width μ := by unfold width; positivity
  have hc : ‖w.M (duration κ β η μ) 0 (p.e 0)‖ ≤ 1 :=
    (w.contract _ _ _).trans p.initial.le
  have hs := squared_cost hc (p.contraction hk hb hm (hu.le.trans ht))
  have hr : ‖w.M (duration κ β η μ) 0 (p.e 0) - p.e (duration κ β η μ)‖ ≤ error κ β η μ :=
    p.amplitude hk hb hm hw hu ht
  have hy : |‖p.e (duration κ β η μ)‖^2-1/2| ≤ ε/2 := p.diagonal_mass (half_pos he) hd
  unfold population
  exact (abs_sub_le _ (‖p.e (duration κ β η μ)‖^2) _).trans (by linarith)

#print axioms squared_cost
#print axioms population
#print axioms survival
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
