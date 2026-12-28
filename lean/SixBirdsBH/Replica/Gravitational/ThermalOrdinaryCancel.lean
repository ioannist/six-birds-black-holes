import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryProjection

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

def drift (q R δ c : ℝ) :=
  q^2 * (toll q R + π*c + q*(π/δ) + q^2*(π^2/δ))

def budget (q T R δ c : ℝ) :=
  drift q R δ c * T + 2*q^2*(π/δ) + (q + q^2*π)*R

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace Trial
variable {w : Row H F q} (p : Trial w κ β μ δ)

theorem cancel (T s : ℝ) : p.slope T s =
    (w.D T s (p.e s) - q^2 • w.M T s (p.z s)) +
    q^2 • (w.M T s (p.N (p.z s)) - w.D T s (p.ξ s) + q^2 • w.M T s (p.ζ s)) := by
  simp only [slope,move,map_sub,ContinuousLinearMap.map_smul_of_tower]
  module

theorem slope_bound [CompleteSpace H] (hk : 0 < κ) (hb : 0 < β) (hm : 1 ≤ μ)
    (hd : 0 < δ) (hr : 0 < R) (hs : 0 ≤ s) (hu : R ≤ T-s) :
    ‖p.slope T s‖ ≤ drift q R δ (strip κ β μ δ) := by
  have he := p.contraction hk hb hm hs
  have hq := w.pos
  have h₁ := w.approximation hr hu _ he
  have h₂ := (w.contract T s _).trans (p.normN hk hb hm hd he)
  have h₃ := (w.velocity T s _).trans (mul_le_mul_of_nonneg_left (p.normξ hd he) hq.le)
  have h₄ := (w.contract T s _).trans (p.normζ hd he)
  rw [p.cancel]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have he' := (norm_sub_le _ _).trans (add_le_add h₂ h₃)
  have hh : ‖q^2 • w.M T s (p.ζ s)‖ ≤ q^2*(π^2/δ) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left h₄ (sq_nonneg _)
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add he' hh)) (sq_nonneg q))).trans (le_of_eq (by unfold drift;ring))

theorem amplitude [CompleteSpace H] (hk : 0 < κ) (hb : 0 < β) (hm : 1 ≤ μ)
    (hd : 0 < δ) (hr : 0 < R) (ht : R ≤ T) :
    ‖w.M T 0 (p.e 0) - p.e T‖ ≤ budget q T R δ (strip κ β μ δ) := by
  have hq := w.pos
  have he := sub_nonneg.mpr ht
  have ha := step he (p.clean_d T) (fun s hs =>
    p.slope_bound hk hb hm hd hr hs.1 (show R ≤ T-s by linarith [hs.2]))
  have hb' := step (show T-R ≤ T by linarith) (p.raw_d T)
    (fun s hs => p.raw_bound T (p.contraction hk hb hm (he.trans hs.1)))
  have hc := p.cost hd T (p.contraction hk hb hm he)
  have hc' := p.cost hd T (p.contraction hk hb hm (le_refl 0))
  have hp := toll_pos hq hr
  have hh : 0 ≤ drift q R δ (strip κ β μ δ) := by unfold drift strip;positivity
  have hd' := ha.trans (mul_le_mul_of_nonneg_left (show T-R-0 ≤ T by linarith) hh)
  have hv := (norm_sub_le_norm_sub_add_norm_sub _ (p.clean T (T-R)) _).trans
    (add_le_add (show ‖p.raw T (T-R)-p.clean T (T-R)‖ ≤ q^2*(π/δ) by rw [norm_sub_rev];exact hc)
      hd')
  have hw := (norm_sub_le_norm_sub_add_norm_sub _ (p.clean T 0) _).trans (add_le_add hv hc')
  have hx := (norm_sub_le_norm_sub_add_norm_sub _ (p.raw T (T-R)) _).trans (add_le_add hb' hw)
  rw [norm_sub_rev,←w.terminal T (p.e T)]
  refine hx.trans ?_
  unfold budget
  exact le_of_eq (by ring)
end Trial

#print axioms drift
#print axioms budget
#print axioms Trial.cancel
#print axioms Trial.slope_bound
#print axioms Trial.amplitude
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
