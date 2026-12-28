import SixBirdsBH.Replica.Gravitational.ThermalUVDensity

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


def alpha (β Φ : ℝ) := β / (Real.pi^2 * Φ)
def envelope (β Φ u : ℝ) :=
  Real.exp 2 * canonicalEdgeDensity u * Real.exp (-(alpha β Φ)*u^2)

theorem rho_pos (hu : 0 < u) : 0 < canonicalEdgeDensity u := by
  have hh : 0 < Real.sinh (2*Real.pi*u) := Real.sinh_pos_iff.mpr (by positivity)
  unfold canonicalEdgeDensity
  positivity

theorem upper (hβ : 0 < β) (hΦ : 0 < Φ) (hu : 0 < u) :
    envelope β Φ u ≤
      (Real.exp 2 * Real.exp (2*Real.pi^2/alpha β Φ) / Real.pi^2) *
        (u * Real.exp (-(alpha β Φ/2)*u^2)) := by
  let a := alpha β Φ
  have ha : 0 < a := by unfold a alpha; positivity
  have hx : Real.sinh (2*Real.pi*u) ≤ Real.exp (2*Real.pi*u) := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-(2*Real.pi*u)), Real.exp_pos (2*Real.pi*u)]
  have he : Real.exp (2*Real.pi*u) * Real.exp (-a*u^2) ≤
      Real.exp (2*Real.pi^2/a) * Real.exp (-(a/2)*u^2) := by
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    field_simp
    nlinarith only [sq_nonneg (a*u-2*Real.pi)]
  have hh := (mul_le_mul_of_nonneg_right hx (Real.exp_pos (-a*u^2)).le).trans he
  have hp := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ Real.exp 2 * u / Real.pi^2)
  unfold envelope canonicalEdgeDensity
  unfold a at hp
  convert hp using 1 <;> ring

theorem envelope_int (hβ : 0 < β) (hΦ : 0 < Φ) :
    IntegrableOn (envelope β Φ) (Ioi 0) := by
  have ha : 0 < alpha β Φ / 2 := by unfold alpha; positivity
  have hc : Continuous (envelope β Φ) := by unfold envelope canonicalEdgeDensity; fun_prop
  refine ((integrable_mul_exp_neg_mul_sq ha).integrableOn.const_mul
    (Real.exp 2 * Real.exp (2*Real.pi^2/alpha β Φ) / Real.pi^2)).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have h := rho_pos (show 0 < u from hu)
  rw [Real.norm_of_nonneg (by unfold envelope; positivity)]
  exact upper hβ hΦ hu

theorem thermal_bound (hβ : 0 < β) (hΦ : 0 < Φ) (hl : 0 < l)
    (hL : l ≤ 1) (hu : 0 < u) (hπ : l*u ≤ Real.pi) :
    canonicalQEdgeDensity l u * Real.exp (-(β * canonicalQEdgeEnergy l Φ u)) ≤
      envelope β Φ u := by
  have hh := rho_pos hu
  refine mul_le_mul (density_le hl hL hu) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (mul_pos (Real.exp_pos _) hh).le
  have he := mul_le_mul_of_nonneg_left (energy_lower hl hΦ hu.le hπ) hβ.le
  unfold alpha
  convert neg_le_neg he using 1 <;> ring

#print axioms rho_pos
#print axioms upper
#print axioms envelope_int
#print axioms thermal_bound
end SixBirdsBH.Replica.Gravitational.ThermalUV
