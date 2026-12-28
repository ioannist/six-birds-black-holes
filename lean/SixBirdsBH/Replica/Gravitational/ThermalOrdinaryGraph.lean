import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryMemory
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryShort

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

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace Row
variable (w : Row H F q)

def out (T : ℝ) (x : H) := w.U T 0 (w.V x)

theorem out_norm (T : ℝ) (x : H) : ‖w.out T x‖ = ‖x‖ := by
  rw [out,LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]

/-- Pull-through on the actual field, and conservation of the full
interacting Hamiltonian minus the left energy. D is the free difference
applied to the outgoing vector, not a conserved quantity. -/
structure Graph (T : ℝ) (x : H) where
  D : F
  a : F
  c : F
  ccr : ‖c‖^2 = ‖a‖^2 + ‖w.out T x‖^2
  pull : a = (-Complex.I*q) • ∫ u in Set.Ioc 0 T, ohm u •
    w.U T (T-u) (w.B (T-u) (w.U (T-u) 0 (w.V x)))
  conservation : D + q • w.B T (a+c) = q • w.U T 0 (w.C 0 (w.b 0 x))

variable {w : Row H F q} {x : H} (g : w.Graph T x)

theorem Graph.pull_norm (hx : ‖x‖ = 1) : ‖g.a‖ ≤ q*π := by
  have hp := w.pos
  rw [g.pull,norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp]
  apply mul_le_mul_of_nonneg_left _ hp.le
  refine (norm_integral_le_of_norm_le (ohm_int.norm.integrableOn (s := Set.Ioc 0 T)) ?_).trans ?_
  · filter_upwards with u
    rw [norm_smul,LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_right (norm_nonneg _) ((w.bounded _ _).trans
      (by rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,hx]))
  rw [←memory]
  exact setIntegral_mono_set ohm_int.norm.integrableOn
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ h => h.1)

theorem Graph.energy (hx : ‖x‖ = 1) : ‖g.D‖ ≤ q*(2+2*q*π) := by
  have hp := w.pos
  have he := g.ccr
  rw [w.out_norm,hx] at he
  have hc : ‖g.c‖ ≤ ‖g.a‖+1 := by nlinarith [norm_nonneg g.a,norm_nonneg g.c]
  have hw : ‖w.B T (g.a+g.c)‖ ≤ 1+2*q*π :=
    (w.bounded _ _).trans ((norm_add_le _ _).trans (by linarith [g.pull_norm hx]))
  rw [eq_sub_of_add_eq g.conservation]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hp,LinearIsometryEquiv.norm_map,w.unit]
  have ha := mul_le_mul_of_nonneg_left hw hp.le
  have hb := mul_le_mul_of_nonneg_left (w.bound 0 x) hp.le
  rw [hx] at hb
  linarith
end Row

#print axioms Row.out
#print axioms Row.out_norm
#print axioms Row.Graph
#print axioms Row.Graph.pull_norm
#print axioms Row.Graph.energy
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
