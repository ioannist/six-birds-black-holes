import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryDiagonal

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

/-- Interaction picture. H is the full body, F includes the unreset
radiation. V is tensoring with its vacuum, C with one particle of the
actual profile. Both body actions are the same heat letter. -/
structure Row (H F : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (q : ℝ) where
  pos : 0 < q
  V : H →ₗᵢ[ℂ] F
  C : ℝ → H →L[ℂ] F
  packet : ∀ s x, ‖C s x‖^2 = (∫ ω in Set.Ioi (0:ℝ), weight ω)*‖x‖^2
  P : F →L[ℂ] H
  partialNorm : ∀ x, ‖P x‖ ≤ ‖x‖
  pair : ∀ x, P (V x) = x
  U : ℝ → ℝ → F ≃ₗᵢ[ℂ] F
  same : ∀ s x, U s s x = x
  b : ℝ → H →L[ℂ] H
  B : ℝ → F →L[ℂ] F
  bounded : ∀ t x, ‖B t x‖ ≤ ‖x‖
  leg : ∀ t x, B t (V x) = V (b t x)
  cont : ∀ T s x, Continuous (fun r => P (U T (s+r) (B (s+r) (U (s+r) s (V x)))))
  bareCont : ∀ s x, Continuous (fun r => b (s+r) x)
  tangent : ∀ T s (f : ℝ → H) x, HasDerivAt f x s →
    HasDerivAt (fun t => U T t (V (f t)))
      ((Complex.I*q) • U T s (C s (b s (f s))) + U T s (V x)) s
  ccr : ∀ T s, s ≤ T → ∀ x, P (U T s (C s x)) =
    (-Complex.I*q) • ∫ r in Set.Ioc 0 (T-s),
      ohm r • P (U T (s+r) (B (s+r) (U (s+r) s (V x))))

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace Row
variable (w : Row H F q)


def M (T s : ℝ) : H →L[ℂ] H :=
  w.P.comp ((w.U T s).toContinuousLinearEquiv.toContinuousLinearMap.comp
    w.V.toContinuousLinearMap)

def D (T s : ℝ) (x : H) : H :=
  (Complex.I*q) • w.P (w.U T s (w.C s (w.b s x)))

theorem M_eq (T s : ℝ) (x : H) : w.M T s x = w.P (w.U T s (w.V x)) := rfl
theorem terminal (T : ℝ) (x : H) : w.M T T x = x := by rw [M_eq,w.same,w.pair]
theorem bound (s : ℝ) (x : H) : ‖w.b s x‖ ≤ ‖x‖ := by
  simpa only [w.leg,LinearIsometry.norm_map] using w.bounded s (w.V x)
theorem contract (T s : ℝ) (x : H) : ‖w.M T s x‖ ≤ ‖x‖ :=
  (w.partialNorm (w.U T s (w.V x))).trans (by rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map])

theorem unit (s : ℝ) (x : H) : ‖w.C s x‖ = ‖x‖ := by
  have hh := w.packet s x
  rw [normalized,one_mul] at hh
  nlinarith [norm_nonneg x,norm_nonneg (w.C s x)]

theorem velocity (T s : ℝ) (x : H) : ‖w.D T s x‖ ≤ q * ‖x‖ := by
  have hp := w.pos
  rw [D,norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  refine mul_le_mul_of_nonneg_left ((w.partialNorm _).trans ?_) hp.le
  rw [LinearIsometryEquiv.norm_map,w.unit]
  exact w.bound _ _

theorem derivative (T : ℝ) {f : ℝ → H} {x : H} (hf : HasDerivAt f x s) :
    HasDerivAt (fun r => w.M T r (f r)) (w.D T s (f s) + w.M T s x) s := by
  have h := (w.P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (w.tangent T s f x hf)
  simp only [ContinuousLinearMap.coe_restrictScalars',map_add,map_smul] at h
  exact h

end Row

#print axioms Row
#print axioms Row.M
#print axioms Row.D
#print axioms Row.M_eq
#print axioms Row.terminal
#print axioms Row.bound
#print axioms Row.contract
#print axioms Row.unit
#print axioms Row.velocity
#print axioms Row.derivative
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
