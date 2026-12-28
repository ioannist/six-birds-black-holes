import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryPlancherel
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryGraph
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryStrip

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

open scoped FourierTransform
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {Ω η : ℝ}

def bad (q T Ω : ℝ) :=
  8*π*q^2*Ω*T + (q*(2+2*q*π)/(Ω/4))^2

def inverseCount (z : ℝ≥0∞) := ∃ n : ℕ, 1 ≤ n ∧ z = ENNReal.ofReal (1/n)

/-- G discards the soft-only nonvacuum and the complement of the joint
energy strip. lo and hi are the restrictions of the two discarded sectors
made disjoint before taking the norm. -/
structure Split {w : Row H F q} {x : H} (g : w.Graph T x) (Ω : ℝ) where
  f : Lp (α := ℝ) F 2
  time : ⇑f =ᵐ[volume] w.force T x
  lo : F
  hi : F
  vac : F
  hard : F
  counting : Disintegrates inverseCount (count Ω q f) (‖lo‖^2)
  high : Disintegrates (remoteAtom (Ω/4)) (‖g.D‖^2) (‖hi‖^2)
  identity : ‖w.out T x - (vac+hard)‖^2 = ‖lo‖^2 + ‖hi‖^2
  orthogonal : ‖vac+hard‖^2 + ‖lo‖^2 + ‖hi‖^2 = ‖w.out T x‖^2
  vacSub : ‖vac‖^2 ≤ ‖w.P (w.out T x)‖^2
  hardSub : ‖hard‖^2 + ‖w.P (w.out T x)‖^2 ≤ ‖w.out T x‖^2

namespace Split
variable {w : Row H F q} {x : H} {g : w.Graph T x} (d : Split g Ω)
theorem good (hx : ‖x‖ = 1) : ‖d.vac+d.hard‖ ≤ 1 := by
  have he := d.orthogonal
  rw [w.out_norm,hx] at he
  nlinarith [sq_nonneg ‖d.lo‖,sq_nonneg ‖d.hi‖]

theorem discarded (hx : ‖x‖ = 1) (ht : 0 ≤ T) (hΩ : 0 < Ω) :
    ‖w.out T x - (d.vac+d.hard)‖ ≤ √(bad q T Ω) := by
  have hp := w.pos
  have hc : 0 ≤ count Ω q d.f := by
    refine mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) ?_)
    exact integral_nonneg (fun _ => mul_nonneg (soft_bound hΩ _).1 (sq_nonneg _))
  have hl := d.counting.bound hc zero_le_one (by
    rintro z ⟨n,hn,rfl⟩
    exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (by exact_mod_cast hn) |>.trans (by norm_num)))
  rw [one_mul] at hl
  have he := (remote (by positivity) d.high).trans
    (div_le_div_of_nonneg_right (g.energy hx) (by positivity))
  apply Real.le_sqrt_of_sq_le
  rw [d.identity]
  exact add_le_add (hl.trans (w.soft_count ht hΩ hx d.time))
    (pow_le_pow_left₀ (norm_nonneg _) he 2)
end Split

#print axioms bad
#print axioms inverseCount
#print axioms Split
#print axioms Split.good
#print axioms Split.discarded
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
