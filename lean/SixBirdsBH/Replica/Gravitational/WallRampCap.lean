import SixBirdsBH.Replica.Gravitational.WallRampRatio

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)

variable {r M L : ℝ} {ψ : ℝ → ℝ}

variable {x x' y y' : ℝ} {F G : ℝ → ℝ → ℝ} {A B : ℝ}

variable (hab : bohrRawRadius lam ≤ b) (hX : ∀ i, |X i| ≤ b)
  (hx : close hl X r) (hM : ceiling lam M) (hr : 0 ≤ r)

variable {m : ℝ} (h : Kink b A F) (k : Kink b B G) (hg : Row b C g)
   (hm : 0 < m) (hj : ∀ x, |x| ≤ b → m ≤ g x)

def cap (g : ℝ → ℝ) := ∫ x, g x ∂prob hl
def population (F G : ℝ → ℝ → ℝ) (g : ℝ → ℝ) := target hl F G / cap hl g
def observed (X : Fin D → ℝ) (F G : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :=
  shared X F G / sample X g
def rateDerivative (F G : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  (cap hl g)⁻¹ * prime hl F G x - (target hl F G / (cap hl g)^2) * g x

theorem delta_scale (c : ℝ) :
    delta hl X (fun x => c * f x) = c * delta hl X f := by
  rw [delta,delta,sample,sample,←Finset.mul_sum,integral_const_mul]
  ring

include hd hX hj in
theorem sample_cap : m ≤ sample X g := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => hj _ (hX i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have hu := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (Nat.cast_nonneg D))
  rw [inv_mul_cancel_left₀ (by positivity)] at hu
  exact hu

include hab hj hg in
theorem lower_cap : m ≤ cap hl g := by
  have he := integral_mono_ae (integrable_const m) ((on_q hl).int hg.cont)
    ((q_band hl).mono fun _ hz => hj _ ((abs_le.mpr hz).trans hab))
  rwa [integral_const,probReal_univ,one_smul] at he

include h k

theorem prime_cont : Continuous (prime hl F G) := by
  have hc : Continuous (traceRow hl F) := (on_q hl).cont h.cont
  have hd : Continuous (traceRow hl G) := (on_q hl).cont k.cont
  exact ((hc.mul hd).add (adjoint_cont hl h.cont hd)).add (adjoint_cont hl k.cont hc)

include hg

theorem slope_change :
    delta hl X (rateDerivative hl F G g) = delta hl X (prime hl F G)/cap hl g -
      target hl F G * (sample X g-cap hl g)/(cap hl g)^2 := by
  have hp := prime_cont hl h k
  unfold rateDerivative
  rw [delta_sub hl X (f := fun x => (cap hl g)⁻¹ * prime hl F G x)
    (g := fun x => (target hl F G/(cap hl g)^2)*g x)
    (continuous_const.mul hp) (continuous_const.mul hg.cont),delta_scale,delta_scale]
  unfold delta cap prob
  ring

#print axioms cap
#print axioms population
#print axioms observed
#print axioms rateDerivative
#print axioms delta_scale
#print axioms sample_cap
#print axioms lower_cap
#print axioms prime_cont
#print axioms slope_change
end SixBirdsBH.Replica.Gravitational.WallInverse
