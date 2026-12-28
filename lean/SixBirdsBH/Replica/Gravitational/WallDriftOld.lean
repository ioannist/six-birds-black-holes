import SixBirdsBH.Replica.Gravitational.WallDriftSeries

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


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)

variable {P Q : ℕ → ℝ} {R : ℝ}

open Polynomial.Chebyshev

variable {U : ℕ → ℝ} (hU : control lam b₀ U) (n : ℕ) {x : ℝ} (hx : |x| ≤ bohrRawRadius lam)


def traceFirst (lam : ℝ) (m : ℕ) := deriv (bohrWardTraceMode lam m)
def traceSecond (lam : ℝ) (m : ℕ) := deriv (deriv (bohrWardTraceMode lam m))
def oldLinear (lam b₀ : ℝ) :=
  weightedTerm (arc (bohrRawRadius lam)) (traceFirst lam) (linearKernel lam b₀)
def oldSquare (b₀ : ℝ) := weightedTerm (prob hl) (traceSecond lam) (squareKernel lam b₀)

def oldCoeff (b₀ : ℝ) (m : ℕ) :=
  oldBG lam m + (1/2:ℝ)*(∑' n, oldLinear lam b₀ m n) +
    (1/8:ℝ)*(∑' n, oldSquare hl b₀ m n)

include hb₀

theorem old_growth :
    safeGrowth (oldCoeff hl b₀) ∧
    (∀ m n, Integrable (fun x => traceFirst lam m x * linearKernel lam b₀ n x)
      (arc (bohrRawRadius lam))) ∧
    (∀ m n, Integrable (fun x => traceSecond lam m x * squareKernel lam b₀ n x)
      (prob hl)) ∧ (∀ m, Summable (oldLinear lam b₀ m)) ∧ (∀ m, Summable (oldSquare hl b₀ m)) := by
  obtain ⟨U,hU⟩ := control_exists hl hb₀
  obtain ⟨hp,hq⟩ := trace_growth hl
  have ha := arc_ae (bohrRawRadius lam)
  rw [abs_of_pos (radius_pos hl)] at ha
  have hb : ∀ᵐ x ∂prob hl, |x| ≤ bohrRawRadius lam := (q_band hl).mono fun _ hx => abs_le.mpr hx
  obtain ⟨hF,hFi,hFs⟩ := weighted_growth hp
    (fun m => (trace_smooth m lam).continuous_deriv le_rfl) (linear_meas hl) ha hU.1
    (fun n _ hx => linear_price hl hU n hx)
  obtain ⟨hG,hGi,hGs⟩ := weighted_growth hq
    (fun m => trace_twice_cont (lam := lam) m) (square_meas hl) hb (hU.1.mul_right (∑' n, U n))
    (fun n _ hx => square_price hl hU n hx)
  exact ⟨((bg_growth hl).add ((growth_const (1/2)).mul hF)).add ((growth_const (1/8)).mul hG),
    hFi,hGi,hFs,hGs⟩

#print axioms traceFirst
#print axioms traceSecond
#print axioms oldLinear
#print axioms oldSquare
#print axioms oldCoeff
#print axioms old_growth
end SixBirdsBH.Replica.Gravitational.WallInverse
