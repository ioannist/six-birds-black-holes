import SixBirdsBH.Replica.Gravitational.WallMehlerMatch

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

variable {q d R u x y L : ℝ} {z : Plane}

variable {F G F' G' : ℝ → ℝ → ℝ}
  (hF : matchOn b F F') (hG : matchOn b G G')

include hF hG

theorem observed_eq (hx : ∀ i, |X i| ≤ b) (g : ℝ → ℝ) :
    observed X F G g = observed X F' G' g := by
  unfold observed shared sample insideRow
  simp only [sample,hF _ (hx _) _ (hx _),hG _ (hx _) _ (hx _)]

theorem population_eq (hb : bohrRawRadius lam ≤ b) (g : ℝ → ℝ) :
    population hl F G g = population hl F' G' g := by
  suffices target hl F G = target hl F' G' by rw [population,population,this]
  refine integral_congr_ae ?_
  filter_upwards [q_band hl] with x hx
  have ha := (abs_le.mpr hx).trans hb
  exact congrArg₂ (· * ·)
    (integral_congr_ae ((q_band hl).mono (fun y hy => hF x ha y ((abs_le.mpr hy).trans hb))))
    (integral_congr_ae ((q_band hl).mono (fun y hy => hG x ha y ((abs_le.mpr hy).trans hb))))

theorem avg_eq {chart : (Fin D → ℝ) → (Fin D → ℝ)}
    (hx : ∀ᵐ X ∂law lam D, ∀ i, |chart X i| ≤ b) (g : ℝ → ℝ) :
    avgRate hl chart F G g = avgRate hl chart F' G' g :=
  integral_congr_ae (hx.mono fun _ hv => observed_eq hF hG hv g)

theorem raw_congr (hb : wall lam ≤ b) (h : rawGoal hl F G g) :
    rawGoal hl F' G' g := by
  unfold rawGoal at *
  refine h.congr (fun d => ?_)
  rw [avg_eq hl hF hG (chart := id) (D := d) ((inside lam d).mono fun _ hv i => (hv i).trans hb),
    population_eq hl hF hG ((band_inside hl).le.trans hb)]

#print axioms observed_eq
#print axioms population_eq
#print axioms avg_eq
#print axioms raw_congr
end SixBirdsBH.Replica.Gravitational.WallInverse
