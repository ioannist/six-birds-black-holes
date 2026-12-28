import SixBirdsBH.Replica.Gravitational.WallWindCap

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

variable {x x' y y' A B U L r m : ℝ} {Y : Fin D → ℝ}
  {F G : ℝ → ℝ → ℝ} {R : ℕ → ℝ → ℝ → ℝ}

variable (h : Kink b A F) (k : Kink b B G)
  (hX : ∀ i, |X i| ≤ b) (hY : ∀ i, |Y i| ≤ b) (hR : ∀ i, |X i-Y i| ≤ r)

variable (hg : Row b C g) (hm : 0 < m) (hj : ∀ x, |x| ≤ b → m ≤ g x)

variable {P : ℕ → ℝ} (t : WindControl lam b R P)
  {Z : (Fin D → ℝ) → (Fin D → ℝ)}

def weighed (lam : ℝ) (R : ℕ → ℝ → ℝ → ℝ) (F G : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (Z : (Fin D → ℝ) → (Fin D → ℝ)) (X : Fin D → ℝ) :=
  observed (Z X) (fun x y => F x y * wind lam R X x y) G g

include h k hg t

theorem weighed_meas (hz : Measurable Z) :
    Measurable (weighed lam R F G g Z) := by
  have ha (i : Fin D) : Measurable (fun X => Z X i) := (measurable_pi_apply i).comp hz
  have hb (i j : Fin D) : Measurable (fun X => (Z X i,Z X j)) := (ha i).prodMk (ha j)
  exact (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      (h.cont.measurable.comp (hb i j)).mul (t.measurable D (ha i) (ha j)))).mul
    (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      k.cont.measurable.comp (hb i j))))).div ((sample_cont D hg.cont).measurable.comp hz)

include hl hm hj in
theorem weighed_int (hD : 2 ≤ D) (hz : Measurable Z)
    (hu : ∀ᵐ X ∂law lam D, ∀ i, |Z X i| ≤ b) :
    Integrable (weighed lam R F G g Z) (law lam D) := by
  haveI := probability hl hD
  have hd : 0 < D := by omega
  refine (integrable_const (2*A*grain D (windPrice lam P)*B/m)).mono'
    (weighed_meas h k hg t hz).aestronglyMeasurable ?_
  filter_upwards [hu] with X hx
  rw [Real.norm_eq_abs]
  exact (h.pair_lip.product (t.spatial hl X)).bounded_ratio hd k.pair_lip hx hm hj

#print axioms weighed
#print axioms weighed_meas
#print axioms weighed_int
end SixBirdsBH.Replica.Gravitational.WallInverse
