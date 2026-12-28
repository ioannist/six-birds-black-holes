import SixBirdsBH.Replica.Gravitational.WallWindObservation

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

theorem sample_average {W : Type*} [MeasurableSpace W] {μ : Measure W}
    (T : ℝ → W → ℝ) (hi : ∀ i, Integrable (T (Y i)) μ) :
    Integrable (fun X => sample Y (fun y => T y X)) μ ∧
    (∫ X, sample Y (fun y => T y X) ∂μ) = sample Y (fun y => ∫ X, T y X ∂μ) := by
  unfold sample
  refine ⟨(integrable_finset_sum _ (fun i _ => hi i)).const_mul _,?_⟩
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => hi i)]

include hl t

theorem WindControl.integrable (hD : 2 ≤ D) (hx : |x| ≤ b) (hy : |y| ≤ b) :
    Integrable (fun X => wind lam R X x y) (law lam D) := by
  haveI := probability hl hD
  refine (integrable_const (grain D (windPrice lam P))).mono'
    (t.measurable D measurable_const measurable_const).aestronglyMeasurable ?_
  exact ae_of_all _ fun X => by rw [Real.norm_eq_abs]; exact t.size hl hx hy X

theorem frozen_equality (F G : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (hD : 2 ≤ D) (hy : ∀ i, |Y i| ≤ b) :
    (∫ X, weighed lam R F G g (fun _ => Y) X ∂law lam D) =
      observed Y (fun y x => F y x * ∫ X, wind lam R X y x ∂law lam D) G g := by
  let T (y : ℝ) (X : Fin D → ℝ) :=
    insideRow Y (fun y x => F y x * wind lam R X y x) y * insideRow Y G y
  have hu (i : Fin D) := sample_average (Y := Y)
    (fun x X => F (Y i) x * wind lam R X (Y i) x)
    (fun j => (t.integrable hl hD (hy i) (hy j)).const_mul _)
  have he := sample_average (Y := Y) (μ := law lam D) T
    (fun i => (hu i).1.mul_const (insideRow Y G (Y i)))
  unfold weighed observed shared
  rw [integral_div]
  refine congrArg (· / sample Y g) (he.2.trans ?_)
  unfold sample T
  refine congrArg ((D:ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  dsimp only
  rw [integral_mul_const]
  have hi := (hu i).2
  simp_rw [integral_const_mul] at hi
  exact congrArg (· * insideRow Y G (Y i)) hi

#print axioms sample_average
#print axioms WindControl.integrable
#print axioms frozen_equality
end SixBirdsBH.Replica.Gravitational.WallInverse
