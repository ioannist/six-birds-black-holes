import SixBirdsBH.Replica.Gravitational.WallRampJoint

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

variable {Z : (Fin D → ℝ) → (Fin D → ℝ)}

theorem shared_cont (h : Continuous (Function.uncurry F)) (k : Continuous (Function.uncurry G)) :
    Continuous (fun X : Fin D → ℝ => shared X F G) := by
  have hc (i j : Fin D) : Continuous (fun X : Fin D → ℝ => F (X i) (X j)) :=
    h.comp (show Continuous (fun X : Fin D → ℝ => (X i, X j)) by fun_prop)
  have hd (i j : Fin D) : Continuous (fun X : Fin D → ℝ => G (X i) (X j)) :=
    k.comp (show Continuous (fun X : Fin D → ℝ => (X i, X j)) by fun_prop)
  exact continuous_const.mul (continuous_finset_sum _ fun i _ =>
    (continuous_const.mul (continuous_finset_sum _ fun j _ => hc i j)).mul
      (continuous_const.mul (continuous_finset_sum _ fun j _ => hd i j)))

theorem observed_measurable (h : Continuous (Function.uncurry F))
    (k : Continuous (Function.uncurry G)) (hc : Continuous g) :
    Measurable (fun X : Fin D → ℝ => observed X F G g) :=
  (shared_cont h k).measurable.div (sample_cont D hc).measurable

theorem delta_int (hD : 2 ≤ D) (hz : Measurable Z)
    (hu : ∀ᵐ X ∂law lam D, ∀ i, |Z X i| ≤ b) (hf : Continuous f) :
    Integrable (fun X => delta hl (Z X) f) (law lam D) := by
  haveI := probability hl hD
  obtain ⟨K,hK⟩ := (box_compact D (-b) b).exists_bound_of_continuousOn
    (error_cont hl D hf).continuousOn
  exact (integrable_const K).mono' ((error_cont hl D hf).measurable.comp hz).aestronglyMeasurable
    (hu.mono fun X hx => hK (Z X) fun i => abs_le.mp (hx i))

include h k hg in
theorem rateDerivative_cont : Continuous (rateDerivative hl F G g) :=
  (continuous_const.mul (prime_cont hl h k)).sub (continuous_const.mul hg.cont)

#print axioms shared_cont
#print axioms observed_measurable
#print axioms delta_int
#print axioms rateDerivative_cont
end SixBirdsBH.Replica.Gravitational.WallInverse
