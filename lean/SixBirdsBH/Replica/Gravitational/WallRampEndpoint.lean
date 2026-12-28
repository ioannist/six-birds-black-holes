import SixBirdsBH.Replica.Gravitational.WallRampLeibniz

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

variable {H : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry F))
    (hg : Continuous (Function.uncurry G)) (hh : Continuous (Function.uncurry H))
    (hd₁ : ∀ x y, HasDerivAt (fun z => F z y) (G x y) x)
    (hd₂ : ∀ x y, HasDerivAt (fun z => G z y) (H x y) x)

theorem twice_deriv (hc : Continuous v) (hd₁ : ∀ x, HasDerivAt f (g x) x)
    (hd₂ : ∀ x, HasDerivAt g (v x) x) : ContDiff ℝ 2 f := by
  have hh : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun x => (hd₂ x).differentiableAt,by rwa [show deriv g = v from
      funext fun x => (hd₂ x).deriv]⟩
  suffices ContDiff ℝ (1+1) f by simpa
  rw [contDiff_succ_iff_deriv]
  exact ⟨fun x => (hd₁ x).differentiableAt,by norm_num,by rwa [show deriv f = g from
    funext fun x => (hd₁ x).deriv]⟩

include hc hg hh hd₁ hd₂

theorem whole_regular (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : confined μ) :
    ContDiff ℝ 2 (fun x => ∫ y, F x y ∂μ) :=
  twice_deriv (hμ.cont hh) (hμ.diff hc hg hd₁) (hμ.diff hg hh hd₂)

theorem tail_regular (hz : ∀ x, F x x = 0) (a : ℝ) : ContDiff ℝ 2 (tail a F) := by
  have ht (x : ℝ) : HasDerivAt (tail a F) (tail a G x) x := by
    simpa only [hz x,sub_zero] using tail_diff hc hg hd₁ a x
  have hi : Continuous (fun x => G x x) := hg.comp (continuous_id.prodMk continuous_id)
  exact twice_deriv (v := fun x => tail a H x - G x x)
    ((tail_cont hh a).sub hi) ht (tail_diff hg hh hd₂ a)

#print axioms twice_deriv
#print axioms whole_regular
#print axioms tail_regular
end SixBirdsBH.Replica.Gravitational.WallInverse
