import SixBirdsBH.Replica.Gravitational.ThermalUVNormalization
import SixBirdsBH.Replica.Gravitational.ThermalUVPositive

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


open SoftClock hiding unitCost window prior weight
open TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium
open BohrThermalEmissionContinuumReturn BohrBeyRigidity SourceLimit MarkedLimit
variable {J : Band}

variable {ι : Type*} {p : Filter ι} [p.NeBot] [p.IsCountablyGenerated]
variable {ls : ι → ℝ}

theorem average_limit (hΦ : 0 < Φ) (hβ : 0 < β) (J : Band)
    (hl : ∀ i, 0 < ls i) (hs : Tendsto ls p (𝓝[>] (0:ℝ)))
    (f : ∀ i, SingleTest (ls i)) (z : ℝ → ℝ) (hf : ∀ i x, |f i x| ≤ M)
    (hz : ∀ u, 0 < u → Tendsto (fun i => f i (bohrRawQAngleMap (ls i) u)) p (𝓝 (z u))) :
    Tendsto (fun i => ∫ u in Ioi (0:ℝ), thermal (ls i) Φ β J u *
      f i (bohrRawQAngleMap (ls i) u)) p
      (𝓝 (∫ u in Ioi (0:ℝ), density Φ β J u * z u)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun u => envelope β Φ u * M)
    (.of_forall fun i => ((thermal_meas _ _ _ _).mul
      ((f i).continuous.comp (angle_cont _)).measurable).aestronglyMeasurable) ?_
    ((envelope_int hβ hΦ).mul_const M) ?_
  · have he := (tendsto_nhdsWithin_iff.mp hs).1.eventually_lt_const one_pos
    filter_upwards [he] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul,Real.norm_of_nonneg (thermal_nn _ _ _ _ _),Real.norm_eq_abs]
    exact mul_le_mul (thermal_le hβ hΦ (hl i) hi.le J hu) (hf i _) (abs_nonneg _)
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (rho_pos hu).le) (Real.exp_pos _).le)
  filter_upwards [thermal_lim hΦ β J,ae_restrict_mem measurableSet_Ioi] with u hu hs'
  exact (hu.comp hs).mul (hz u hs')

theorem cap_limit (hΦ : 0 < Φ) (hβ : 0 < β) (J : Band)
    (hl : ∀ i, 0 < ls i) (hs : Tendsto ls p (𝓝[>] (0:ℝ))) :
    Tendsto (fun i => ∫ u in Ioi (0:ℝ), thermal (ls i) Φ β J u) p (𝓝 (cap Φ β J)) := by
  simpa only [ContinuousMap.one_apply,mul_one,cap] using
    average_limit hΦ hβ J hl hs (fun _ => 1) (fun _ => 1)
      (M:=1) (by intro i x; simp) (fun _ _ => tendsto_const_nhds)

def law (Φ β : ℝ) (J : Band) (z : ℝ → ℝ) :=
  (∫ u in Ioi (0:ℝ), density Φ β J u * z u) / cap Φ β J

theorem prior_limit (hΦ : 0 < Φ) (hβ : 0 < β)
    (hl : ∀ i, 0 < ls i) (hs : Tendsto ls p (𝓝[>] (0:ℝ)))
    (hm : ∀ i, Admitted (hl i) (unitCost Φ (ls i)) J)
    (f : ∀ i, SingleTest (ls i)) (z : ℝ → ℝ) (hf : ∀ i x, |f i x| ≤ M)
    (hz : ∀ u, 0 < u → Tendsto (fun i => f i (bohrRawQAngleMap (ls i) u)) p (𝓝 (z u))) :
    Tendsto (fun i => prior (ls i) Φ β J (f i)) p (𝓝 (law Φ β J z)) := by
  obtain ⟨i,hi⟩ := (show ∀ᶠ i in p, 0 < ls i from .of_forall hl).exists
  have hw := interior_of_admitted hi hΦ (hm i)
  exact ((average_limit hΦ hβ J hl hs f z hf hz).div (cap_limit hΦ hβ J hl hs)
    (cap_pos hΦ hβ hw).ne').congr (fun j => (normalized (hl j) Φ β J (f j)).symm)

#print axioms average_limit
#print axioms cap_limit
#print axioms law
#print axioms prior_limit
end SixBirdsBH.Replica.Gravitational.ThermalUV
