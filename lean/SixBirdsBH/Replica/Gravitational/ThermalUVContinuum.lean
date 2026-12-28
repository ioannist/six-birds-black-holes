import SixBirdsBH.Replica.Gravitational.ThermalUVKernel
import SixBirdsBH.Replica.Gravitational.ThermalUVWindow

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

def densityRate (g Φ Ω : ℝ) (p : ℝ × ℝ) :=
  g ^ 2 * sourceGammaWeight p.1 p.2 *
    emissionBath Ω (spectralEnergy Φ p.1 - spectralEnergy Φ p.2)

/-- The same continuous extension as in the unmarked semigroup
comparison in BohrKernelAndMomentReturn. -/
theorem continuous_rates (g Φ : ℝ) (hΩ : 0 < Ω) : Continuous (densityRate g Φ Ω) := by
  have hG_cont : Continuous (fun z : ℝ => Complex.normSq (Complex.Gamma (2 + (z : ℂ) * Complex.I))) := by
    have hdiff (z : ℝ) : ContinuousAt (fun x : ℝ => Complex.Gamma (2 + (x : ℂ) * Complex.I)) z := by
      have harg : (2 : ℂ) + (z : ℂ) * Complex.I ∉ {w : ℂ | ∃ n : ℕ, w = -(n : ℂ)} := by
        rintro ⟨n, hn⟩
        have hre := congrArg Complex.re hn
        simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hG_at : ContinuousAt Complex.Gamma ((2 : ℂ) + (z : ℂ) * Complex.I) :=
        (Complex.differentiableAt_Gamma _ (fun n hn => harg ⟨n, hn⟩)).continuousAt
      have hlin : ContinuousAt (fun x : ℝ => (2 : ℂ) + (x : ℂ) * Complex.I) z := by fun_prop
      exact hG_at.comp_of_eq hlin rfl
    exact Complex.continuous_normSq.comp (continuous_iff_continuousAt.mpr hdiff)
  exact show Continuous (densityRate g Φ Ω) from by
    unfold densityRate sourceGammaWeight emissionBath spectralEnergy
    have h1 : Continuous (fun p : ℝ × ℝ => Complex.normSq (Complex.Gamma (2 + ((p.1 + p.2 : ℝ) : ℂ) * Complex.I) *
        Complex.Gamma (2 + ((p.1 - p.2 : ℝ) : ℂ) * Complex.I))) := by
      simp_rw [Complex.normSq_mul]
      exact (hG_cont.comp (continuous_fst.add continuous_snd)).mul
        (hG_cont.comp (continuous_fst.sub continuous_snd))
    have hbath_c : Continuous (fun w : ℝ => max w 0 / (Ω + max w 0)) :=
      (continuous_id.max continuous_const).div
        (continuous_const.add (continuous_id.max continuous_const))
        (fun w => (add_pos_of_pos_of_nonneg hΩ (le_max_right w 0)).ne')
    exact ((continuous_const.mul
      (((continuous_snd.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_snd))).div_const _).mul h1
        |>.div_const 6)).mul
      (hbath_c.comp (((continuous_fst.pow 2).div_const _).sub ((continuous_snd.pow 2).div_const _))))
def continuum (g Φ : ℝ) (hΩ : 0 < Ω) : Rates where
  en := ⟨_,en_continuous Φ⟩
  jump := ⟨_,continuous_rates g Φ hΩ⟩
  down u v hv _ := by
    change 0 ≤ densityRate g Φ Ω (u,v)
    unfold densityRate sourceGammaWeight emissionBath
    have hs : 0 ≤ Real.sinh (2 * Real.pi * v) := Real.sinh_nonneg_iff.mpr (by positivity)
    have hns := Complex.normSq_nonneg (Complex.Gamma (2 + ((u + v : ℝ) : ℂ) * Complex.I) *
      Complex.Gamma (2 + ((u - v : ℝ) : ℂ) * Complex.I))
    have hb : 0 ≤ max (spectralEnergy Φ u - spectralEnergy Φ v) 0 /
        (Ω + max (spectralEnergy Φ u - spectralEnergy Φ v) 0) :=
      div_nonneg (le_max_right _ _) (add_nonneg hΩ.le (le_max_right _ _))
    dsimp
    positivity

theorem limit_drop (g Φ : ℝ) (hΩ : 0 < Ω) (hv : v ∈ Ioo 0 u) :
    (continuum g Φ hΩ).jump (u,v) = sourceDropRate g Φ Ω u (u-v) := by
  rw [sourceDropRate,if_pos (show 0 < u-v ∧ u-v < u from
    ⟨sub_pos.mpr hv.2,sub_lt_self _ hv.1⟩), sub_sub_cancel]
  rfl

theorem uniform_rates (g : ℝ) (hΦ : 0 < Φ) (hΩ : 0 < Ω)
    (hl : ∀ i, 0 < ls i) (hs : Tendsto ls p (𝓝[>] (0:ℝ))) (hM : 0 ≤ M) :
    ∀ ε > 0, ∀ᶠ i in p, ∀ u ∈ Icc 0 M, ∀ v ∈ Ioo 0 u,
      |(cut (hl i) g Φ hΩ).jump (u,v) - (continuum g Φ hΩ).jump (u,v)| ≤ ε := by
  intro ε he
  filter_upwards [hs.eventually (bohr_mehler_drop_rate_uniform_tendsto_gamma
    (g:=g) hΦ hΩ hM ε he)] with i hi u hu v hv
  rw [cut_drop _ _ _ _ hv,limit_drop _ _ _ hv]
  exact hi u hu v (Ioo_subset_Icc_self hv)

#print axioms densityRate
#print axioms continuous_rates
#print axioms continuum
#print axioms limit_drop
#print axioms uniform_rates
end SixBirdsBH.Replica.Gravitational.ThermalUV
