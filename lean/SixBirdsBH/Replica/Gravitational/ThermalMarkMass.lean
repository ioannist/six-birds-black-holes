import SixBirdsBH.Replica.Gravitational.ThermalMarkGibbs

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open ThermalWindow
variable {x y u h s a b d φ κ β C : ℝ}
variable {i j : ℕ}
open scoped Classical

theorem major : Integrable blanket := by
  have hh := ((integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul (4*π)).add
    ((integrable_mul_exp_neg_mul_sq (b := 1) zero_lt_one).norm.const_mul 2)
  apply hh.congr
  refine Eventually.of_forall fun z => ?_
  simp only [Pi.add_apply,blanket,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  ring

theorem pointwise (z : ℝ) : Tendsto (fun μ => gibbs μ z) atTop (𝓝 (main z)) := by
  let s μ := center μ z
  have hs : ∀ᶠ μ in atTop, central μ (s μ) := (central_z z).mono fun _ h => h.1
  have ht := converges tendsto_id hs
  have hu : Tendsto s atTop atTop := tendsto_atTop_mono' atTop
    (hs.mono fun _ h => h.1) (tendsto_id.const_mul_atTop (show (0:ℝ) < 3*π by positivity))
  have hd : Tendsto (fun μ => -4*π*s μ) atTop atBot := by
    simpa only [neg_mul] using tendsto_neg_atTop_atBot.comp
      (hu.const_mul_atTop (show (0:ℝ) < 4*π by positivity))
  have hv := (ht.mul_const (exp (-1*z^2))).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_exp_atBot.comp hd))
  simp only [sub_zero,mul_one] at hv
  refine hv.congr' ?_
  filter_upwards [hu.eventually (eventually_ge_atTop (0:ℝ))] with μ hx
  exact (if_pos hx).symm

theorem converge_mass (f : ℝ → ℝ → ℝ)
    (h : ∀ μ, Measurable (f μ))
    (h₁ : ∀ μ, 1 ≤ μ → ∀ z, 0 ≤ f μ z ∧ f μ z ≤ blanket z)
    (h₂ : ∀ z, Tendsto (fun μ => f μ z) atTop (𝓝 (main z))) :
    Tendsto (fun μ => ∫ z, f μ z) atTop (𝓝 (4*π*√π)) := by
  have he : ∫ z, main z = 4*π*√π := by
    unfold main;rw [integral_const_mul,integral_gaussian,div_one]
  rw [← he]
  apply tendsto_integral_filter_of_dominated_convergence blanket
    (Eventually.of_forall fun μ => (h μ).aestronglyMeasurable) _ major
    (Eventually.of_forall h₂)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with μ hm
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h₁ μ hm z).1];exact (h₁ μ hm z).2

def share (μ : ℝ) := (∫ z, portion μ z)/(∫ z, gibbs μ z)

theorem limit_share : Tendsto share atTop (𝓝 1) := by
  have h₁ := converge_mass gibbs (fun μ => (both_meas μ).1) (fun μ hm z =>
    ⟨(sandwich hm z).1.trans (sandwich hm z).2.1,(sandwich hm z).2.2⟩) pointwise
  have h₂ := converge_mass portion (fun μ => (both_meas μ).2) (fun μ hm z =>
    ⟨(sandwich hm z).1,(sandwich hm z).2.1.trans (sandwich hm z).2.2⟩)
    (fun z => by simpa [portion] using (pointwise z).mul (take_tends z))
  have hn : (4*π*√π) ≠ 0 := by positivity
  simpa only [share,div_self hn] using h₂.div h₁ hn

theorem share_unit (hm : 1 ≤ μ) : share μ ∈ Set.Icc (0:ℝ) 1 := by
  have hu : Integrable (gibbs μ) := major.mono' (both_meas μ).1.aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg ((sandwich hm z).1.trans (sandwich hm z).2.1)]
      exact (sandwich hm z).2.2)
  have hv : Integrable (portion μ) := hu.mono' (both_meas μ).2.aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sandwich hm z).1]
      exact (sandwich hm z).2.1)
  have hh := integral_mono hv hu (fun z => (sandwich hm z).2.1)
  have h₀ : 0 ≤ ∫ z, portion μ z := integral_nonneg (fun z => (sandwich hm z).1)
  exact ⟨div_nonneg h₀ (h₀.trans hh),div_le_one_of_le₀ hh (h₀.trans hh)⟩

#print axioms major
#print axioms pointwise
#print axioms converge_mass
#print axioms share
#print axioms limit_share
#print axioms share_unit
end SixBirdsBH.Replica.Gravitational.ThermalMark
