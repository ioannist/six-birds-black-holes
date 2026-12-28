import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
The calculus return for the transparent-CFT semiclassical JT equations.

The independent inputs are actual derivatives of the boundary clock and the
inverse-coordinate dilaton profile, its third-order constraint, and the chiral
stress-tensor anomaly.  Neither the energy ODE nor an exponential trajectory is
an input.  The bulk geometric origin and quantum-state applicability of these
equations are external to this file.

The coefficient `C` is the positive Schwarzian coupling.  The coordinate stress
`T` has negative sign for evaporation; the physical outgoing flux is
`-T(f(t)) * f'(t)^2`.  All derivatives below are actual real derivatives.
-/

noncomputable section

open Set Filter
open scoped Topology Interval

namespace SixBirdsBH.Evaporation.JTTransparentBath

/-- Schwarzian evaluated on three ordinary derivative jets. -/
def schwarzianJet (v a j : ℝ) : ℝ := j / v - (3 / 2 : ℝ) * (a / v) ^ 2

/-- The usual Schwarzian, with its nonvanishing-velocity condition supplied by
the theorems using it. -/
def schwarzian (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  schwarzianJet (deriv f t) (deriv (deriv f) t) (deriv (deriv (deriv f)) t)

/-- Independent local equations on a set of physical times.  Smoothness is
needed only along the clock image.  In particular no successful-return field
and no energy evolution equation occur in this record. -/
structure Data (I : Set ℝ) where
  C : ℝ
  c : ℝ
  C_pos : 0 < C
  c_pos : 0 < c
  V : ℝ → ℝ
  V1 : ℝ → ℝ
  V2 : ℝ → ℝ
  V3 : ℝ → ℝ
  f : ℝ → ℝ
  T : ℝ → ℝ
  clock_deriv : ∀ t ∈ I, HasDerivAt f (V (f t)) t
  clock_pos : ∀ t ∈ I, 0 < V (f t)
  profile_deriv : ∀ t ∈ I, HasDerivAt V (V1 (f t)) (f t)
  profile_deriv_one : ∀ t ∈ I, HasDerivAt V1 (V2 (f t)) (f t)
  profile_deriv_two : ∀ t ∈ I, HasDerivAt V2 (V3 (f t)) (f t)
  dilaton_constraint : ∀ t ∈ I, V3 (f t) = -T (f t) / C
  anomaly : ∀ t ∈ I,
    T (f t) = (c / (24 * Real.pi)) *
      (V (f t) * V2 (f t) - V1 (f t) ^ 2 / 2) / V (f t) ^ 2

namespace Data

variable {I : Set ℝ} (D : Data I)

def velocity (t : ℝ) : ℝ := D.V (D.f t)
def acceleration (t : ℝ) : ℝ := D.V1 (D.f t) * D.V (D.f t)
def jerk (t : ℝ) : ℝ :=
  D.V2 (D.f t) * D.V (D.f t) ^ 2 + D.V1 (D.f t) ^ 2 * D.V (D.f t)

/-- The coordinate-profile expression, proved equal to the genuine Schwarzian
on open time domains below. -/
def clockSch (t : ℝ) : ℝ :=
  D.V (D.f t) * D.V2 (D.f t) - D.V1 (D.f t) ^ 2 / 2

def energy (t : ℝ) : ℝ := -D.C * D.clockSch t
def outgoingFlux (t : ℝ) : ℝ := -D.T (D.f t) * D.V (D.f t) ^ 2
def rate : ℝ := D.c / (24 * Real.pi * D.C)

theorem rate_pos : 0 < D.rate := by
  dsimp [rate]
  exact div_pos D.c_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) D.C_pos)

theorem hasDerivAt_velocity {t : ℝ} (ht : t ∈ I) :
    HasDerivAt D.velocity (D.acceleration t) t := by
  exact (D.profile_deriv t ht).comp t (D.clock_deriv t ht)

theorem hasDerivAt_acceleration {t : ℝ} (ht : t ∈ I) :
    HasDerivAt D.acceleration (D.jerk t) t := by
  have h1 := (D.profile_deriv_one t ht).comp t (D.clock_deriv t ht)
  have h0 := (D.profile_deriv t ht).comp t (D.clock_deriv t ht)
  convert h1.mul h0 using 1 <;> dsimp [acceleration, jerk] <;> ring

/-- This is the central cancellation: differentiating the profile expression
leaves exactly `V² V'''`, with no evolution law assumed. -/
theorem hasDerivAt_clockSch {t : ℝ} (ht : t ∈ I) :
    HasDerivAt D.clockSch (D.V (D.f t) ^ 2 * D.V3 (D.f t)) t := by
  have h0 := (D.profile_deriv t ht).comp t (D.clock_deriv t ht)
  have h1 := (D.profile_deriv_one t ht).comp t (D.clock_deriv t ht)
  have h2 := (D.profile_deriv_two t ht).comp t (D.clock_deriv t ht)
  convert (h0.mul h2).sub ((h1.pow 2).div_const 2) using 1 <;>
    dsimp [clockSch] <;> ring

theorem schwarzianJet_eq_clockSch {t : ℝ} (ht : t ∈ I) :
    schwarzianJet (D.velocity t) (D.acceleration t) (D.jerk t) = D.clockSch t := by
  have hv : D.V (D.f t) ≠ 0 := ne_of_gt (D.clock_pos t ht)
  dsimp [schwarzianJet, velocity, acceleration, jerk, clockSch]
  field_simp [hv]
  <;> ring

theorem deriv_clock {t : ℝ} (ht : t ∈ I) : deriv D.f t = D.velocity t :=
  (D.clock_deriv t ht).deriv

/-- Openness supplies the germ needed to identify derivatives of the actual
clock with the separately differentiated velocity and acceleration functions. -/
theorem deriv_two_clock (hI : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    deriv (deriv D.f) t = D.acceleration t := by
  have heq : deriv D.f =ᶠ[𝓝 t] D.velocity :=
    Filter.eventually_of_mem (hI.mem_nhds ht) (fun s hs => D.deriv_clock hs)
  exact ((D.hasDerivAt_velocity ht).congr_of_eventuallyEq heq).deriv

theorem deriv_three_clock (hI : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    deriv (deriv (deriv D.f)) t = D.jerk t := by
  have heq : deriv (deriv D.f) =ᶠ[𝓝 t] D.acceleration :=
    Filter.eventually_of_mem (hI.mem_nhds ht) (fun s hs => D.deriv_two_clock hI hs)
  exact ((D.hasDerivAt_acceleration ht).congr_of_eventuallyEq heq).deriv

theorem schwarzian_eq_clockSch (hI : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    schwarzian D.f t = D.clockSch t := by
  unfold schwarzian
  rw [D.deriv_clock ht, D.deriv_two_clock hI ht, D.deriv_three_clock hI ht]
  exact D.schwarzianJet_eq_clockSch ht

theorem energy_eq_neg_C_schwarzian (hI : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    D.energy t = -D.C * schwarzian D.f t := by
  rw [D.schwarzian_eq_clockSch hI ht]
  rfl

/-- Dilaton constraint plus chiral anomaly earn the physical-clock energy ODE. -/
theorem hasDerivAt_energy {t : ℝ} (ht : t ∈ I) :
    HasDerivAt D.energy (-D.rate * D.energy t) t := by
  have h := (D.hasDerivAt_clockSch ht).const_mul (-D.C)
  have hv : D.V (D.f t) ≠ 0 := ne_of_gt (D.clock_pos t ht)
  have hC : D.C ≠ 0 := ne_of_gt D.C_pos
  have he : -D.C * (D.V (D.f t) ^ 2 * D.V3 (D.f t)) =
      -D.rate * D.energy t := by
    rw [D.dilaton_constraint t ht, D.anomaly t ht]
    dsimp [rate, energy, clockSch]
    field_simp [hC, hv]
    <;> ring
  simpa only [energy, he] using h

theorem outgoingFlux_eq_rate_mul_energy {t : ℝ} (ht : t ∈ I) :
    D.outgoingFlux t = D.rate * D.energy t := by
  have hv : D.V (D.f t) ≠ 0 := ne_of_gt (D.clock_pos t ht)
  have hC : D.C ≠ 0 := ne_of_gt D.C_pos
  dsimp [outgoingFlux]
  rw [D.anomaly t ht]
  dsimp [rate, energy, clockSch]
  field_simp [hC, hv]
  <;> ring

/-- The chosen physical clock is injective and order preserving on every
convex time domain; positivity was an independent geometric input. -/
theorem strictMonoOn_clock (hI : Convex ℝ I) : StrictMonoOn D.f I := by
  apply strictMonoOn_of_deriv_pos hI
  · intro t ht
    exact (D.clock_deriv t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [(D.clock_deriv t (interior_subset ht)).deriv]
    exact D.clock_pos t (interior_subset ht)

end Data

/-- A generic integrating-factor uniqueness theorem on an arbitrary convex
time domain.  It allows zero or negative initial values and includes singleton
domains.  The trajectory is deduced from actual derivatives, not defined. -/
theorem exponential_of_hasDerivAt {E : ℝ → ℝ} {k : ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hE : ∀ t ∈ I, HasDerivAt E (-k * E t) t)
    {t₀ t : ℝ} (h₀ : t₀ ∈ I) (ht : t ∈ I) :
    E t = E t₀ * Real.exp (-k * (t - t₀)) := by
  let F : ℝ → ℝ := fun s => E s * Real.exp (k * s)
  have hF : ∀ s ∈ I, HasDerivAt F 0 s := by
    intro s hs
    have he := ((hasDerivAt_id s).const_mul k).exp
    convert (hE s hs).mul he using 1 <;> dsimp [F] <;> ring
  have hn : ‖F t - F t₀‖ ≤ 0 := by
    simpa using (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := (0 : ℝ)) (f' := fun _ => (0 : ℝ))
      (fun s hs => (hF s hs).hasDerivWithinAt)
      (fun _ _ => by simp) hI h₀ ht)
  have hsame : F t = F t₀ := sub_eq_zero.mp
    (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  have hexp : Real.exp (-k * (t - t₀)) * Real.exp (k * t) =
      Real.exp (k * t₀) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply (mul_right_cancel₀ (Real.exp_ne_zero (k * t)))
  calc
    E t * Real.exp (k * t) = E t₀ * Real.exp (k * t₀) := hsame
    _ = E t₀ * (Real.exp (-k * (t - t₀)) * Real.exp (k * t)) := by rw [hexp]
    _ = (E t₀ * Real.exp (-k * (t - t₀))) * Real.exp (k * t) := by ring

namespace Data

variable {I : Set ℝ} (D : Data I)

theorem energy_trajectory (hI : Convex ℝ I) {t₀ t : ℝ}
    (h₀ : t₀ ∈ I) (ht : t ∈ I) :
    D.energy t = D.energy t₀ * Real.exp (-D.rate * (t - t₀)) :=
  exponential_of_hasDerivAt hI (fun s hs => D.hasDerivAt_energy hs) h₀ ht

theorem energy_pos (hI : Convex ℝ I) {t₀ t : ℝ}
    (h₀ : t₀ ∈ I) (ht : t ∈ I) (hE : 0 < D.energy t₀) : 0 < D.energy t := by
  rw [D.energy_trajectory hI h₀ ht]
  exact mul_pos hE (Real.exp_pos _)

theorem outgoingFlux_pos (hI : Convex ℝ I) {t₀ t : ℝ}
    (h₀ : t₀ ∈ I) (ht : t ∈ I) (hE : 0 < D.energy t₀) :
    0 < D.outgoingFlux t := by
  rw [D.outgoingFlux_eq_rate_mul_energy ht]
  exact mul_pos D.rate_pos (D.energy_pos hI h₀ ht hE)

/-- Exact energy accounting, with ordinary Lebesgue interval integration in
physical time.  No positivity or ordering of the endpoints is needed. -/
theorem integral_outgoingFlux {a b : ℝ} (hseg : uIcc a b ⊆ I) :
    (∫ t in a..b, D.outgoingFlux t) = D.energy a - D.energy b := by
  have hcont : ContinuousOn D.energy (uIcc a b) := by
    intro t ht
    exact (D.hasDerivAt_energy (hseg ht)).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun t => D.rate * D.energy t)
      MeasureTheory.volume a b := (continuousOn_const.mul hcont).intervalIntegrable
  have hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s => -D.energy s) (D.rate * D.energy t) t := by
    intro t ht
    convert (D.hasDerivAt_energy (hseg ht)).neg using 1 <;> ring
  calc
    (∫ t in a..b, D.outgoingFlux t) = ∫ t in a..b, D.rate * D.energy t := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact D.outgoingFlux_eq_rate_mul_energy (hseg ht)
    _ = -D.energy b - -D.energy a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    _ = D.energy a - D.energy b := by ring

/-- If the independent equations continue for all future physical times, the
actual energy tends to zero.  No sign assumption on its initial value is used. -/
theorem tendsto_energy_atTop (hI : Convex ℝ I) (hfuture : Ici (0 : ℝ) ⊆ I) :
    Tendsto D.energy atTop (𝓝 0) := by
  have hlinear : Tendsto (fun t : ℝ => -D.rate * t) atTop atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr D.rate_pos) tendsto_id
  have hdecay := Real.tendsto_exp_atBot.comp hlinear
  have hmodel : Tendsto (fun t : ℝ => D.energy 0 * Real.exp (-D.rate * t))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul hdecay)
  refine Filter.Tendsto.congr' ?_ hmodel
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  symm
  simpa only [sub_zero] using
    (D.energy_trajectory hI (hfuture (by simp : (0 : ℝ) ∈ Set.Ici (0 : ℝ)))
      (hfuture (by simpa only [Set.mem_Ici] using ht)))

theorem tendsto_outgoingFlux_atTop (hI : Convex ℝ I) (hfuture : Ici (0 : ℝ) ⊆ I) :
    Tendsto D.outgoingFlux atTop (𝓝 0) := by
  have hmodel : Tendsto (fun t : ℝ => D.rate * D.energy t) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul (D.tendsto_energy_atTop hI hfuture))
  refine Filter.Tendsto.congr' ?_ hmodel
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (D.outgoingFlux_eq_rate_mul_energy (hfuture ht)).symm

/-- The outgoing energy integrated up to physical time `t` approaches the full
initial boundary energy.  This is a limit of actual integrals, rather than a
declared cumulative-emission variable. -/
theorem tendsto_integral_outgoingFlux_atTop (hI : Convex ℝ I)
    (hfuture : Ici (0 : ℝ) ⊆ I) :
    Tendsto (fun t : ℝ => ∫ s in (0 : ℝ)..t, D.outgoingFlux s)
      atTop (𝓝 (D.energy 0)) := by
  have hmodel : Tendsto (fun t : ℝ => D.energy 0 - D.energy t)
      atTop (𝓝 (D.energy 0)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds.sub (D.tendsto_energy_atTop hI hfuture))
  refine Filter.Tendsto.congr' ?_ hmodel
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hseg : uIcc (0 : ℝ) t ⊆ I := by
    rw [uIcc_of_le ht]
    intro s hs
    exact hfuture hs.1
  exact (D.integral_outgoingFlux hseg).symm

end Data

end SixBirdsBH.Evaporation.JTTransparentBath
