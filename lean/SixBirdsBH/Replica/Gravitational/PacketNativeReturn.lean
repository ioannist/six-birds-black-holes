import SixBirdsBH.Replica.Gravitational.PacketNativeKernel
import SixBirdsBH.Replica.Gravitational.PacketNativeCube

/-!
# Native-Wall Joint Bounded-Test Limit Return

Assembles `PacketNativePath`, `PacketNativeKernel`, and `PacketNativeCube` to prove:
1. `joint_bounded_test_limit_from_dpp`: for any finite family `w : Fin m → ℝ → ℝ` of continuous
   nonnegative packet weights supported in `[1, 2]` and any `dpp : NativeLimitingDpp κ hκ`, the
   coupled finite native-wall gas `nativeGas κ hκ n` converges in the bounded-continuous joint test
   sense to `dpp.μ`. This keeps the eight-packet family (`1/(2N)`) and any separate operational
   packet family (such as `1/(4N)`) strictly parameterized and distinct.
2. `native_limit_from_dpp`: instantiating the eight canonical amplitudes `(amplitude j E)^2`
   produces the exact `PacketSpread.NativeLimit κ dpp.μ` witness consumed by
   `PacketSpreadReturn.native_return`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketNative

open MeasureTheory Set Filter Real
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.PacketSpread
open SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame
open SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt
open SixBirdsBH.Replica.Gravitational.SourceEightPackets
open scoped ENNReal Topology BigOperators

set_option maxHeartbeats 1000000

/-! ### Section 1: Parameterized Finite-Family Linear Statistics -/

/-- Joint linear statistics on the finite native-wall gas for an arbitrary finite family of packet
weights `w : Fin m → ℝ → ℝ`. -/
def generalPacketSum {m : ℕ} (w : Fin m → ℝ → ℝ) (d : Gas) (x : Fin d.M → ℝ) (i : Fin m) : ℝ :=
  ∑ a : Fin d.M, w i (physicalEnergy d.q (x a))

/-- Joint linear statistics on the limiting point configuration `Spectrum` for `w : Fin m → ℝ → ℝ`. -/
def generalSpectrumSum {m : ℕ} (w : Fin m → ℝ → ℝ) (s : Spectrum) (i : Fin m) : ℝ :=
  ∑ a : Fin s.1, w i (s.2 a)

theorem generalPacketSum_measurable {m : ℕ} {w : Fin m → ℝ → ℝ} (hw_cont : ∀ i, Continuous (w i))
    (d : Gas) : Measurable (generalPacketSum w d) := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Finset.measurable_sum _ fun a _ => ?_
  have hc : Continuous (fun x : Fin d.M → ℝ => w i (physicalEnergy d.q (x a))) :=
    (hw_cont i).comp ((by unfold physicalEnergy; fun_prop : Continuous (physicalEnergy d.q)).comp
      (continuous_apply a))
  exact hc.measurable

theorem generalSpectrumSum_measurable {m : ℕ} {w : Fin m → ℝ → ℝ} (hw_cont : ∀ i, Continuous (w i)) :
    Measurable (generalSpectrumSum w) := by
  refine measurable_pi_lambda _ fun i => ?_
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  suffices hh : Measurable (fun E : Fin n → ℝ => ∑ a : Fin n, w i (E a)) from hh hS
  refine Finset.measurable_sum _ fun a _ => ?_
  exact (hw_cont i).measurable.comp (measurable_pi_apply a)

theorem generalPacketSum_nonneg {m : ℕ} {w : Fin m → ℝ → ℝ} (hw_nn : ∀ i E, 0 ≤ w i E)
    (d : Gas) (x : Fin d.M → ℝ) (i : Fin m) : 0 ≤ generalPacketSum w d x i :=
  Finset.sum_nonneg fun _ _ => hw_nn i _

theorem generalSpectrumSum_nonneg {m : ℕ} {w : Fin m → ℝ → ℝ} (hw_nn : ∀ i E, 0 ≤ w i E)
    (s : Spectrum) (i : Fin m) : 0 ≤ generalSpectrumSum w s i :=
  Finset.sum_nonneg fun _ _ => hw_nn i _

/-- **General Packet-Family-Agnostic Joint Weak Limit.**
For any finite family of continuous nonnegative weights `w : Fin m → ℝ → ℝ` supported on `[1, 2]`,
`NativeLimitingDpp κ hκ` implies bounded-continuous joint test convergence along `nativeGas κ hκ`. -/
theorem joint_bounded_test_limit_from_dpp {κ : ℝ} (hκ : 0 < κ) (dpp : NativeLimitingDpp κ hκ)
    {m : ℕ} (w : Fin m → ℝ → ℝ) (hw_cont : ∀ i, Continuous (w i))
    (hw_nn : ∀ i E, 0 ≤ w i E) (hw_supp : ∀ i, ∀ E ∉ Icc (1 : ℝ) 2, w i E = 0)
    (F : (Fin m → ℝ) → ℝ) (hF_cont : Continuous F) (hF_bd : ∃ B : ℝ, ∀ y, |F y| ≤ B) :
    Tendsto (fun n => ∫ x, F (generalPacketSum w (nativeGas κ hκ n) x) ∂(nativeGas κ hκ n).law)
      atTop (𝓝 (∫ s, F (generalSpectrumSum w s) ∂dpp.μ)) := by
  haveI : ∀ n, IsProbabilityMeasure (nativeGas κ hκ n).law := fun n =>
    native_wall_probability (nativeGas κ hκ n).h0 (nativeGas κ hκ n).h1 (nativeGas κ hκ n).hm
  refine bounded_continuous_tendsto_of_joint_laplace
    (fun n => (nativeGas κ hκ n).law)
    (fun n => generalPacketSum w (nativeGas κ hκ n))
    (fun n => generalPacketSum_measurable hw_cont (nativeGas κ hκ n))
    (fun n x i => generalPacketSum_nonneg hw_nn (nativeGas κ hκ n) x i)
    dpp.μ (generalSpectrumSum w) (generalSpectrumSum_measurable hw_cont)
    (fun s i => generalSpectrumSum_nonneg hw_nn s i) ?_ F hF_cont hF_bd
  intro k
  let φ : ℝ → ℝ := fun E => ∑ i : Fin m, (k i : ℝ) * w i E
  have hφ_cont : Continuous φ :=
    continuous_finset_sum _ fun i _ => continuous_const.mul (hw_cont i)
  have hφ_nn : ∀ E, 0 ≤ φ E := fun E =>
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hw_nn i E)
  have hφ_supp : ∀ E ∉ Icc (1 : ℝ) 2, φ E = 0 := fun E hE =>
    Finset.sum_eq_zero fun i _ => by rw [hw_supp i E hE, mul_zero]
  have hfin : ∀ n (x : Fin (nativeGas κ hκ n).M → ℝ),
      (∑ i : Fin m, (k i : ℝ) * generalPacketSum w (nativeGas κ hκ n) x i) =
        ∑ a : Fin (nativeGas κ hκ n).M, φ (physicalEnergy (nativeGas κ hκ n).q (x a)) := fun n x => by
    simp only [generalPacketSum, φ]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hlim : ∀ s : Spectrum,
      (∑ i : Fin m, (k i : ℝ) * generalSpectrumSum w s i) = ∑ a : Fin s.1, φ (s.2 a) := fun s => by
    simp only [generalSpectrumSum, φ]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [hfin, hlim]
  exact native_dpp_general_laplace_tendsto hκ dpp hφ_cont hφ_nn hφ_supp

/-! ### Section 2: Return to `PacketSpread.NativeLimit` -/

/-- Exact eight-packet squared amplitude weight `w_j(E) = (amplitude j E)^2`. -/
def eightPacketWeight (j : Fin 8) (E : ℝ) : ℝ := (amplitude j E) ^ 2

theorem eightPacketWeight_continuous (j : Fin 8) : Continuous (eightPacketWeight j) := by
  unfold eightPacketWeight amplitude bump scaled
  have hg : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 1)).continuous
  exact ((hg.comp (continuous_const.sub
    ((by fun_prop : Continuous fun E : ℝ => 2 * ((8 : ℕ) * (E - 1) - (j.val + 1 / 2))).pow 2))).div_const _).pow 2

theorem eightPacketWeight_nonneg (j : Fin 8) (E : ℝ) : 0 ≤ eightPacketWeight j E :=
  sq_nonneg _

theorem eightPacketWeight_supp (j : Fin 8) (E : ℝ) (hE : E ∉ Icc (1 : ℝ) 2) :
    eightPacketWeight j E = 0 := by
  unfold eightPacketWeight
  rw [physical_amplitude, inside j hE]
  simp

theorem generalPacketSum_eightPacketWeight (d : Gas) (x : Fin d.M → ℝ) :
    generalPacketSum eightPacketWeight d x = full d x := by
  funext j
  simp [generalPacketSum, eightPacketWeight, full, packet, weights]

theorem generalSpectrumSum_eightPacketWeight (s : Spectrum) :
    generalSpectrumSum eightPacketWeight s = packet s := by
  funext j
  simp [generalSpectrumSum, eightPacketWeight, packet, weights]

/-- **Main Native-Wall Return (`NativeLimit κ dpp.μ`).**
Constructs the exact `PacketSpread.NativeLimit κ dpp.μ` witness consumed by
`PacketSpreadReturn.native_return` from the coupled native-wall path `nativeGas κ hκ` and the
packet-family-agnostic limiting DPP interface `NativeLimitingDpp κ hκ`. -/
theorem native_limit_from_dpp {κ : ℝ} (hκ : 0 < κ) (dpp : NativeLimitingDpp κ hκ) :
    NativeLimit κ dpp.μ := by
  refine ⟨nativeGas κ hκ, nativeGas_q_tendsto hκ, nativeGas_M_tendsto hκ,
    nativeGas_intensity_tendsto hκ, ?_⟩
  intro F hF_cont hF_bd
  have hlim := joint_bounded_test_limit_from_dpp hκ dpp eightPacketWeight
    eightPacketWeight_continuous eightPacketWeight_nonneg eightPacketWeight_supp F hF_cont hF_bd
  simpa only [generalPacketSum_eightPacketWeight, generalSpectrumSum_eightPacketWeight] using hlim

end SixBirdsBH.Replica.Gravitational.PacketNative
