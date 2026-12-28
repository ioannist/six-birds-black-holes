import SixBirdsBH.Replica.Gravitational.SoftClockEvent
import SixBirdsBH.Replica.Gravitational.BohrSoftStreamingNativeReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open SixBirdsQGGR SixBirdsBH.Decoding SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling

/-- The actual charged wire layout, population tolerance and compiled
arbitrary-reference output, for one never-reset native word. -/
def Recovered (C : ℝ) {d : ℕ} (E : Fin (2 ^ d) → ℝ)
    (O : Coupling (2^d)) (g Ω : ℝ) {δ : ℝ} (hδ : 0 < δ) (ε_tol : ℝ) (n : ℕ) : Prop :=
  (∃ i : Fin (2^d), ∀ ρ : Density (Fin (2^d)), bohrExcitedPopulation i
    (bohrTickDensity E O g Ω hδ.le ρ n) ≤ ε_tol/6) ∧
  let p_w := bohrPacketWires E
  let q_pkt := 2 * d + p_w
  let q_pol := 3 * d
  let ε_step := min 1 (8 * ε_tol / ((n : ℝ) + 1))
  let B_pkt : ℕ := 92 * q_pkt ^ 2 * 4 ^ q_pkt
  let A_pkt : ℕ := 8 * q_pkt * 4 ^ q_pkt
  let T_pkt : ℕ := 28 * q_pkt ^ 2 * 4 ^ q_pkt
  let ζ_pkt : ℝ := ε_step / (32 * max (A_pkt : ℝ) 1)
  let L_pkt : ℝ := C * (1 + Real.log (1 / ζ_pkt)) ^ bohrNativeExponent
  let B_pol : ℕ := 92 * q_pol ^ 2 * 4 ^ q_pol
  let A_pol : ℕ := 8 * q_pol * 4 ^ q_pol
  let T_pol : ℕ := 28 * q_pol ^ 2 * 4 ^ q_pol
  let ζ_pol : ℝ := ε_step / (32 * max (A_pol : ℝ) 1)
  let L_pol : ℝ := C * (1 + Real.log (1 / ζ_pol)) ^ bohrNativeExponent
  ∃ W_total : List (NativeLetter (BohrTotalLayout n d p_w)),
    Fintype.card (BohrTotalLayout n d p_w) =
      d + Fintype.card (BohrGarbageWires n d p_w) ∧
    (3 * d + (max q_pkt q_pol - 2) ≤ 7 * d - 2) ∧
    (max q_pkt q_pol + (max q_pkt q_pol - 2) ≤ 8 * d - 2) ∧
    (W_total.length : ℝ) ≤
      (n : ℝ) * (4 * ((B_pkt : ℝ) + (A_pkt : ℝ) * L_pkt)) +
        4 * ((B_pol : ℝ) + (A_pol : ℝ) * L_pol) ∧
    (bohrNativeTCount W_total : ℝ) ≤
      (n : ℝ) * ((T_pkt : ℝ) + (A_pkt : ℝ) * L_pkt) +
        ((T_pol : ℝ) + (A_pol : ℝ) * L_pol) ∧
    ∀ (r : ℕ) (X : Matrix (Fin r × Fin (2 ^ d)) (Fin r × Fin (2 ^ d)) ℂ),
      traceNorm (krausMap
        ((bohrCompiledStreamingChannel E O g Ω hδ.le n W_total).withReference (Fin r)).op X - X) ≤
        ε_tol * traceNorm X

variable {W : Type*} [MeasurableSpace W]

abbrev wallLaw (lam : ℝ) (D : ℕ) :=
  let q := canonicalHeatQ lam
  let b := bohrRawWallScale q * bohrRawWallFactor q
  bohrRawSpectrumLaw D (bohrRawPotential q) (-b) b

/-- All later ticks on the same good set. -/
def Ready (C lam b₀ Φ g Ω ε : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {d : ℕ} (μ : Measure W) (raw : W → Fin (2 ^ d) → ℝ) (B : W → Coupling (2 ^ d)) : Prop :=
  ∃ (N : ℕ) (G : Set (W × ℝ)), MeasurableSet G ∧ probabilityFloor (2 ^ d) ≤
    (μ.prod softBohrUniform) G ∧ ∀ p ∈ G, ∀ n ≥ N,
      Recovered C (bohrNativeSoftEnergy μ raw lam b₀ Φ p.1)
        (selectedBohrCoupling (canonicalHeatQ lam) (softBohrCoupling (B p.1) p.2)) g Ω hδ ε n

theorem wall_prob {lam : ℝ} (hlam : 0 < lam) {D : ℕ} (hD : 2 ≤ D) :
    IsProbabilityMeasure (wallLaw lam D) :=
  (bohr_soft_actual_raw_spacing_normalized hD (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).1

#print axioms wall_prob
end SixBirdsBH.Replica.Gravitational.SoftClock
