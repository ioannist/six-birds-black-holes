import SixBirdsBH.Replica.Gravitational.PacketSpreadDiagonal
import SixBirdsBH.Replica.Gravitational.PacketDatedReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

open EulerGaussianReceiver CanonicalFormationBall CanonicalPacketFrame EulerRayJets
open JtDysonAndEnsembleReturn PacketCircuit PacketCircuit.Realized
set_option synthInstance.maxSize 1200

/-- Only the original joint bounded-test limit and the three low-order
expansions remain. In particular no exponential estimates, mean offset
budget, moment convergence or eighth moment are hypotheses. -/
theorem native_return {g T δ : ℝ} (hd : 0 < δ)
    (hg : 0 < g) (hT : 20*g < T) (p : Program)
    (m : R) (S : Row → Row → ℝ)
    (c1 c2 c3 : ℝ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) :
    let N := numerator g T p.score
    let D := denominator g T
    ∃ R₀ K C : ℝ, 0 < R₀ ∧ ∀ κ ≥ K, ∀ (μ : Measure Spectrum) [IsProbabilityMeasure μ],
      let r (w : Spectrum) := weights (N := 8) κ w
      let Δ (w : Spectrum) := r w-1
      NativeLimit κ μ →
      (∀ i, |(∫ w, Δ w i ∂μ) - κ^(-2:ℤ)*m i| ≤ c1*κ^(-4:ℤ)) →
      (∀ i j, |(∫ w, (Δ w i - ∫ z, Δ z i ∂μ)*(Δ w j - ∫ z, Δ z j ∂μ) ∂μ)
        - κ^(-2:ℤ)*S i j| ≤ c2*κ^(-4:ℤ)) →
      (∀ i j k, |∫ w, (Δ w i - ∫ z, Δ z i ∂μ)*(Δ w j - ∫ z, Δ z j ∂μ)*
        (Δ w k - ∫ z, Δ z k ∂μ) ∂μ| ≤ c3*κ^(-4:ℤ)) →
      (∀ z, Installed R₀ κ p δ z) ∧
      IntegrableOn (atTimes κ p δ) (accepts κ g T) (law μ) ∧
      0 < D 1 ∧ D 1 / 2 ≤ (law μ).real (accepts κ g T) ∧
      |(∫ z in accepts κ g T, atTimes κ p δ z ∂law μ)/(law μ).real (accepts κ g T) - N 1 / D 1 -
        κ^(-2:ℤ)*eulerCoefficient N D m S| ≤ C * κ^(-4:ℤ) := by
  intro N D
  let U := (∑ i, |m i|) + c1
  let V := (∑ i, |S i i|) + c2
  obtain ⟨R₀,K,C,hR,hr⟩ := dated_return hd hg hT radius_pos p m S (radius^2*V) U
    c1 c2 c3 hc1 hc2 hc3
  refine ⟨R₀,max 1 K,C,hR,?_⟩
  intro κ hκ μ _ r Δ h h1 h2 h3
  obtain ⟨d,hd'⟩ := h.rows
  have ha (i : Row) := scalar_inputs ((le_max_left 1 K).trans hκ) (hd' i)
    hc1 hc2 (h1 i) (h2 i i)
  refine hr κ ((le_max_right 1 K).trans hκ) μ ?_ ?_ ?_ h1 h2 h3
  · intro i
    exact (ha i).1.trans (add_le_add_left (each_price m i) _)
  · intro i s hs
    exact ((ha i).2 s hs).1
  · intro i s hs
    exact ((ha i).2 s hs).2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (add_le_add_left (each_price (fun j => S j j) i) _) (sq_nonneg _)))

#print axioms native_return
end SixBirdsBH.Replica.Gravitational.PacketSpread
