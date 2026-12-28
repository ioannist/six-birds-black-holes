import SixBirdsBH.Replica.Gravitational.ReplicaDiracTangent
import SixBirdsBH.Replica.Gravitational.ReplicaDiracExhaustion

/-!
# Independent Dirac Gravitational Receiving Return & Two-Factor Assembly

Assembles the full-`b₀`-domain independent Dirac gravitational `λ²` receiving coefficient
`B_grav,2` and joins it with the interacting first-cap `-4N` reduction on one shared physical
dataset `(C₁, C₂, N, β, a₁, a₂, b₀, σ, t₁, t₂)`:

1. `wpVolume11_pos` and `wpVolume11_le_quad`: verifies positivity and quadratic growth of the
   Weil–Petersson orbifold volume `V_{1,1}(L) = (L² + 4π²) / 48`.
2. `IndependentDiracGeometricSource`: carries the common physical parameters, a preselected
   compatible handle-spin section `σ` fixed independently of `(β, t₁, t₂)`, the thick-moduli
   (`sys ≥ b₀`) handle integrands `D_int σ L` and `H_int σ L S T` (with single `L dL` gluing
   measure and `1/L` origin average, formal handle conversion `ν_top = 1/2`), the full reflecting
   NS annular determinant `Z_dirac` and winding kernel `M_geo` (annular conversion `1`), the
   physical weighted profile bound `P₀(L) + P₁(L) ≤ K (1 + L)² e^{η L}`, and the same-coordinate
   auxiliary positive-heat bound at `τ_* > 0`. Neither handle means nor receiving coefficients nor
   exhaustion limits are assumed as inputs.
3. `unmarked_handle_exhaustion`, `marked_handle_exhaustion`, `annular_covariance_well_defined`,
   and `independent_dirac_receiving_return`: prove both separate Gaussian tail bounds
   (`a₀ = C₁ / (2 β_max)`, `d₀ = η` and `a₁ = C₁ / (4 τ_*)`, `d₁ = η + 1/2`), full-`b₀`-domain
   convergence `B_grav2_R → B_grav2_full`, and the exact double-cap `J_grav_full` representation
   with holomorphic prefactor `z (β - z)`.
4. `two_factor_independent_receiving_assembly` and `dirac_independent_receiving_master_return`:
   assemble the exchanged two-factor receiving coefficient `B₁ + r² B₂` (with squared relative
   common-`κ` scale `r²` and zero mixed mean at `O(κ⁻²)`) and combine it with
   `first_cap_f22_lambda2_return` on one shared dataset.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaDirac

open Finset Filter Topology MeasureTheory Set
open scoped BigOperators InnerProductSpace

/-! ### Section 1: Geometric Conventions & Weil–Petersson Volume Bounds -/

section GeometricConventions

/-- Formal one-boundary genus-one topology conversion `ν_top = 1/2` (annular conversion is `1`). -/
def nuTop : ℝ := 1 / 2

/-- Physical real-time complex argument `z_t = β/2 + I t` (`β, t : ℝ`). -/
def realTimeZ (β t : ℝ) : ℂ := ((β / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)

/-- Positivity of the Weil–Petersson orbifold volume `V_{1,1}(L) = (L² + 4π²)/48`. -/
theorem wpVolume11_pos (L : ℝ) : 0 < wpVolume11 L := by
  unfold wpVolume11
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Quadratic envelope `V_{1,1}(L) ≤ ((1 + 4π²)/48) (1 + L)²` for all `L ≥ 0`. -/
theorem wpVolume11_le_quad {L : ℝ} (hL : 0 ≤ L) :
    wpVolume11 L ≤ ((1 + 4 * Real.pi ^ 2) / 48) * (1 + L) ^ 2 := by
  unfold wpVolume11
  have h1 : (1 : ℝ) ≤ (1 + L) ^ 2 := by nlinarith
  have hL2 : L ^ 2 ≤ (1 + L) ^ 2 := by nlinarith
  have hpi2 : 0 ≤ 4 * Real.pi ^ 2 := by positivity
  nlinarith

end GeometricConventions

/-! ### Section 2: Independent Dirac Geometric Source & Defined Integrals -/

section IndependentGeometricSource

/-- Physical geometric data for one factor of the independent Dirac gravitational receiving
coefficient on the full `b₀`-regulated thick moduli domain (`sys ≥ b₀`).
The handle-spin section `σ : SpinSection` is fixed independently of `(β, t₁, t₂)`.
Handle means, annular covariances, `J_grav`, and `B_grav,2` are NOT fields; they are defined
from these geometric operands below. -/
structure IndependentDiracGeometricSource (SpinSection : Type*) where
  σ : SpinSection
  C₁ : ℝ
  C₂ : ℝ
  hC₁ : 0 < C₁
  hC₂ : 0 < C₂
  N : ℕ
  hN : 1 ≤ N
  β : ℝ
  β_max : ℝ
  hβ : 0 < β
  hβ_le : β ≤ β_max
  a₁ : ℝ
  a₂ : ℝ
  ha₁ : 0 < a₁
  ha₂ : 0 < a₂
  b₀ : ℝ
  hb₀ : 0 < b₀
  t₁ : ℝ
  t₂ : ℝ
  Z₁ : ℂ
  Z₂ : ℂ
  hZ₁ : Z₁ ≠ 0
  hZ₂ : Z₂ ≠ 0
  D_int : SpinSection → ℝ → ℂ
  H_int : SpinSection → ℝ → ℂ → ℂ → ℂ
  Z_dirac : ℝ → ℂ
  M_geo : ℝ → ℂ → ℂ → ℂ
  F₀ : ℂ → ℂ → ℂ
  F₂ : ℂ → ℂ → ℂ
  P₀ : ℝ → ℝ
  P₁ : ℝ → ℝ
  hP₀_nn : ∀ L ∈ Ioi b₀, 0 ≤ P₀ L
  hP₁_nn : ∀ L ∈ Ioi b₀, 0 ≤ P₁ L
  K : ℝ
  η : ℝ
  hK : 0 ≤ K
  hη : 0 ≤ η
  hP_bound : ∀ L ∈ Ioi b₀, P₀ L + P₁ L ≤ K * wpVolume11 L * Real.exp (η * L)
  hD_bound : ∀ L ∈ Ioi b₀, ‖D_int σ L‖ ≤ P₀ L
  τ_star : ℝ
  M_aux : ℝ
  hτ_star : 0 < τ_star
  hM_aux : 0 ≤ M_aux
  hH_bound : ∀ (τ : Bool), ∀ L ∈ Ioi b₀, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
    ‖H_int σ L
      (2 * (a₁ : ℂ) + capAlpha (realTimeZ β (if τ then t₂ else t₁)) (β : ℂ) u v)
      (2 * (a₁ : ℂ) + capAlphaPrime (realTimeZ β (if τ then t₂ else t₁)) (β : ℂ) u v)‖ ≤
    (M_aux * (2 * Real.sinh (L / 2)) * Real.exp (-C₁ * L ^ 2 / (4 * τ_star))) * (P₀ L + P₁ L)
  K_ann : ℝ
  η_ann : ℝ
  τ_ann : ℝ
  M_ann : ℝ
  hK_ann : 0 ≤ K_ann
  hη_ann : 0 ≤ η_ann
  hτ_ann : 0 < τ_ann
  hM_ann : 0 ≤ M_ann
  hZ_dirac_bound : ∀ b ∈ Ioi b₀, ‖Z_dirac b‖ ≤ K_ann * (1 + b) ^ 2 * Real.exp (η_ann * b)
  hM_geo_bound : ∀ (τ : Bool), ∀ b ∈ Ioi b₀, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
    ‖M_geo b
      (2 * (a₁ : ℂ) + capAlpha (realTimeZ β (if τ then t₂ else t₁)) (β : ℂ) u v)
      (2 * (a₁ : ℂ) + capAlphaPrime (realTimeZ β (if τ then t₂ else t₁)) (β : ℂ) u v)‖ ≤
    M_ann * (2 * Real.sinh (b / 2)) * Real.exp (-C₁ * b ^ 2 / (4 * τ_ann))
  hD_meas : AEStronglyMeasurable (D_int σ) (volume.restrict (Ioi b₀))
  hH_meas : ∀ (τ : Bool), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
    AEStronglyMeasurable (fun L : ℝ =>
      H_int σ L
        (2 * (a₁ : ℂ) + capAlpha (realTimeZ β (if τ then t₂ else t₁)) (β : ℂ) q.1 q.2)
        (2 * (a₁ : ℂ) + capAlphaPrime (realTimeZ β (if τ then t₂ else t₁)) (β : ℂ) q.1 q.2))
      (volume.restrict (Ioi b₀))
  hH_cont : ∀ (τ : Bool), ∀ᵐ L ∂(volume.restrict (Ioi b₀)),
    ContinuousOn (fun q : ℝ × ℝ =>
      H_int σ L
        (2 * (a₁ : ℂ) + capAlpha (realTimeZ β (if τ then t₂ else t₁)) (β : ℂ) q.1 q.2)
        (2 * (a₁ : ℂ) + capAlphaPrime (realTimeZ β (if τ then t₂ else t₁)) (β : ℂ) q.1 q.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  hZ_dirac_cont : ContinuousOn Z_dirac (Ici b₀)
  hM_geo_cont : ∀ (τ : Bool), ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
    M_geo p.1
      (2 * (a₁ : ℂ) + capAlpha (realTimeZ β (if τ then t₂ else t₁)) (β : ℂ) p.2.1 p.2.2)
      (2 * (a₁ : ℂ) + capAlphaPrime (realTimeZ β (if τ then t₂ else t₁)) (β : ℂ) p.2.1 p.2.2))
    (Ici b₀ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
  hF₀_cont : ∀ (τ : Bool), ContinuousOn (fun q : ℝ × ℝ =>
    F₀ (2 * (a₁ : ℂ) + capAlpha (realTimeZ β (if τ then t₂ else t₁)) (β : ℂ) q.1 q.2)
      (2 * (a₁ : ℂ) + capAlphaPrime (realTimeZ β (if τ then t₂ else t₁)) (β : ℂ) q.1 q.2))
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  hF₂_cont : ∀ (τ : Bool), ContinuousOn (fun q : ℝ × ℝ =>
    F₂ (2 * (a₂ : ℂ) + capAlpha (realTimeZ β (if τ then t₂ else t₁)) (β : ℂ) q.1 q.2)
      (2 * (a₂ : ℂ) + capAlphaPrime (realTimeZ β (if τ then t₂ else t₁)) (β : ℂ) q.1 q.2))
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

variable {SpinSection : Type*}

/-- Complex time coordinate `z_τ = β/2 + I (if τ then t₂ else t₁)` for `G`. -/
def geomTimeZ (G : IndependentDiracGeometricSource SpinSection) (τ : Bool) : ℂ :=
  realTimeZ G.β (if τ then G.t₂ else G.t₁)

/-- Unmarked handle integrand `ν_top * L * T_{C₁}(β, L) * D_int(σ, L)`. -/
def unmarkedHandleIntegrand (G : IndependentDiracGeometricSource SpinSection) (L : ℝ) : ℂ :=
  (nuTop : ℂ) * ((L * jtTrumpet G.C₁ G.β L : ℝ) : ℂ) * G.D_int G.σ L

/-- Finite-`R` unmarked handle integral `g_Z^R(β) = ∫_{b₀}^R unmarkedHandleIntegrand G L dL`. -/
def gZ_R (G : IndependentDiracGeometricSource SpinSection) (R : ℝ) : ℂ :=
  ∫ L in G.b₀..R, unmarkedHandleIntegrand G L

/-- Full-`b₀`-domain unmarked handle integral `g_Z(β) = ∫_{b₀}^∞ unmarkedHandleIntegrand G L dL`. -/
def gZ_full (G : IndependentDiracGeometricSource SpinSection) : ℂ :=
  ∫ L in Ioi G.b₀, unmarkedHandleIntegrand G L

/-- Marked handle integrand `ν_top * L * H_int(σ, L, S, T)` (single `L dL` gluing measure). -/
def markedHandleIntegrand (G : IndependentDiracGeometricSource SpinSection) (L : ℝ) (S T : ℂ) : ℂ :=
  (nuTop : ℂ) * (L : ℂ) * G.H_int G.σ L S T

/-- Finite-`R` marked handle integral `g_F^R(S, T) = ∫_{b₀}^R markedHandleIntegrand G L S T dL`. -/
def gF_R (G : IndependentDiracGeometricSource SpinSection) (R : ℝ) (S T : ℂ) : ℂ :=
  ∫ L in G.b₀..R, markedHandleIntegrand G L S T

/-- Full-`b₀`-domain marked handle integral `g_F(S, T) = ∫_{b₀}^∞ markedHandleIntegrand G L S T dL`. -/
def gF_full (G : IndependentDiracGeometricSource SpinSection) (S T : ℂ) : ℂ :=
  ∫ L in Ioi G.b₀, markedHandleIntegrand G L S T

/-- Finite-`R` marked double-cap handle mean `g_{A_τ}^R`. -/
def gA_R (G : IndependentDiracGeometricSource SpinSection) (τ : Bool) (R : ℝ) : ℂ :=
  doubleCapIntegral (geomTimeZ G τ) (G.β : ℂ) (G.a₁ : ℂ) (G.a₂ : ℂ) (gF_R G R) G.F₂

/-- Full-`b₀`-domain marked double-cap handle mean `g_{A_τ}`. -/
def gA_full (G : IndependentDiracGeometricSource SpinSection) (τ : Bool) : ℂ :=
  doubleCapIntegral (geomTimeZ G τ) (G.β : ℂ) (G.a₁ : ℂ) (G.a₂ : ℂ) (gF_full G) G.F₂

/-- Full reflecting NS annular marked/empty covariance integrand (annular conversion `1`). -/
def annularCFZIntegrand (G : IndependentDiracGeometricSource SpinSection) (b : ℝ) (S T : ℂ) : ℂ :=
  ((b * jtTrumpet G.C₁ G.β b : ℝ) : ℂ) * G.Z_dirac b * G.M_geo b S T

/-- Full reflecting NS annular empty/empty covariance integrand (annular conversion `1`). -/
def annularCZZIntegrand (G : IndependentDiracGeometricSource SpinSection) (b : ℝ) : ℂ :=
  ((b * (jtTrumpet G.C₁ G.β b) ^ 2 : ℝ) : ℂ) * G.Z_dirac b

/-- Full-`b₀`-domain reflecting NS annular covariance `C_FZ(S, T; β)`. -/
def C_FZ_full (G : IndependentDiracGeometricSource SpinSection) (S T : ℂ) : ℂ :=
  ∫ b in Ioi G.b₀, annularCFZIntegrand G b S T

/-- Full-`b₀`-domain reflecting NS annular partition variance `C_ZZ(β, β)`. -/
def C_ZZ_full (G : IndependentDiracGeometricSource SpinSection) : ℂ :=
  ∫ b in Ioi G.b₀, annularCZZIntegrand G b

/-- Double-cap reflecting NS annular covariance `C_{A_τ, Z}`. -/
def C_AZ_full (G : IndependentDiracGeometricSource SpinSection) (τ : Bool) : ℂ :=
  doubleCapIntegral (geomTimeZ G τ) (G.β : ℂ) (G.a₁ : ℂ) (G.a₂ : ℂ) (C_FZ_full G) G.F₂

/-- Disk double-cap amplitude `A_τ` for factor 1 against spectator `F₂`. -/
def diskA_tau (G : IndependentDiracGeometricSource SpinSection) (τ : Bool) : ℂ :=
  doubleCapIntegral (geomTimeZ G τ) (G.β : ℂ) (G.a₁ : ℂ) (G.a₂ : ℂ) G.F₀ G.F₂

/-- Finite-`R` gravitational receiving functional `J_grav^R(S, T; β)`. -/
def J_grav_R (G : IndependentDiracGeometricSource SpinSection) (R : ℝ) (S T : ℂ) : ℂ :=
  gravReceivingJ G.F₀ (gF_R G R) (fun S' T' _ => C_FZ_full G S' T')
    (fun _ => G.Z₁) (fun _ => gZ_R G R) (fun _ _ => C_ZZ_full G) S T (G.β : ℂ)

/-- Full-`b₀`-domain gravitational receiving functional `J_grav(S, T; β)`. -/
def J_grav_full (G : IndependentDiracGeometricSource SpinSection) (S T : ℂ) : ℂ :=
  gravReceivingJ G.F₀ (gF_full G) (fun S' T' _ => C_FZ_full G S' T')
    (fun _ => G.Z₁) (fun _ => gZ_full G) (fun _ _ => C_ZZ_full G) S T (G.β : ℂ)

/-- Finite-`R` factor-one gravitational receiving coefficient `B_grav,2^R`. -/
def B_grav2_R (G : IndependentDiracGeometricSource SpinSection) (R : ℝ) : ℂ :=
  factorOneGravReceivingB2 G.N G.Z₁ G.Z₂
    (diskA_tau G false) (diskA_tau G true)
    (gA_R G false R) (gA_R G true R)
    (gZ_R G R)
    (C_AZ_full G false) (C_AZ_full G true)
    (C_ZZ_full G)

/-- Full-`b₀`-domain factor-one gravitational receiving coefficient `B_grav,2`. -/
def B_grav2_full (G : IndependentDiracGeometricSource SpinSection) : ℂ :=
  factorOneGravReceivingB2 G.N G.Z₁ G.Z₂
    (diskA_tau G false) (diskA_tau G true)
    (gA_full G false) (gA_full G true)
    (gZ_full G)
    (C_AZ_full G false) (C_AZ_full G true)
    (C_ZZ_full G)

end IndependentGeometricSource

/-! ### Section 3: Separate Gaussian Exhaustion & Full-Domain Receiving Return -/

section FullDomainReceivingReturn

variable {SpinSection : Type*}

/-- **Unmarked Handle Exhaustion (`a₀ = C₁ / (2 β_max)`, `d₀ = η`):**
proves integrability on `(b₀, ∞)`, explicit cubic-Gaussian tail error, and `g_Z^R → g_Z`. -/
theorem unmarked_handle_exhaustion (G : IndependentDiracGeometricSource SpinSection) :
    IntegrableOn (unmarkedHandleIntegrand G) (Ioi G.b₀) volume ∧
    (∀ R : ℝ, max (max G.b₀ 1) (2 * G.η / unmarkedGaussianRate G.C₁ G.β_max) ≤ R →
      ‖gZ_full G - gZ_R G R‖ ≤
        (nuTop * (G.K * ((1 + 4 * Real.pi ^ 2) / 48)) * Real.sqrt (G.C₁ / (2 * Real.pi * G.β))) *
          cubicGaussianTailBound (unmarkedGaussianRate G.C₁ G.β_max) R) ∧
    Tendsto (gZ_R G) atTop (𝓝 (gZ_full G)) := by
  have ha₀ : 0 < unmarkedGaussianRate G.C₁ G.β_max := by
    unfold unmarkedGaussianRate
    have hC₁ : 0 < G.C₁ := G.hC₁
    have hβm : 0 < G.β_max := lt_of_lt_of_le G.hβ G.hβ_le
    positivity
  set Keff : ℝ := G.K * ((1 + 4 * Real.pi ^ 2) / 48)
  have hKeff : 0 ≤ Keff := by dsimp only [Keff]; have := G.hK; positivity
  have hM₀ : 0 ≤ nuTop * Keff * Real.sqrt (G.C₁ / (2 * Real.pi * G.β)) := by
    unfold nuTop; positivity
  have hmeas : AEStronglyMeasurable (unmarkedHandleIntegrand G) (volume.restrict (Ioi G.b₀)) := by
    unfold unmarkedHandleIntegrand jtTrumpet
    have h1 : Continuous (fun L : ℝ => (nuTop : ℂ) *
        ((L * (Real.sqrt (G.C₁ / (2 * Real.pi * G.β)) * Real.exp (-G.C₁ * L ^ 2 / (2 * G.β))) : ℝ) : ℂ)) := by
      fun_prop
    exact h1.aestronglyMeasurable.mul G.hD_meas
  have hbd : ∀ L ∈ Ioi G.b₀, ‖unmarkedHandleIntegrand G L‖ ≤
      (nuTop * Keff * Real.sqrt (G.C₁ / (2 * Real.pi * G.β))) *
        ((1 + L) ^ 3 * Real.exp (-(unmarkedGaussianRate G.C₁ G.β_max) * L ^ 2 + G.η * L)) := by
    intro L (hL : G.b₀ < L)
    have hL0 : 0 ≤ L := le_of_lt (lt_trans G.hb₀ hL)
    have hT_nn : 0 ≤ jtTrumpet G.C₁ G.β L := by unfold jtTrumpet; positivity
    have hP_quad : G.P₀ L + G.P₁ L ≤ Keff * (1 + L) ^ 2 * Real.exp (G.η * L) := by
      calc G.P₀ L + G.P₁ L ≤ G.K * wpVolume11 L * Real.exp (G.η * L) := G.hP_bound L hL
        _ ≤ G.K * (((1 + 4 * Real.pi ^ 2) / 48) * (1 + L) ^ 2) * Real.exp (G.η * L) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left (wpVolume11_le_quad hL0) G.hK
        _ = Keff * (1 + L) ^ 2 * Real.exp (G.η * L) := by dsimp only [Keff]; ring
    have hD_le : ‖G.D_int G.σ L‖ ≤ Keff * (1 + L) ^ 2 * Real.exp (G.η * L) :=
      (G.hD_bound L hL).trans <| (le_add_of_nonneg_right (G.hP₁_nn L hL)).trans hP_quad
    have hmaj := unmarked_handle_integrand_le (η := G.η) G.hC₁ G.hβ G.hβ_le hKeff hL0
    unfold unmarkedHandleIntegrand
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by unfold nuTop; norm_num), Real.norm_of_nonneg (mul_nonneg hL0 hT_nn)]
    calc nuTop * (L * jtTrumpet G.C₁ G.β L) * ‖G.D_int G.σ L‖
        ≤ nuTop * (L * jtTrumpet G.C₁ G.β L * (Keff * (1 + L) ^ 2 * Real.exp (G.η * L))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hD_le (mul_nonneg hL0 hT_nn)) (by unfold nuTop; norm_num)
      _ ≤ nuTop * ((Keff * Real.sqrt (G.C₁ / (2 * Real.pi * G.β))) *
            ((1 + L) ^ 3 * Real.exp (-(unmarkedGaussianRate G.C₁ G.β_max) * L ^ 2 + G.η * L))) :=
          mul_le_mul_of_nonneg_left hmaj (by unfold nuTop; norm_num)
      _ = _ := by ring
  simpa only [gZ_R, gZ_full] using
    handle_integral_exhaustion_tendsto hM₀ ha₀ G.hη hmeas hbd

/-- **Marked Handle Exhaustion (`a₁ = C₁ / (4 τ_*)`, `d₁ = η + 1/2`):**
for both physical times `τ : Bool`, proves (i) pointwise `g_F^R → g_F` with explicit Gaussian tail
bound on `[0, 1]²`, (ii) continuity of `g_F * F₂` on `[0, 1]²`, and (iii) `g_{A_τ}^R → g_{A_τ}`. -/
theorem marked_handle_exhaustion (G : IndependentDiracGeometricSource SpinSection) (τ : Bool) :
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      Tendsto (fun R : ℝ => gF_R G R
          (2 * (G.a₁ : ℂ) + capAlpha (geomTimeZ G τ) (G.β : ℂ) u v)
          (2 * (G.a₁ : ℂ) + capAlphaPrime (geomTimeZ G τ) (G.β : ℂ) u v))
        atTop
        (𝓝 (gF_full G
          (2 * (G.a₁ : ℂ) + capAlpha (geomTimeZ G τ) (G.β : ℂ) u v)
          (2 * (G.a₁ : ℂ) + capAlphaPrime (geomTimeZ G τ) (G.β : ℂ) u v)))) ∧
    ContinuousOn (fun q : ℝ × ℝ =>
      gF_full G (2 * (G.a₁ : ℂ) + capAlpha (geomTimeZ G τ) (G.β : ℂ) q.1 q.2)
        (2 * (G.a₁ : ℂ) + capAlphaPrime (geomTimeZ G τ) (G.β : ℂ) q.1 q.2) *
      G.F₂ (2 * (G.a₂ : ℂ) + capAlpha (geomTimeZ G τ) (G.β : ℂ) q.1 q.2)
        (2 * (G.a₂ : ℂ) + capAlphaPrime (geomTimeZ G τ) (G.β : ℂ) q.1 q.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
    Tendsto (gA_R G τ) atTop (𝓝 (gA_full G τ)) := by
  have ha₁ : 0 < markedGaussianRate G.C₁ G.τ_star := by
    unfold markedGaussianRate; have := G.hC₁; have := G.hτ_star; positivity
  have hd₁ : 0 ≤ markedLinearPrice G.η := by unfold markedLinearPrice; linarith [G.hη]
  set Keff : ℝ := G.K * ((1 + 4 * Real.pi ^ 2) / 48)
  have hKeff : 0 ≤ Keff := by dsimp only [Keff]; have := G.hK; positivity
  have hM₁ : 0 ≤ nuTop * (Keff * G.M_aux) := by
    unfold nuTop; have := G.hM_aux; positivity
  have hmeas : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      AEStronglyMeasurable (fun L : ℝ =>
        markedHandleIntegrand G L
          (2 * (G.a₁ : ℂ) + capAlpha (geomTimeZ G τ) (G.β : ℂ) q.1 q.2)
          (2 * (G.a₁ : ℂ) + capAlphaPrime (geomTimeZ G τ) (G.β : ℂ) q.1 q.2))
        (volume.restrict (Ioi G.b₀)) := fun q hq => by
    unfold markedHandleIntegrand
    have hpre : Continuous (fun L : ℝ => (nuTop : ℂ) * (L : ℂ)) := by fun_prop
    exact hpre.aestronglyMeasurable.mul (G.hH_meas τ q hq)
  have hcont : ∀ᵐ L ∂(volume.restrict (Ioi G.b₀)),
      ContinuousOn (fun q : ℝ × ℝ =>
        markedHandleIntegrand G L
          (2 * (G.a₁ : ℂ) + capAlpha (geomTimeZ G τ) (G.β : ℂ) q.1 q.2)
          (2 * (G.a₁ : ℂ) + capAlphaPrime (geomTimeZ G τ) (G.β : ℂ) q.1 q.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (G.hH_cont τ).mono fun L hL => continuousOn_const.mul hL
  have hbd : ∀ L ∈ Ioi G.b₀, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ‖markedHandleIntegrand G L
        (2 * (G.a₁ : ℂ) + capAlpha (geomTimeZ G τ) (G.β : ℂ) u v)
        (2 * (G.a₁ : ℂ) + capAlphaPrime (geomTimeZ G τ) (G.β : ℂ) u v)‖ ≤
      (nuTop * (Keff * G.M_aux)) *
        ((1 + L) ^ 3 * Real.exp (-(markedGaussianRate G.C₁ G.τ_star) * L ^ 2 + markedLinearPrice G.η * L)) := by
    intro L (hL : G.b₀ < L) u hu v hv
    have hL0 : 0 ≤ L := le_of_lt (lt_trans G.hb₀ hL)
    have hsinh_nn : 0 ≤ 2 * Real.sinh (L / 2) := by
      rw [Real.sinh_eq]; have := Real.exp_le_exp.mpr (show -(L / 2) ≤ L / 2 by linarith); linarith
    have hP_quad : G.P₀ L + G.P₁ L ≤ Keff * (1 + L) ^ 2 * Real.exp (G.η * L) := by
      calc G.P₀ L + G.P₁ L ≤ G.K * wpVolume11 L * Real.exp (G.η * L) := G.hP_bound L hL
        _ ≤ G.K * (((1 + 4 * Real.pi ^ 2) / 48) * (1 + L) ^ 2) * Real.exp (G.η * L) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left (wpVolume11_le_quad hL0) G.hK
        _ = Keff * (1 + L) ^ 2 * Real.exp (G.η * L) := by dsimp only [Keff]; ring
    have hH_le : ‖G.H_int G.σ L
        (2 * (G.a₁ : ℂ) + capAlpha (geomTimeZ G τ) (G.β : ℂ) u v)
        (2 * (G.a₁ : ℂ) + capAlphaPrime (geomTimeZ G τ) (G.β : ℂ) u v)‖ ≤
        (G.M_aux * (2 * Real.sinh (L / 2)) * Real.exp (-G.C₁ * L ^ 2 / (4 * G.τ_star))) *
          (Keff * (1 + L) ^ 2 * Real.exp (G.η * L)) :=
      (G.hH_bound τ L hL u hu v hv).trans <|
        mul_le_mul_of_nonneg_left hP_quad (by have := G.hM_aux; positivity)
    have hmaj := marked_handle_integrand_le (C := G.C₁) (τ_star := G.τ_star) (η := G.η) hKeff G.hM_aux hL0
    unfold markedHandleIntegrand
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by unfold nuTop; norm_num), Real.norm_of_nonneg hL0]
    calc nuTop * L * ‖G.H_int G.σ L _ _‖
        ≤ nuTop * (L * (G.M_aux * (2 * Real.sinh (L / 2)) * Real.exp (-G.C₁ * L ^ 2 / (4 * G.τ_star))) *
            (Keff * (1 + L) ^ 2 * Real.exp (G.η * L))) := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH_le hL0) (by unfold nuTop; norm_num)
      _ ≤ nuTop * ((Keff * G.M_aux) *
            ((1 + L) ^ 3 * Real.exp (-(markedGaussianRate G.C₁ G.τ_star) * L ^ 2 + markedLinearPrice G.η * L))) :=
          mul_le_mul_of_nonneg_left hmaj (by unfold nuTop; norm_num)
      _ = _ := by ring
  have hdc := doubleCap_handle_exhaustion_tendsto hM₁ ha₁ hd₁
    (geomTimeZ G τ) (G.β : ℂ) (G.a₁ : ℂ) (G.a₂ : ℂ) (markedHandleIntegrand G) G.F₂
    hmeas hcont (G.hF₂_cont τ) hbd
  refine ⟨fun u hu v hv => ?_, hdc.1, hdc.2⟩
  exact (handle_integral_exhaustion_tendsto hM₁ ha₁ hd₁
    (hmeas (u, v) ⟨hu, hv⟩) (fun L hL => hbd L hL u hu v hv)).2.2

private lemma annularCFZ_meas_and_ae_cont (G : IndependentDiracGeometricSource SpinSection) (τ : Bool) :
    (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      AEStronglyMeasurable (fun b : ℝ =>
        annularCFZIntegrand G b
          (2 * (G.a₁ : ℂ) + capAlpha (geomTimeZ G τ) (G.β : ℂ) q.1 q.2)
          (2 * (G.a₁ : ℂ) + capAlphaPrime (geomTimeZ G τ) (G.β : ℂ) q.1 q.2))
        (volume.restrict (Ioi G.b₀))) ∧
    (∀ᵐ b ∂(volume.restrict (Ioi G.b₀)),
      ContinuousOn (fun q : ℝ × ℝ =>
        annularCFZIntegrand G b
          (2 * (G.a₁ : ℂ) + capAlpha (geomTimeZ G τ) (G.β : ℂ) q.1 q.2)
          (2 * (G.a₁ : ℂ) + capAlphaPrime (geomTimeZ G τ) (G.β : ℂ) q.1 q.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
  have hcont_fz : ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
      annularCFZIntegrand G p.1
        (2 * (G.a₁ : ℂ) + capAlpha (geomTimeZ G τ) (G.β : ℂ) p.2.1 p.2.2)
        (2 * (G.a₁ : ℂ) + capAlphaPrime (geomTimeZ G τ) (G.β : ℂ) p.2.1 p.2.2))
      (Ici G.b₀ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
    unfold annularCFZIntegrand jtTrumpet
    have h1 : Continuous (fun p : ℝ × (ℝ × ℝ) => ((p.1 * (Real.sqrt (G.C₁ / (2 * Real.pi * G.β)) *
        Real.exp (-G.C₁ * p.1 ^ 2 / (2 * G.β))) : ℝ) : ℂ)) := by fun_prop
    have h2 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => G.Z_dirac p.1)
        (Ici G.b₀ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
      G.hZ_dirac_cont.comp continuousOn_fst fun p hp => hp.1
    exact (h1.continuousOn.mul h2).mul (G.hM_geo_cont τ)
  refine ⟨fun q hq => ?_, ?_⟩
  · exact (hcont_fz.comp (continuousOn_id.prodMk (continuousOn_const : ContinuousOn (fun _ : ℝ => q) (Ioi G.b₀)))
      fun b (hb : G.b₀ < b) => ⟨le_of_lt hb, hq⟩).aestronglyMeasurable measurableSet_Ioi
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr <| Eventually.of_forall fun b (hb : G.b₀ < b) =>
      hcont_fz.comp ((continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => b) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)).prodMk continuousOn_id)
        fun q hq => ⟨le_of_lt hb, hq⟩

/-- **Full Reflecting NS Annular Covariance Well-Definedness & Continuity on `[0, 1]²`:**
proves integrability of `annularCZZIntegrand`, continuity of `C_FZ_full * F₂` on `[0, 1]²`,
and convergence of finite-`R` annular truncations to `C_ZZ_full` and `C_AZ_full`. -/
theorem annular_covariance_well_defined (G : IndependentDiracGeometricSource SpinSection) :
    IntegrableOn (annularCZZIntegrand G) (Ioi G.b₀) volume ∧
    Tendsto (fun R : ℝ => ∫ b in G.b₀..R, annularCZZIntegrand G b) atTop (𝓝 (C_ZZ_full G)) ∧
    (∀ τ : Bool, ContinuousOn (fun q : ℝ × ℝ =>
      C_FZ_full G (2 * (G.a₁ : ℂ) + capAlpha (geomTimeZ G τ) (G.β : ℂ) q.1 q.2)
        (2 * (G.a₁ : ℂ) + capAlphaPrime (geomTimeZ G τ) (G.β : ℂ) q.1 q.2) *
      G.F₂ (2 * (G.a₂ : ℂ) + capAlpha (geomTimeZ G τ) (G.β : ℂ) q.1 q.2)
        (2 * (G.a₂ : ℂ) + capAlphaPrime (geomTimeZ G τ) (G.β : ℂ) q.1 q.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
  have hβm : 0 < G.β_max := lt_of_lt_of_le G.hβ G.hβ_le
  have ha₀ : 0 < unmarkedGaussianRate G.C₁ G.β_max := by unfold unmarkedGaussianRate; have := G.hC₁; positivity
  -- 1. C_ZZ integrability and exhaustion (with rate a₀ = C₁/(2 β_max), price η_ann).
  have hCZZ_res : IntegrableOn (annularCZZIntegrand G) (Ioi G.b₀) volume ∧
      Tendsto (fun R : ℝ => ∫ b in G.b₀..R, annularCZZIntegrand G b) atTop (𝓝 (C_ZZ_full G)) := by
    have hM_zz : 0 ≤ G.K_ann * (G.C₁ / (2 * Real.pi * G.β)) := by
      have := G.hK_ann; have := G.hC₁; have := G.hβ; have := Real.pi_pos; positivity
    have hcont_zz : ContinuousOn (annularCZZIntegrand G) (Ioi G.b₀) := by
      unfold annularCZZIntegrand jtTrumpet
      have h1 : Continuous (fun b : ℝ => ((b * (Real.sqrt (G.C₁ / (2 * Real.pi * G.β)) *
          Real.exp (-G.C₁ * b ^ 2 / (2 * G.β))) ^ 2 : ℝ) : ℂ)) := by fun_prop
      exact h1.continuousOn.mul (G.hZ_dirac_cont.mono Ioi_subset_Ici_self)
    have hbd_zz : ∀ b ∈ Ioi G.b₀, ‖annularCZZIntegrand G b‖ ≤
        (G.K_ann * (G.C₁ / (2 * Real.pi * G.β))) *
          ((1 + b) ^ 3 * Real.exp (-(unmarkedGaussianRate G.C₁ G.β_max) * b ^ 2 + G.η_ann * b)) := by
      intro b (hb : G.b₀ < b)
      have hb0 : 0 ≤ b := le_of_lt (lt_trans G.hb₀ hb)
      have hT_nn : 0 ≤ jtTrumpet G.C₁ G.β b := by unfold jtTrumpet; positivity
      have hT_le_sq : jtTrumpet G.C₁ G.β b ≤ Real.sqrt (G.C₁ / (2 * Real.pi * G.β)) := by
        unfold jtTrumpet
        have hexp : Real.exp (-G.C₁ * b ^ 2 / (2 * G.β)) ≤ 1 := by
          rw [Real.exp_le_one_iff, show -G.C₁ * b ^ 2 / (2 * G.β) = -(G.C₁ * b ^ 2 / (2 * G.β)) by ring]
          have : 0 ≤ G.C₁ * b ^ 2 / (2 * G.β) := by have := G.hC₁; have := G.hβ; positivity
          linarith
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)
      have hsq_eq : Real.sqrt (G.C₁ / (2 * Real.pi * G.β)) * Real.sqrt (G.C₁ / (2 * Real.pi * G.β)) =
          G.C₁ / (2 * Real.pi * G.β) :=
        Real.mul_self_sqrt (by have := G.hC₁; have := G.hβ; have := Real.pi_pos; positivity)
      have hmaj := unmarked_handle_integrand_le G.hC₁ G.hβ G.hβ_le G.hK_ann hb0 (η := G.η_ann)
      unfold annularCZZIntegrand
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hb0 (sq_nonneg _))]
      calc b * jtTrumpet G.C₁ G.β b ^ 2 * ‖G.Z_dirac b‖
          = jtTrumpet G.C₁ G.β b * (b * jtTrumpet G.C₁ G.β b * ‖G.Z_dirac b‖) := by ring
        _ ≤ Real.sqrt (G.C₁ / (2 * Real.pi * G.β)) *
              (b * jtTrumpet G.C₁ G.β b * (G.K_ann * (1 + b) ^ 2 * Real.exp (G.η_ann * b))) :=
            mul_le_mul hT_le_sq (mul_le_mul_of_nonneg_left (G.hZ_dirac_bound b hb) (mul_nonneg hb0 hT_nn))
              (by positivity) (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (G.C₁ / (2 * Real.pi * G.β)) *
              ((G.K_ann * Real.sqrt (G.C₁ / (2 * Real.pi * G.β))) *
                ((1 + b) ^ 3 * Real.exp (-(unmarkedGaussianRate G.C₁ G.β_max) * b ^ 2 + G.η_ann * b))) :=
            mul_le_mul_of_nonneg_left hmaj (Real.sqrt_nonneg _)
        _ = (G.K_ann * (Real.sqrt (G.C₁ / (2 * Real.pi * G.β)) * Real.sqrt (G.C₁ / (2 * Real.pi * G.β)))) *
              ((1 + b) ^ 3 * Real.exp (-(unmarkedGaussianRate G.C₁ G.β_max) * b ^ 2 + G.η_ann * b)) := by ring
        _ = _ := by rw [hsq_eq]
    have hr := handle_integral_exhaustion_tendsto hM_zz ha₀ G.hη_ann
      (hcont_zz.aestronglyMeasurable measurableSet_Ioi) hbd_zz
    exact ⟨hr.1, hr.2.2⟩
  -- 2. C_FZ continuity on [0, 1]² via doubleCap_handle_exhaustion_tendsto (rate a_ann = C₁/(4 τ_ann), price η_ann + 1/2).
  refine ⟨hCZZ_res.1, hCZZ_res.2, fun τ => ?_⟩
  have ha_ann : 0 < markedGaussianRate G.C₁ G.τ_ann := by
    unfold markedGaussianRate; have := G.hC₁; have := G.hτ_ann; positivity
  have hd_ann : 0 ≤ markedLinearPrice G.η_ann := by unfold markedLinearPrice; linarith [G.hη_ann]
  have hM_fz : 0 ≤ Real.sqrt (G.C₁ / (2 * Real.pi * G.β)) * (G.K_ann * G.M_ann) := by
    have := G.hK_ann; have := G.hM_ann; positivity
  have ⟨hmeas_fz, hae_cont_fz⟩ := annularCFZ_meas_and_ae_cont G τ
  have hbd_fz : ∀ b ∈ Ioi G.b₀, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ‖annularCFZIntegrand G b
        (2 * (G.a₁ : ℂ) + capAlpha (geomTimeZ G τ) (G.β : ℂ) u v)
        (2 * (G.a₁ : ℂ) + capAlphaPrime (geomTimeZ G τ) (G.β : ℂ) u v)‖ ≤
      (Real.sqrt (G.C₁ / (2 * Real.pi * G.β)) * (G.K_ann * G.M_ann)) *
        ((1 + b) ^ 3 * Real.exp (-(markedGaussianRate G.C₁ G.τ_ann) * b ^ 2 + markedLinearPrice G.η_ann * b)) := by
    intro b (hb : G.b₀ < b) u hu v hv
    have hb0 : 0 ≤ b := le_of_lt (lt_trans G.hb₀ hb)
    have hT_nn : 0 ≤ jtTrumpet G.C₁ G.β b := by unfold jtTrumpet; positivity
    have hT_le : jtTrumpet G.C₁ G.β b ≤ Real.sqrt (G.C₁ / (2 * Real.pi * G.β)) := by
      unfold jtTrumpet
      have hexp : Real.exp (-G.C₁ * b ^ 2 / (2 * G.β)) ≤ 1 := by
        rw [Real.exp_le_one_iff, show -G.C₁ * b ^ 2 / (2 * G.β) = -(G.C₁ * b ^ 2 / (2 * G.β)) by ring]
        have : 0 ≤ G.C₁ * b ^ 2 / (2 * G.β) := by have := G.hC₁; have := G.hβ; positivity
        linarith
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)
    have hmaj := marked_handle_integrand_le (C := G.C₁) (τ_star := G.τ_ann) (η := G.η_ann) G.hK_ann G.hM_ann hb0
    unfold annularCFZIntegrand
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hb0 hT_nn)]
    calc b * jtTrumpet G.C₁ G.β b * ‖G.Z_dirac b‖ * ‖G.M_geo b _ _‖
        = jtTrumpet G.C₁ G.β b * (b * ‖G.M_geo b _ _‖ * ‖G.Z_dirac b‖) := by ring
      _ ≤ Real.sqrt (G.C₁ / (2 * Real.pi * G.β)) *
            (b * (G.M_ann * (2 * Real.sinh (b / 2)) * Real.exp (-G.C₁ * b ^ 2 / (4 * G.τ_ann))) *
              (G.K_ann * (1 + b) ^ 2 * Real.exp (G.η_ann * b))) := by
          refine mul_le_mul hT_le ?_ (by positivity) (Real.sqrt_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (G.hM_geo_bound τ b hb u hu v hv) hb0)
            (G.hZ_dirac_bound b hb) (norm_nonneg _)
            (by have := G.hM_ann; have : 0 ≤ Real.sinh (b / 2) := by
                  rw [Real.sinh_eq]; have := Real.exp_le_exp.mpr (show -(b / 2) ≤ b / 2 by linarith); linarith
                positivity)
      _ ≤ Real.sqrt (G.C₁ / (2 * Real.pi * G.β)) *
            ((G.K_ann * G.M_ann) *
              ((1 + b) ^ 3 * Real.exp (-(markedGaussianRate G.C₁ G.τ_ann) * b ^ 2 + markedLinearPrice G.η_ann * b))) :=
          mul_le_mul_of_nonneg_left hmaj (Real.sqrt_nonneg _)
      _ = _ := by ring
  exact (doubleCap_handle_exhaustion_tendsto hM_fz ha_ann hd_ann
    (geomTimeZ G τ) (G.β : ℂ) (G.a₁ : ℂ) (G.a₂ : ℂ) (annularCFZIntegrand G) G.F₂
    hmeas_fz hae_cont_fz (G.hF₂_cont τ) hbd_fz).1

/-- **Independent Factor-One Gravitational Receiving Return (Full `b₀`-Regulated Domain):**
proves (1) unmarked and marked handle exhaustions `g_Z^R → g_Z`, `g_{A_τ}^R → g_{A_τ}`,
(2) pointwise convergence `J_grav^R → J_grav` on `[0, 1]²` at both times,
(3) full-domain convergence `B_grav,2^R → B_grav,2`,
(4) exact double-cap `J_grav` identity with holomorphic prefactor `z (β - z)`, and
(5) real-time prefactor agreement `z_τ (β - z_τ) = ‖z_τ‖²`. -/
theorem independent_dirac_receiving_return (G : IndependentDiracGeometricSource SpinSection) :
    Tendsto (gZ_R G) atTop (𝓝 (gZ_full G)) ∧
    (∀ τ : Bool, Tendsto (gA_R G τ) atTop (𝓝 (gA_full G τ))) ∧
    (∀ τ : Bool, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      Tendsto (fun R : ℝ => J_grav_R G R
          (2 * (G.a₁ : ℂ) + capAlpha (geomTimeZ G τ) (G.β : ℂ) u v)
          (2 * (G.a₁ : ℂ) + capAlphaPrime (geomTimeZ G τ) (G.β : ℂ) u v))
        atTop
        (𝓝 (J_grav_full G
          (2 * (G.a₁ : ℂ) + capAlpha (geomTimeZ G τ) (G.β : ℂ) u v)
          (2 * (G.a₁ : ℂ) + capAlphaPrime (geomTimeZ G τ) (G.β : ℂ) u v)))) ∧
    Tendsto (B_grav2_R G) atTop (𝓝 (B_grav2_full G)) ∧
    B_grav2_full G =
      -(4 * (G.N : ℂ) / G.Z₂) *
        (doubleCapIntegral (geomTimeZ G false) (G.β : ℂ) (G.a₁ : ℂ) (G.a₂ : ℂ) (J_grav_full G) G.F₂ +
         doubleCapIntegral (geomTimeZ G true) (G.β : ℂ) (G.a₁ : ℂ) (G.a₂ : ℂ) (J_grav_full G) G.F₂) ∧
    (∀ τ : Bool, doubleCapPrefactor (geomTimeZ G τ) (G.β : ℂ) = ((‖geomTimeZ G τ‖ ^ 2 : ℝ) : ℂ)) := by
  have hgZ := (unmarked_handle_exhaustion G).2.2
  have hmF := marked_handle_exhaustion G false
  have hmT := marked_handle_exhaustion G true
  have hann := annular_covariance_well_defined G
  have hgA : ∀ τ : Bool, Tendsto (gA_R G τ) atTop (𝓝 (gA_full G τ)) := fun τ => by
    cases τ; exact hmF.2.2; exact hmT.2.2
  have hJ : ∀ τ : Bool, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      Tendsto (fun R : ℝ => J_grav_R G R
          (2 * (G.a₁ : ℂ) + capAlpha (geomTimeZ G τ) (G.β : ℂ) u v)
          (2 * (G.a₁ : ℂ) + capAlphaPrime (geomTimeZ G τ) (G.β : ℂ) u v))
        atTop
        (𝓝 (J_grav_full G
          (2 * (G.a₁ : ℂ) + capAlpha (geomTimeZ G τ) (G.β : ℂ) u v)
          (2 * (G.a₁ : ℂ) + capAlphaPrime (geomTimeZ G τ) (G.β : ℂ) u v))) := fun τ u hu v hv => by
    unfold J_grav_R J_grav_full gravReceivingJ
    refine ownReceivingQuotient_exhaustion_tendsto _ _ _ _ _ _ _ _ ?_ hgZ
    cases τ
    · exact hmF.1 u hu v hv
    · exact hmT.1 u hu v hv
  have hB : Tendsto (B_grav2_R G) atTop (𝓝 (B_grav2_full G)) := by
    unfold B_grav2_R B_grav2_full factorOneGravReceivingB2
    refine (tendsto_const_nhds (x := -(4 * (G.N : ℂ) / G.Z₂))).mul ?_
    exact (ownReceivingQuotient_exhaustion_tendsto _ _ _ _ _ _ _ _ hmF.2.2 hgZ).add
      (ownReceivingQuotient_exhaustion_tendsto _ _ _ _ _ _ _ _ hmT.2.2 hgZ)
  have hDC : B_grav2_full G =
      -(4 * (G.N : ℂ) / G.Z₂) *
        (doubleCapIntegral (geomTimeZ G false) (G.β : ℂ) (G.a₁ : ℂ) (G.a₂ : ℂ) (J_grav_full G) G.F₂ +
         doubleCapIntegral (geomTimeZ G true) (G.β : ℂ) (G.a₁ : ℂ) (G.a₂ : ℂ) (J_grav_full G) G.F₂) := by
    unfold B_grav2_full diskA_tau gA_full C_AZ_full J_grav_full
    exact factorOneGravReceivingB2_eq_doubleCap G.N (geomTimeZ G false) (geomTimeZ G true)
      (G.β : ℂ) (G.a₁ : ℂ) (G.a₂ : ℂ) G.Z₂ G.F₀ (gF_full G) (fun S T _ => C_FZ_full G S T)
      (fun _ => G.Z₁) (fun _ => gZ_full G) (fun _ _ => C_ZZ_full G) G.F₂
      ((G.hF₀_cont false).mul (G.hF₂_cont false)) hmF.2.1 (hann.2.2 false)
      ((G.hF₀_cont true).mul (G.hF₂_cont true)) hmT.2.1 (hann.2.2 true)
  have hpref : ∀ τ : Bool, doubleCapPrefactor (geomTimeZ G τ) (G.β : ℂ) = ((‖geomTimeZ G τ‖ ^ 2 : ℝ) : ℂ) := fun τ => by
    unfold geomTimeZ realTimeZ
    exact (doubleCapPrefactor_realTime G.β (if τ then G.t₂ else G.t₁)).1
  exact ⟨hgZ, hgA, hJ, hB, hDC, hpref⟩

end FullDomainReceivingReturn

/-! ### Section 4: Two-Factor Independent Exchange Assembly & Master Return -/

section TwoFactorAndMasterReturn

variable {Spin₁ Spin₂ : Type*}

/-- Exact factor-exchange witness pairing factor 1 (`G₁`) with its exchanged factor 2 (`G₂`)
on identical shared `(N, β, t₁, t₂)` and swapped couplings, collars, partitions, and disk kernels. -/
structure ExchangedFactorPair
    (G₁ : IndependentDiracGeometricSource Spin₁)
    (G₂ : IndependentDiracGeometricSource Spin₂) : Prop where
  hN : G₂.N = G₁.N
  hβ : G₂.β = G₁.β
  ht₁ : G₂.t₁ = G₁.t₁
  ht₂ : G₂.t₂ = G₁.t₂
  hC₁ : G₂.C₁ = G₁.C₂
  hC₂ : G₂.C₂ = G₁.C₁
  ha₁ : G₂.a₁ = G₁.a₂
  ha₂ : G₂.a₂ = G₁.a₁
  hZ₁ : G₂.Z₁ = G₁.Z₂
  hZ₂ : G₂.Z₂ = G₁.Z₁
  hF₀ : G₂.F₀ = G₁.F₂
  hF₂ : G₂.F₂ = G₁.F₀

/-- Under exact factor exchange `(a₁, a₂, F₀, F₂) ↔ (a₂, a₁, F₂, F₀)`, the disk double-cap
amplitude `A_τ` is invariant (`diskA_tau G₂ τ = diskA_tau G₁ τ`). -/
theorem diskA_tau_exchanged_eq
    {G₁ : IndependentDiracGeometricSource Spin₁}
    {G₂ : IndependentDiracGeometricSource Spin₂}
    (hex : ExchangedFactorPair G₁ G₂) (τ : Bool) :
    diskA_tau G₂ τ = diskA_tau G₁ τ := by
  unfold diskA_tau geomTimeZ realTimeZ doubleCapIntegral
  rw [hex.hβ, hex.ht₁, hex.ht₂, hex.ha₁, hex.ha₂, hex.hF₀, hex.hF₂]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun v _ => mul_comm _ _

/-- Finite-`R` two-factor independent exchange receiving coefficient `B₁^R + r² B₂^R`
(squared relative common-`κ` scale `r²`, zero mixed mean at `O(κ⁻²)`). -/
def twoFactorGravReceivingB2_R
    (G₁ : IndependentDiracGeometricSource Spin₁)
    (G₂ : IndependentDiracGeometricSource Spin₂) (r R : ℝ) : ℂ :=
  B_grav2_R G₁ R + ((r ^ 2 : ℝ) : ℂ) * B_grav2_R G₂ R

/-- Full-`b₀`-domain two-factor independent exchange receiving coefficient `B₁ + r² B₂`. -/
def twoFactorGravReceivingB2_full
    (G₁ : IndependentDiracGeometricSource Spin₁)
    (G₂ : IndependentDiracGeometricSource Spin₂) (r : ℝ) : ℂ :=
  B_grav2_full G₁ + ((r ^ 2 : ℝ) : ℂ) * B_grav2_full G₂

/-- **Two-Factor Independent Exchange Assembly:**
assembles factor 1 and exchanged factor 2 (`ExchangedFactorPair G₁ G₂`) with relative common-`κ`
scale `r > 0` (justified at formal-mean level by `formal_mean_two_factor_quotient_tendsto`),
proving (i) `diskA_tau` exchange invariance, (ii) `0 < r²`, (iii) full-`b₀`-domain convergence
`B₁^R + r² B₂^R → B₁ + r² B₂`, and (iv) the exact exchanged double-cap representation written
directly in terms of `G₁`'s swapped parameters `(G₁.N, G₁.β, G₁.t₁, G₁.t₂, G₁.Z₁, G₁.a₂, G₁.a₁, G₁.F₀)`. -/
theorem two_factor_independent_receiving_assembly
    (G₁ : IndependentDiracGeometricSource Spin₁)
    (G₂ : IndependentDiracGeometricSource Spin₂)
    (hex : ExchangedFactorPair G₁ G₂)
    (r : ℝ) (hr : 0 < r) :
    (∀ τ : Bool, diskA_tau G₂ τ = diskA_tau G₁ τ) ∧
    0 < r ^ 2 ∧
    Tendsto (twoFactorGravReceivingB2_R G₁ G₂ r) atTop (𝓝 (twoFactorGravReceivingB2_full G₁ G₂ r)) ∧
    twoFactorGravReceivingB2_full G₁ G₂ r =
      -(4 * (G₁.N : ℂ) / G₁.Z₂) *
        (doubleCapIntegral (geomTimeZ G₁ false) (G₁.β : ℂ) (G₁.a₁ : ℂ) (G₁.a₂ : ℂ) (J_grav_full G₁) G₁.F₂ +
         doubleCapIntegral (geomTimeZ G₁ true) (G₁.β : ℂ) (G₁.a₁ : ℂ) (G₁.a₂ : ℂ) (J_grav_full G₁) G₁.F₂) +
      ((r ^ 2 : ℝ) : ℂ) * (-(4 * (G₁.N : ℂ) / G₁.Z₁) *
        (doubleCapIntegral (geomTimeZ G₁ false) (G₁.β : ℂ) (G₁.a₂ : ℂ) (G₁.a₁ : ℂ) (J_grav_full G₂) G₁.F₀ +
         doubleCapIntegral (geomTimeZ G₁ true) (G₁.β : ℂ) (G₁.a₂ : ℂ) (G₁.a₁ : ℂ) (J_grav_full G₂) G₁.F₀)) := by
  have h1 := independent_dirac_receiving_return G₁
  have h2 := independent_dirac_receiving_return G₂
  have htz : ∀ τ : Bool, geomTimeZ G₂ τ = geomTimeZ G₁ τ := fun τ => by
    unfold geomTimeZ realTimeZ; rw [hex.hβ, hex.ht₁, hex.ht₂]
  refine ⟨diskA_tau_exchanged_eq hex, sq_pos_of_pos hr, ?_, ?_⟩
  · unfold twoFactorGravReceivingB2_R twoFactorGravReceivingB2_full
    exact h1.2.2.2.1.add ((tendsto_const_nhds (x := ((r ^ 2 : ℝ) : ℂ))).mul h2.2.2.2.1)
  · unfold twoFactorGravReceivingB2_full
    rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hex.hN, hex.hZ₂, hex.hβ, hex.ha₁, hex.ha₂, hex.hF₂,
      htz false, htz true]

/-- **Individual Factor Disk-Overlap Derivation of `A_τ`:**
derives `((firstCapSectorNormSq S τ : ℝ) : ℂ) = diskA_tau G₁ τ` directly from the individual
factor-1 and factor-2 heated-word disk-overlap identifications `hw₁_disk` and `hw₂_disk` via
`firstCapDirection_inner_eq` and `doubleCapPrefactor_realTime` (blocking reciprocal rescaling). -/
theorem firstCapSectorNormSq_eq_diskA_tau
    {H₁ H₂ H₁₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₁₂] [InnerProductSpace ℂ H₁₂] [CompleteSpace H₁₂]
    (S : FirstCapDiracSource H₁ H₂ H₁₂)
    (G₁ : IndependentDiracGeometricSource Spin₁)
    (hβ₁ : G₁.β = S.β) (ht₁₁ : G₁.t₁ = S.t₁) (ht₂₁ : G₁.t₂ = S.t₂)
    (hw₁_disk : ∀ (τ : Bool) (u v : ℝ), u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      ⟪S.w₁ τ (false, ⟨0, S.hN⟩) v, S.w₁ τ (false, ⟨0, S.hN⟩) u⟫_ℂ =
        G₁.F₀ (2 * (G₁.a₁ : ℂ) + capAlpha (geomTimeZ G₁ τ) (G₁.β : ℂ) u v)
          (2 * (G₁.a₁ : ℂ) + capAlphaPrime (geomTimeZ G₁ τ) (G₁.β : ℂ) u v))
    (hw₂_disk : ∀ (τ : Bool) (u v : ℝ), u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      ⟪S.w₂ τ (false, ⟨0, S.hN⟩) v, S.w₂ τ (false, ⟨0, S.hN⟩) u⟫_ℂ =
        G₁.F₂ (2 * (G₁.a₂ : ℂ) + capAlpha (geomTimeZ G₁ τ) (G₁.β : ℂ) u v)
          (2 * (G₁.a₂ : ℂ) + capAlphaPrime (geomTimeZ G₁ τ) (G₁.β : ℂ) u v))
    (τ : Bool) :
    ((firstCapSectorNormSq S τ : ℝ) : ℂ) = diskA_tau G₁ τ := by
  have hnorm : ((firstCapSectorNormSq S τ : ℝ) : ℂ) =
      ⟪firstCapDirection S τ (false, ⟨0, S.hN⟩), firstCapDirection S τ (false, ⟨0, S.hN⟩)⟫_ℂ := by
    unfold firstCapSectorNormSq; simp [inner_self_eq_norm_sq_to_K]
  rw [hnorm, firstCapDirection_inner_eq]
  unfold diskA_tau doubleCapIntegral
  have hz_eq : geomTimeZ G₁ τ = Complex.ofReal (S.β / 2) + Complex.I * ((if τ then S.t₂ else S.t₁) : ℂ) := by
    unfold geomTimeZ realTimeZ; rw [hβ₁, ht₁₁, ht₂₁]; cases τ <;> rfl
  have hpref : (-(Complex.ofReal (S.β / 2) + Complex.I * ((if τ then S.t₂ else S.t₁) : ℂ))) *
      star (-(Complex.ofReal (S.β / 2) + Complex.I * ((if τ then S.t₂ else S.t₁) : ℂ))) =
      doubleCapPrefactor (geomTimeZ G₁ τ) (G₁.β : ℂ) := by
    have hstar : (-(geomTimeZ G₁ τ)) * star (-(geomTimeZ G₁ τ)) = ((‖geomTimeZ G₁ τ‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_neg, neg_mul_neg, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [← hz_eq, hstar]
    unfold geomTimeZ realTimeZ; rw [hβ₁, ht₁₁, ht₂₁]
    exact (doubleCapPrefactor_realTime S.β (if τ then S.t₂ else S.t₁)).1.symm
  rw [hpref]
  congr 1
  refine intervalIntegral.integral_congr fun u hu => intervalIntegral.integral_congr fun v hv => ?_
  have hu' : u ∈ Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hu
  have hv' : v ∈ Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hv
  rw [hw₁_disk τ u v hu' hv', hw₂_disk τ u v hu' hv']

/-- **Master Independent Dirac Receiving Return (Common Physical Dataset):**
joins on one shared dataset `(C₁, C₂, N, β, a₁, a₂, b₀, t₁, t₂)` with individual factor disk-overlap
identifications `(hw₁_disk, hw₂_disk)` and exact factor-exchange witness `hex`:
1. The interacting first-cap quadratic `F₂₂` reduction `[λ²] F₂₂ = -(4N/(Z₁ Z₂)) (A_{t₁} + A_{t₂})`
   with exact interacting `Z₁₂(λ)`, earned local orthogonalities, and earned `2N` factor;
2. Derived identification of `A_τ` (`firstCapSectorNormSq S τ = diskA_tau G₁ τ = diskA_tau G₂ τ`)
   and the disk-normalized first-cap coefficient from individual factor word overlaps;
3. Full-`b₀`-domain convergence and exact double-cap `J_grav` identity for factor-one `B_grav,2`;
4. Full-`b₀`-domain convergence and exchanged double-cap identity for `B₁ + r² B₂`. -/
theorem dirac_independent_receiving_master_return
    {H₁ H₂ H₁₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₁₂] [InnerProductSpace ℂ H₁₂] [CompleteSpace H₁₂]
    (S : FirstCapDiracSource H₁ H₂ H₁₂)
    (G₁ : IndependentDiracGeometricSource Spin₁)
    (G₂ : IndependentDiracGeometricSource Spin₂)
    (hex : ExchangedFactorPair G₁ G₂)
    (r : ℝ) (hr : 0 < r)
    (hN₁ : G₁.N = S.N) (hβ₁ : G₁.β = S.β)
    (ht₁₁ : G₁.t₁ = S.t₁) (ht₂₁ : G₁.t₂ = S.t₂)
    (hZ₁₁ : G₁.Z₁ = (S.Z₁ : ℂ)) (hZ₂₁ : G₁.Z₂ = (S.Z₂ : ℂ))
    (hw₁_disk : ∀ (τ : Bool) (u v : ℝ), u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      ⟪S.w₁ τ (false, ⟨0, S.hN⟩) v, S.w₁ τ (false, ⟨0, S.hN⟩) u⟫_ℂ =
        G₁.F₀ (2 * (G₁.a₁ : ℂ) + capAlpha (geomTimeZ G₁ τ) (G₁.β : ℂ) u v)
          (2 * (G₁.a₁ : ℂ) + capAlphaPrime (geomTimeZ G₁ τ) (G₁.β : ℂ) u v))
    (hw₂_disk : ∀ (τ : Bool) (u v : ℝ), u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      ⟪S.w₂ τ (false, ⟨0, S.hN⟩) v, S.w₂ τ (false, ⟨0, S.hN⟩) u⟫_ℂ =
        G₁.F₂ (2 * (G₁.a₂ : ℂ) + capAlpha (geomTimeZ G₁ τ) (G₁.β : ℂ) u v)
          (2 * (G₁.a₂ : ℂ) + capAlphaPrime (geomTimeZ G₁ τ) (G₁.β : ℂ) u v)) :
    Tendsto (fun lam : ℝ => (interactingF22 S lam - 1) / lam ^ 2)
      (𝓝[≠] 0)
      (𝓝 (-(4 * (S.N : ℝ) / (S.Z₁ * S.Z₂)) * (firstCapSectorNormSq S false + firstCapSectorNormSq S true))) ∧
    (∀ τ : Bool, ((firstCapSectorNormSq S τ : ℝ) : ℂ) = diskA_tau G₁ τ ∧ diskA_tau G₂ τ = diskA_tau G₁ τ) ∧
    (((-(4 * (S.N : ℝ) / (S.Z₁ * S.Z₂)) * (firstCapSectorNormSq S false + firstCapSectorNormSq S true) : ℝ) : ℂ) =
      -(4 * (G₁.N : ℂ) / (G₁.Z₁ * G₁.Z₂)) * (diskA_tau G₁ false + diskA_tau G₁ true)) ∧
    Tendsto (B_grav2_R G₁) atTop (𝓝 (B_grav2_full G₁)) ∧
    B_grav2_full G₁ =
      -(4 * (G₁.N : ℂ) / G₁.Z₂) *
        (doubleCapIntegral (geomTimeZ G₁ false) (G₁.β : ℂ) (G₁.a₁ : ℂ) (G₁.a₂ : ℂ) (J_grav_full G₁) G₁.F₂ +
         doubleCapIntegral (geomTimeZ G₁ true) (G₁.β : ℂ) (G₁.a₁ : ℂ) (G₁.a₂ : ℂ) (J_grav_full G₁) G₁.F₂) ∧
    Tendsto (twoFactorGravReceivingB2_R G₁ G₂ r) atTop (𝓝 (twoFactorGravReceivingB2_full G₁ G₂ r)) := by
  have hfc := first_cap_f22_lambda2_return S
  have hA := fun τ => firstCapSectorNormSq_eq_diskA_tau S G₁ hβ₁ ht₁₁ ht₂₁ hw₁_disk hw₂_disk τ
  have h1 := independent_dirac_receiving_return G₁
  have h2 := two_factor_independent_receiving_assembly G₁ G₂ hex r hr
  refine ⟨hfc.2.2, fun τ => ⟨hA τ, h2.1 τ⟩, ?_, h1.2.2.2.1, h1.2.2.2.2.1, h2.2.2.1⟩
  push_cast
  rw [hN₁, hZ₁₁, hZ₂₁, hA false, hA true]

end TwoFactorAndMasterReturn

end SixBirdsBH.Replica.Gravitational.ReplicaDirac
