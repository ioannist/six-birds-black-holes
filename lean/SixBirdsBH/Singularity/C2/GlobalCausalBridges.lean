import SixBirdsBH.Singularity.C2.SchwarzschildSource
import SixBirdsBH.Singularity.C2.SchwarzschildHorizonReturn
import SixBirdsBH.Singularity.C2.FullKerrCapacity
import SixBirdsBH.Singularity.C2.KerrFutureInfinity
import SixBirdsQGGR.Continuum.KerrRingCurvature
import SixBirdsQGGR.Continuum.KerrAttachedFutureCone
import SixBirdsQGGR.Continuum.KerrAllChartLocalConnection
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Causal, Isometric, Curvature, and Copy-Confinement Bridges for Stationary Spacetimes

This module mechanizes the project-specific mathematical bridges for stationary Schwarzschild
and subextremal rotating Kerr spacetimes (`0 < |a| < M`) directly on the existing global
carriers `C2GlobalSphere.FullTarget` and `C2KerrCornerAttachment.Attached`.

## Scope and Honesty Boundary

### Part (i): Schwarzschild--Kruskal (`C2GlobalSphere.FullTarget`)
- **Proved unconditionally:**
  1. Explicit global real-analytic diffeomorphism `kruskalToSbierski` / `sbierskiToKruskal`
     between `C2GlobalSphere.FullTarget` (`U * V < 1` times `S²`) and Sbierski's Kruskal--Szekeres
     domain `SbierskiTarget` (`T² - X² < 1` times `S²`) with metric
     `(32 M³ / r) exp(-r / (2M)) (-dT² + dX²) + r² g_{S²}`.
  2. Exact equality of areal radii and Sbierski's implicit radial relation
     `(r / (2M) - 1) exp(r / (2M)) = X² - T²`, exact metric isometry using both the ambient
     Fréchet derivative and Mathlib's intrinsic manifold differential `mfderiv`, exact future
     time-orientation equivalence (`∂_T` vs `productOrientation`), complete horizon cross
     (`r = 2M ↔ T² = X²`), and full bifurcation sphere `{(0, 0)} × S²`.
  3. Strict omission by the sampled Eddington--Finkelstein window (`SchwarzschildSource.sourceDomain`)
     of the entire bifurcation sphere and all non-positive-`V` (`T + X ≤ 0`) horizon points,
     exact Killing normalization pullback, proof that `FullTarget` is path-connected and Hausdorff,
     and a concrete smooth open isometric embedding witness `ef_window_admits_proper_C0_isometric_extension`
     whose metric pullback uses the actual manifold differential `mfderiv` of `SchwarzschildSource.targetPoint`
     (verified from `SchwarzschildSource.actual_tangent`).
  4. Derivative-bound formalization of Sbierski's Definition 2.15 (`ProperC0IsometricExtension`),
     requiring a smooth open embedding `embed : X → Ambient` (`ContMDiff I_X ProductModel ∞ embed`)
     into a connected Hausdorff smooth 4-manifold `Ambient` (`IsManifold ProductModel ∞ Ambient`)
     satisfying an ambient `C⁰`-Lorentzian admissibility predicate `Admissible`, with the isometry
     equation bound directly to the actual manifold differential `mfderiv I_X ProductModel embed x`
     (ruling out pointwise fiber rescalings). Functorial pullback `transportExtensionToSbierski`
     transports this derivative-bound condition via the manifold chain rule (`mfderiv_comp_apply`),
     yielding non-vacuous conditional `C⁰`-inextendibility of `FullTarget` from Sbierski's published
     Theorem 4.9 stated explicitly on `SbierskiTarget`.
- **Explicit external dependency:** Sbierski's published `C⁰`-inextendibility theorem (2018,
  Theorem 4.9) is supplied strictly as an explicit hypothesis on `SbierskiTarget`, never proved
  internally or assumed as an axiom.

### Part (ii): Full Signed-Radius Kerr (`C2KerrCornerAttachment.Attached P`, `0 < |a| < M`)
- **Proved unconditionally:**
  1. Intrinsic polar coordinate `attachedCosTheta P : Attached P → ℝ` and intrinsic metric factor
     `attachedSigma P z = (attachedRadius P z)² + a² (attachedCosTheta P z)²` descended across
     every EF overlap and corner chart, with unconditional strict positivity `0 < attachedSigma P z`
     for EVERY `z : Attached P`. Exact algebraic two-invariant identity `K² + (*K)² = (48 M²)² / Σ⁶`
     for the explicit rational expressions `kerrKretschmann` and `kerrDualKretschmann` on all
     regular signed-radius points (including negative `r`, off-ring `r = 0`, and both poles),
     literal equatorial match with the mechanized 2-jet scalar `C2KerrRingCurvature.equatorialJetScalar`,
     nodal vanishing control (`K = 0` identically along `r = a z` into the ring, proving `K` alone
     cannot exclude the ring), uniform ring-avoidance floor `Σ ≥ (48 M² / B)^(1/3)` from bounded
     `K² + (*K)² ≤ B²`, and divergence `K² + (*K)² → +∞` as `Σ → 0⁺`.
  2. Exact Carter radial potential uniform speed bound `|r'| ≤ C_rad` combining far-radius
     (`|r| ≥ R₀`, using `Σ ≥ r²`) and near-radius (`|r| ≤ R₀`, using `Σ ≥ σ_min`), giving
     compact signed-radius confinement `|r(τ) - r(τ₀)| ≤ C_rad (τ - τ₀)` on finite intervals.
  3. Construction of the global continuous height function `attachedHeight P : Attached P → ℝ`
     descending across every EF exterior/middle/inner overlap and every outer/inner bifurcation
     corner, proving non-constancy, exact copy-index control `2k ≤ H ≤ 2k + 2`, exact chartwise
     `C / (r₊ - r₋)`-Lipschitz control including across quadrant switches at corner points,
     global Lipschitz bound `|H(γ(τ₁)) - H(γ(τ₀))| ≤ (C / d)(τ₁ - τ₀)` proved via the supremum
     of admissible times and chartwise extension, and finiteness of visited integer copies on any
     finite-parameter interval.
  4. Exact 4D Levi-Civita geodesic predicate `IsKerrGeodesic P γ τ₀ T` on `Attached P` using
     the all-chart Levi-Civita connection `C2KerrAllChartLocalConnection.correction` (covering
     every regular EF chart, bifurcation corner, and both poles without `sin θ` denominators),
     together with non-vacuity (`constant_curve_isKerrGeodesic`), automatic radial differentiability
     (`isKerrGeodesic_radius_differentiableAt`), and the conditional whole-carrier `C²`-inextendibility
     contradiction bridge evaluating intrinsic `(attachedKretschmann, attachedDualKretschmann,
     attachedSigma, attachedRadius, attachedHeight)` directly on `γ τ`, with the confined-endpoint
     hypothesis restricted strictly to genuine Kerr geodesics obeying Carter's radial equation
     and the three proved confinement bounds.
  5. Local-to-global causal exports on `Attached P`: chosen-end horizon branch (`r = r₊`,
     future-directed null normal, strict radial trapping in `II₀⁺`, future-causal outgoing escape
     `futureApproach` from every point of `chosenPhysicalCollar P`), two-ended slice equivalence
     `U + V = 0 ↔ v = r_*(r)` (`t_BL = 0`) across the outer bifurcation sphere `Sum.inr ((false, 0), p)`
     with exact pullback of `signedKerr` onto `dt_BL = 0` tangent vectors yielding
     `(Σ/Δ) dr² + Σ round + a²(1 + 2Mr/Σ)(axial)² > 0` in the exteriors and positive-definiteness
     at the bifurcation sphere, and the two disjoint future Cauchy branches at `r = r₋` whose
     closures intersect in the exact full inner bifurcation sphere `Sum.inr ((true, 0), p)` while
     continuing smoothly into the regular negative-radius and off-ring zero-radius inner regions.
- **Remaining in external/written global manifold analysis:** Full off-equator identification
  of the rational expressions `kerrKretschmann` and `kerrDualKretschmann` with the 4D Riemann/Weyl
  contractions `R_{abcd} R^{abcd}` and `*R_{abcd} R^{abcd}` of `signedKerr` (beyond the mechanized
  equatorial 2-jet check `C2KerrRingCurvature.equatorialJetScalar`), deriving Carter's constants
  of motion from `IsKerrGeodesic`, the general first-exit lemma from an arbitrary proper `C²`
  Lorentzian extension, the geodesic endpoint convergence argument at and away from horizon roots
  and axes, and the global event-horizon (`∂ J⁻(ℐ⁺)`) and domain-of-dependence (`D⁺(Σ)`)
  identifications (including past-inextendible non-geodesic causal curves).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 1500
noncomputable section

open Set Filter Function Topology Metric
open scoped BigOperators Topology Manifold ContDiff RealInnerProductSpace Classical

namespace SixBirdsBH.Singularity.C2.GlobalCausalBridges

open SixBirdsQGGR.Continuum

/-! ============================================================================
    PART (i): SCHWARZSCHILD--KRUSKAL GLOBAL ISOMETRY TO SBIERSKI'S DOMAIN
    ============================================================================ -/

section SchwarzschildSbierski

open C2GlobalSphere

/-- Sbierski's Kruskal--Szekeres coordinate domain `{(T, X) ∈ ℝ² : T² - X² < 1} × S²`,
with `T = z.1 0` and `X = z.1 1`. -/
def sbierskiDomain : Set ProductSpace :=
  {z : ProductSpace | (z.1 0) ^ 2 - (z.1 1) ^ 2 < 1}

theorem sbierskiDomain_open : IsOpen sbierskiDomain := by
  have h0 : Continuous (fun z : ProductSpace => z.1 0) :=
    (angleProj 0).continuous.comp continuous_fst
  have h1 : Continuous (fun z : ProductSpace => z.1 1) :=
    (angleProj 1).continuous.comp continuous_fst
  exact isOpen_lt ((h0.pow 2).sub (h1.pow 2)) continuous_const

/-- The open submanifold carrier of Sbierski's maximal analytic Schwarzschild spacetime. -/
def sbierskiOpen : TopologicalSpace.Opens ProductSpace :=
  ⟨sbierskiDomain, sbierskiDomain_open⟩

abbrev SbierskiTarget := ↥sbierskiOpen

/-- Sbierski's areal radius `r(T, X) > 0`, solving `(r/(2M) - 1) exp(r/(2M)) = X² - T²`. -/
def sbierskiRadius (M : ℝ) (hM : 0 < M) (z : ProductSpace) : ℝ :=
  C2Kruskal.radius M hM ((z.1 0) ^ 2 - (z.1 1) ^ 2)

theorem sbierskiRadius_spec (M : ℝ) (hM : 0 < M) {z : ProductSpace} (hz : z ∈ sbierskiDomain) :
    0 < sbierskiRadius M hM z ∧
      (sbierskiRadius M hM z / (2 * M) - 1) * Real.exp (sbierskiRadius M hM z / (2 * M)) =
        (z.1 1) ^ 2 - (z.1 0) ^ 2 := by
  have hspec := C2Kruskal.radius_spec M hM hz
  refine ⟨hspec.1, ?_⟩
  have hF : (1 - sbierskiRadius M hM z / (2 * M)) *
      Real.exp (sbierskiRadius M hM z / (2 * M)) = (z.1 0) ^ 2 - (z.1 1) ^ 2 := hspec.2
  linarith

theorem sbierskiRadius_unique (M : ℝ) (hM : 0 < M) {z : ProductSpace} (hz : z ∈ sbierskiDomain)
    {r : ℝ} (hr : 0 < r)
    (heq : (r / (2 * M) - 1) * Real.exp (r / (2 * M)) = (z.1 1) ^ 2 - (z.1 0) ^ 2) :
    sbierskiRadius M hM z = r := by
  apply C2Kruskal.radius_unique M hM hz hr
  unfold C2Kruskal.radialF
  linarith

/-- Metric conformal factor `32 M³ / r * exp(-r / (2M))` of Sbierski's `(T, X)` metric. -/
def sbierskiConformalFactor (M : ℝ) (hM : 0 < M) (z : ProductSpace) : ℝ :=
  32 * M ^ 3 / sbierskiRadius M hM z * Real.exp (-sbierskiRadius M hM z / (2 * M))

theorem sbierskiConformalFactor_pos (M : ℝ) (hM : 0 < M) {z : ProductSpace}
    (hz : z ∈ sbierskiDomain) :
    0 < sbierskiConformalFactor M hM z := by
  unfold sbierskiConformalFactor
  exact mul_pos (div_pos (by positivity) (sbierskiRadius_spec M hM hz).1) (Real.exp_pos _)

/-- Sbierski's Lorentzian metric `(32 M³ / r) exp(-r/(2M)) (-dT² + dX²) + r² g_{S²}`
on the full-sphere product fiber. -/
def sbierskiPairing (M : ℝ) (hM : 0 < M) (z : ProductSpace) (u v : Fiber z) : ℝ :=
  sbierskiConformalFactor M hM z * (-(u.1 0 * v.1 0) + u.1 1 * v.1 1) +
    (sbierskiRadius M hM z) ^ 2 * round z.2 u.2 v.2

/-- Future time-orientation vector field `∂_T` on Sbierski's `(T, X)` domain. -/
def sbierskiTimeAxis (z : ProductSpace) : Fiber z :=
  (angles 1 0, 0)

theorem sbierskiTimeAxis_timelike (M : ℝ) (hM : 0 < M) {z : ProductSpace}
    (hz : z ∈ sbierskiDomain) :
    sbierskiPairing M hM z (sbierskiTimeAxis z) (sbierskiTimeAxis z) < 0 := by
  have hcf := sbierskiConformalFactor_pos M hM hz
  unfold sbierskiPairing sbierskiTimeAxis
  have hzero : C2GlobalSphere.round z.2 0 0 = 0 := by
    simp [C2GlobalSphere.round]
  rw [hzero, mul_zero, add_zero]
  change sbierskiConformalFactor M hM z * (-(1 * 1) + 0 * 0) < 0
  linarith

/-- Future-directed causal cone on Sbierski's `(T, X)` domain relative to `∂_T`. -/
def SbierskiFuture (M : ℝ) (hM : 0 < M) (z : ProductSpace) (u : Fiber z) : Prop :=
  sbierskiPairing M hM z u u ≤ 0 ∧
    sbierskiPairing M hM z u (sbierskiTimeAxis z) ≤ 0

/-- Linear coordinate change `(U, V) ↦ ((V + U)/2, (V - U)/2)` on `E2`. -/
def kruskalToSbierskiE2 : E2 ≃ₗ[ℝ] E2 where
  toFun uv := angles ((uv 1 + uv 0) / 2) ((uv 1 - uv 0) / 2)
  invFun tx := angles (tx 0 - tx 1) (tx 0 + tx 1)
  left_inv uv := by
    ext i
    fin_cases i
    · change (uv 1 + uv 0) / 2 - (uv 1 - uv 0) / 2 = uv 0; ring
    · change (uv 1 + uv 0) / 2 + (uv 1 - uv 0) / 2 = uv 1; ring
  right_inv tx := by
    ext i
    fin_cases i
    · change (tx 0 + tx 1 + (tx 0 - tx 1)) / 2 = tx 0; ring
    · change (tx 0 + tx 1 - (tx 0 - tx 1)) / 2 = tx 1; ring
  map_add' u v := by
    ext i
    fin_cases i
    · change ((u 1 + v 1) + (u 0 + v 0)) / 2 = (u 1 + u 0) / 2 + (v 1 + v 0) / 2; ring
    · change ((u 1 + v 1) - (u 0 + v 0)) / 2 = (u 1 - u 0) / 2 + (v 1 - v 0) / 2; ring
  map_smul' c u := by
    ext i
    fin_cases i
    · change (c * u 1 + c * u 0) / 2 = c * ((u 1 + u 0) / 2); ring
    · change (c * u 1 - c * u 0) / 2 = c * ((u 1 - u 0) / 2); ring

/-- Global coordinate diffeomorphism `((U, V), p) ↦ (((V + U)/2, (V - U)/2), p)`. -/
def kruskalToSbierski (x : ProductSpace) : ProductSpace :=
  (kruskalToSbierskiE2 x.1, x.2)

/-- Inverse coordinate diffeomorphism `((T, X), p) ↦ ((T - X, T + X), p)`. -/
def sbierskiToKruskal (z : ProductSpace) : ProductSpace :=
  (kruskalToSbierskiE2.symm z.1, z.2)

@[simp] theorem kruskalToSbierski_left_inv (x : ProductSpace) :
    sbierskiToKruskal (kruskalToSbierski x) = x := by
  exact Prod.ext (kruskalToSbierskiE2.left_inv x.1) rfl

@[simp] theorem kruskalToSbierski_right_inv (z : ProductSpace) :
    kruskalToSbierski (sbierskiToKruskal z) = z := by
  exact Prod.ext (kruskalToSbierskiE2.right_inv z.1) rfl

theorem kruskalToSbierski_quad_eq (x : ProductSpace) :
    ((kruskalToSbierski x).1 0) ^ 2 - ((kruskalToSbierski x).1 1) ^ 2 = x.1 0 * x.1 1 := by
  change ((x.1 1 + x.1 0) / 2) ^ 2 - ((x.1 1 - x.1 0) / 2) ^ 2 = x.1 0 * x.1 1
  ring

theorem sbierskiToKruskal_prod_eq (z : ProductSpace) :
    (sbierskiToKruskal z).1 0 * (sbierskiToKruskal z).1 1 = (z.1 0) ^ 2 - (z.1 1) ^ 2 := by
  change (z.1 0 - z.1 1) * (z.1 0 + z.1 1) = (z.1 0) ^ 2 - (z.1 1) ^ 2
  ring

theorem kruskal_sbierski_domain_iff (x : ProductSpace) :
    x ∈ productDomain ↔ kruskalToSbierski x ∈ sbierskiDomain := by
  change x.1 0 * x.1 1 < 1 ↔ ((kruskalToSbierski x).1 0) ^ 2 - ((kruskalToSbierski x).1 1) ^ 2 < 1
  rw [kruskalToSbierski_quad_eq]

theorem sbierski_kruskal_domain_iff (z : ProductSpace) :
    z ∈ sbierskiDomain ↔ sbierskiToKruskal z ∈ productDomain := by
  change (z.1 0) ^ 2 - (z.1 1) ^ 2 < 1 ↔
    (sbierskiToKruskal z).1 0 * (sbierskiToKruskal z).1 1 < 1
  rw [sbierskiToKruskal_prod_eq]

/-- Global real-analyticity (`C^ω`) of `kruskalToSbierski` on the full product manifold. -/
theorem kruskalToSbierski_analytic :
    ContMDiff ProductModel ProductModel ω kruskalToSbierski := by
  have hlin : ContDiff ℝ ω (kruskalToSbierskiE2.toContinuousLinearEquiv : E2 → E2) :=
    kruskalToSbierskiE2.toContinuousLinearEquiv.contDiff
  exact (hlin.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

/-- Global real-analyticity (`C^ω`) of `sbierskiToKruskal` on the full product manifold. -/
theorem sbierskiToKruskal_analytic :
    ContMDiff ProductModel ProductModel ω sbierskiToKruskal := by
  have hlin : ContDiff ℝ ω (kruskalToSbierskiE2.symm.toContinuousLinearEquiv : E2 → E2) :=
    kruskalToSbierskiE2.symm.toContinuousLinearEquiv.contDiff
  exact (hlin.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

/-- Global homeomorphism `FullTarget ≃ₜ SbierskiTarget`. -/
def kruskalToSbierskiHomeomorph : FullTarget ≃ₜ SbierskiTarget where
  toFun x := ⟨kruskalToSbierski x.val, (kruskal_sbierski_domain_iff x.val).mp x.property⟩
  invFun z := ⟨sbierskiToKruskal z.val, (sbierski_kruskal_domain_iff z.val).mp z.property⟩
  left_inv x := Subtype.ext (kruskalToSbierski_left_inv x.val)
  right_inv z := Subtype.ext (kruskalToSbierski_right_inv z.val)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact kruskalToSbierski_analytic.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact sbierskiToKruskal_analytic.continuous.comp continuous_subtype_val

/-- Fiber tangent pushforward of `kruskalToSbierski` (proved equal to the actual Fréchet
derivative below). -/
def kruskalToSbierskiTangent {x : ProductSpace} (u : Fiber x) : Fiber (kruskalToSbierski x) :=
  (kruskalToSbierskiE2 u.1, u.2)

/-- Fiber tangent pushforward of `sbierskiToKruskal`. -/
def sbierskiToKruskalTangent {z : ProductSpace} (u : Fiber z) : Fiber (sbierskiToKruskal z) :=
  (kruskalToSbierskiE2.symm u.1, u.2)

/-- Ambient `E2 × E3` realization of `kruskalToSbierski`. -/
def kruskalToSbierskiAmbient : E2 × E3 →L[ℝ] E2 × E3 :=
  kruskalToSbierskiE2.toContinuousLinearEquiv.toContinuousLinearMap.prodMap
    (ContinuousLinearMap.id ℝ E3)

/-- The tangent pushforward `kruskalToSbierskiTangent` is the literal Fréchet derivative
of the ambient coordinate map at every point. -/
theorem kruskalToSbierski_actual_fderiv (x : ProductSpace) (u : Fiber x) :
    fderiv ℝ kruskalToSbierskiAmbient (x.1, (x.2 : E3)) (u.1, (u.2 : E3)) =
      ((kruskalToSbierskiTangent u).1, ((kruskalToSbierskiTangent u).2 : E3)) := by
  rw [ContinuousLinearMap.fderiv]
  rfl

/-- Exact equality of areal radii under `kruskalToSbierski`. -/
theorem kruskalToSbierski_radius_eq (M : ℝ) (hM : 0 < M) (x : ProductSpace) :
    sbierskiRadius M hM (kruskalToSbierski x) = productRadius M hM x := by
  unfold sbierskiRadius productRadius
  rw [kruskalToSbierski_quad_eq]

/-- Exact equality of conformal factors: `sbierskiConformalFactor = 2 * productC`. -/
theorem kruskalToSbierski_conformal_eq (M : ℝ) (hM : 0 < M) (x : ProductSpace) :
    sbierskiConformalFactor M hM (kruskalToSbierski x) = 2 * productC M hM x := by
  unfold sbierskiConformalFactor productC
  rw [kruskalToSbierski_radius_eq]
  ring

/-- Global metric isometry between `C2GlobalSphere.FullTarget` and `SbierskiTarget`
at every point and on every pair of tangent vectors. -/
theorem kruskalToSbierski_metric_isometry (M : ℝ) (hM : 0 < M) (x : ProductSpace)
    (u v : Fiber x) :
    sbierskiPairing M hM (kruskalToSbierski x)
      (kruskalToSbierskiTangent u) (kruskalToSbierskiTangent v) =
      productPairing M hM x u v := by
  unfold sbierskiPairing productPairing
  rw [kruskalToSbierski_conformal_eq, kruskalToSbierski_radius_eq]
  change (2 * productC M hM x) *
      (-(((u.1 1 + u.1 0) / 2) * ((v.1 1 + v.1 0) / 2)) +
        ((u.1 1 - u.1 0) / 2) * ((v.1 1 - v.1 0) / 2)) +
      (productRadius M hM x) ^ 2 * round x.2 u.2 v.2 =
    -productC M hM x * (u.1 0 * v.1 1 + u.1 1 * v.1 0) +
      (productRadius M hM x) ^ 2 * round x.2 u.2 v.2
  ring

theorem sbierskiToKruskal_metric_isometry (M : ℝ) (hM : 0 < M) (z : ProductSpace)
    (u v : Fiber z) :
    productPairing M hM (sbierskiToKruskal z)
      (sbierskiToKruskalTangent u) (sbierskiToKruskalTangent v) =
      sbierskiPairing M hM z u v := by
  have h := kruskalToSbierski_metric_isometry M hM (sbierskiToKruskal z)
    (sbierskiToKruskalTangent u) (sbierskiToKruskalTangent v)
  have hpoint : kruskalToSbierski (sbierskiToKruskal z) = z := kruskalToSbierski_right_inv z
  have hu : kruskalToSbierskiTangent (sbierskiToKruskalTangent u) =
      (u.1, u.2) := by
    apply Prod.ext
    · exact kruskalToSbierskiE2.right_inv u.1
    · rfl
  have hv : kruskalToSbierskiTangent (sbierskiToKruskalTangent v) =
      (v.1, v.2) := by
    apply Prod.ext
    · exact kruskalToSbierskiE2.right_inv v.1
    · rfl
  rw [← h]
  unfold sbierskiPairing
  simp only [hpoint]
  congr 1
  congr 1
  rw [hu, hv]

/-- The pushed-forward Kruskal future orientation `productOrientation` is strictly
future-aligned with Sbierski's `∂_T` at every point of `UV < 1`. -/
theorem kruskalToSbierski_orientation_aligned (M : ℝ) (hM : 0 < M) {x : ProductSpace}
    (hx : x ∈ productDomain) :
    sbierskiPairing M hM (kruskalToSbierski x)
      (kruskalToSbierskiTangent (productOrientation M hM x))
      (sbierskiTimeAxis (kruskalToSbierski x)) < 0 := by
  have hC := productC_positive M hM hx
  have hinv : sbierskiTimeAxis (kruskalToSbierski x) =
      kruskalToSbierskiTangent (x := x) (angles 1 1, 0) := by
    apply Prod.ext
    · ext i
      fin_cases i
      · change (1 : ℝ) = (1 + 1) / 2; ring
      · change (0 : ℝ) = (1 - 1) / 2; ring
    · rfl
  rw [hinv, kruskalToSbierski_metric_isometry]
  unfold productPairing productOrientation productFrame perpendicularPart
  have hzero : C2GlobalSphere.round x.2
      ((productRadius M hM x)⁻¹ • ⟨0 - inner ℝ (x.2 : E3) (0 : E3) • (x.2 : E3),
        by
          apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
          simp⟩) 0 = 0 := by
    simp [C2GlobalSphere.round]
  rw [hzero, mul_zero, add_zero]
  have hCne : productC M hM x ≠ 0 := ne_of_gt hC
  have hval : -productC M hM x *
      (((1 : ℝ) + inner ℝ (x.2 : E3) (0 : E3)) * (1 : ℝ) +
        ((1 : ℝ) - inner ℝ (x.2 : E3) (0 : E3)) / (2 * productC M hM x) * (1 : ℝ)) =
      -(productC M hM x + 1 / 2) := by
    rw [inner_zero_right]
    field_simp [hCne]
    ring
  change -productC M hM x *
      (((1 : ℝ) + inner ℝ (x.2 : E3) (0 : E3)) * (1 : ℝ) +
        ((1 : ℝ) - inner ℝ (x.2 : E3) (0 : E3)) / (2 * productC M hM x) * (1 : ℝ)) < 0
  rw [hval]
  linarith

/-- Exact equivalence of future-directed causal cones under `kruskalToSbierski`. -/
theorem kruskalToSbierski_future_iff (M : ℝ) (hM : 0 < M) {x : ProductSpace}
    (hx : x ∈ productDomain) (u : Fiber x) :
    SbierskiFuture M hM (kruskalToSbierski x) (kruskalToSbierskiTangent u) ↔
      ProductFuture M hM x u := by
  have hC := productC_positive M hM hx
  have hCne : productC M hM x ≠ 0 := ne_of_gt hC
  have hr := productRadius_positive M hM hx
  have hinv : sbierskiTimeAxis (kruskalToSbierski x) =
      kruskalToSbierskiTangent (x := x) (angles 1 1, 0) := by
    apply Prod.ext
    · ext i
      fin_cases i
      · change (1 : ℝ) = (1 + 1) / 2; ring
      · change (0 : ℝ) = (1 - 1) / 2; ring
    · rfl
  unfold SbierskiFuture ProductFuture
  rw [kruskalToSbierski_metric_isometry, hinv, kruskalToSbierski_metric_isometry]
  have hround : 0 ≤ (productRadius M hM x) ^ 2 * round x.2 u.2 u.2 := by
    rw [round_positive]
    positivity
  have h1 : productPairing M hM x u (angles 1 1, 0) =
      -productC M hM x * (u.1 0 + u.1 1) := by
    unfold productPairing
    have hzero : C2GlobalSphere.round x.2 u.2 0 = 0 := by simp [C2GlobalSphere.round]
    rw [hzero, mul_zero, add_zero]
    change -productC M hM x * (u.1 0 * 1 + u.1 1 * 1) = -productC M hM x * (u.1 0 + u.1 1)
    ring
  have h2 : productPairing M hM x u (productOrientation M hM x) =
      -(u.1 0 / 2 + productC M hM x * u.1 1) := by
    unfold productPairing productOrientation productFrame perpendicularPart
    have hzero : C2GlobalSphere.round x.2 u.2
        ((productRadius M hM x)⁻¹ • ⟨0 - inner ℝ (x.2 : E3) (0 : E3) • (x.2 : E3),
          by
            apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
            simp⟩) = 0 := by
      simp [C2GlobalSphere.round]
    rw [hzero, mul_zero, add_zero]
    change -productC M hM x *
        (u.1 0 * (((1 : ℝ) - inner ℝ (x.2 : E3) (0 : E3)) / (2 * productC M hM x)) +
          u.1 1 * ((1 : ℝ) + inner ℝ (x.2 : E3) (0 : E3))) =
      -(u.1 0 / 2 + productC M hM x * u.1 1)
    rw [inner_zero_right]
    field_simp [hCne]
    ring
  have hprod_le : productPairing M hM x u u ≤ 0 → 0 ≤ u.1 0 * u.1 1 := by
    intro huu
    unfold productPairing at huu
    have hmul : 0 ≤ productC M hM x * (2 * (u.1 0 * u.1 1)) := by nlinarith
    have hpos : 0 < productC M hM x * 2 := by positivity
    nlinarith
  constructor
  · rintro ⟨huu, hdir⟩
    refine ⟨huu, ?_⟩
    rw [h1] at hdir
    rw [h2]
    have hsum : 0 ≤ u.1 0 + u.1 1 := by nlinarith
    have hprod := hprod_le huu
    have hu0 : 0 ≤ u.1 0 := by
      by_contra hn
      have hlt : u.1 0 < 0 := lt_of_not_ge hn
      have hu1 : 0 < u.1 1 := by linarith
      nlinarith
    have hu1 : 0 ≤ u.1 1 := by
      by_contra hn
      have hlt : u.1 1 < 0 := lt_of_not_ge hn
      have hu0p : 0 < u.1 0 := by linarith
      nlinarith
    nlinarith
  · rintro ⟨huu, hdir⟩
    refine ⟨huu, ?_⟩
    rw [h2] at hdir
    rw [h1]
    have hsum : 0 ≤ u.1 0 / 2 + productC M hM x * u.1 1 := by linarith
    have hprod := hprod_le huu
    have hu0 : 0 ≤ u.1 0 := by
      by_contra hn
      have hlt : u.1 0 < 0 := lt_of_not_ge hn
      have hu1p : 0 < u.1 1 := by nlinarith
      nlinarith
    have hu1 : 0 ≤ u.1 1 := by
      by_contra hn
      have hlt : u.1 1 < 0 := lt_of_not_ge hn
      have hu0p : 0 < u.1 0 := by nlinarith
      nlinarith
    nlinarith

/-- Complete horizon characterization on Sbierski's domain: `r = 2M ↔ T² = X²`,
covering both null horizon branches and the complete bifurcation sphere `(0, 0) × S²`. -/
theorem sbierski_horizon_and_bifurcation (M : ℝ) (hM : 0 < M) :
    (∀ z ∈ sbierskiDomain,
      sbierskiRadius M hM z = 2 * M ↔ z.1 0 = z.1 1 ∨ z.1 0 = -z.1 1) ∧
    (∀ p : Sphere, kruskalToSbierski (bifurcationSphere p) = (angles 0 0, p) ∧
      (angles 0 0, p) ∈ sbierskiDomain ∧ sbierskiRadius M hM (angles 0 0, p) = 2 * M) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    constructor
    · intro hr
      have hspec := (sbierskiRadius_spec M hM hz).2
      rw [hr] at hspec
      have h2M : 2 * M ≠ 0 := by positivity
      have hzero : (z.1 1) ^ 2 - (z.1 0) ^ 2 = 0 := by
        rw [← hspec]
        field_simp [h2M]
        ring
      have hfac : (z.1 0 - z.1 1) * (z.1 0 + z.1 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    · intro h
      have hsq : (z.1 0) ^ 2 - (z.1 1) ^ 2 = 0 := by
        rcases h with h | h <;> rw [h] <;> ring
      unfold sbierskiRadius
      rw [hsq]
      exact C2Kruskal.radius_zero M hM
  · intro p
    have heq : kruskalToSbierski (bifurcationSphere p) = (angles 0 0, p) := by
      apply Prod.ext
      · ext i
        fin_cases i
        · change ((0 : ℝ) + 0) / 2 = 0; ring
        · change ((0 : ℝ) - 0) / 2 = 0; ring
      · rfl
    refine ⟨heq, ?_, ?_⟩
    · change (0 : ℝ) ^ 2 - (0 : ℝ) ^ 2 < 1; norm_num
    · unfold sbierskiRadius
      change C2Kruskal.radius M hM ((0 : ℝ) ^ 2 - (0 : ℝ) ^ 2) = 2 * M
      norm_num

/-- Matched Eddington--Finkelstein embedding into Sbierski's domain: pulls back Sbierski's
metric literally to `Calibration.pairing M`, preserves areal radius and Killing normalization,
and strictly omits the entire bifurcation sphere and every `T + X ≤ 0` horizon point. -/
theorem ef_window_to_sbierski_and_omission (M : ℝ) (hM : 0 < M)
    (x : SchwarzschildSource.Coord) (hx : x ∈ SchwarzschildSource.sourceDomain) :
    let z := kruskalToSbierski (SchwarzschildSource.toGlobal M x)
    z ∈ sbierskiDomain ∧
      sbierskiRadius M hM z = x 1 ∧
      (∀ u v : SchwarzschildSource.Coord,
        sbierskiPairing M hM z
          (kruskalToSbierskiTangent (SchwarzschildSource.targetTangent M x u))
          (kruskalToSbierskiTangent (SchwarzschildSource.targetTangent M x v)) =
          Calibration.pairing M x u v) ∧
      (∀ kappa : ℝ,
        -sbierskiPairing M hM z
          (kruskalToSbierskiTangent (SchwarzschildSource.targetTangent M x Calibration.killing))
          (kruskalToSbierskiTangent (SchwarzschildSource.targetTangent M x (Calibration.inward kappa))) =
          kappa) ∧
      0 < z.1 0 + z.1 1 ∧
      (∀ p : Sphere, z ≠ (angles 0 0, p)) ∧
      (∀ w : ProductSpace, w.1 0 + w.1 1 ≤ 0 → z ≠ w) := by
  intro z
  have hdom : SchwarzschildSource.toGlobal M x ∈ productDomain :=
    SchwarzschildSource.toGlobal_in_domain M hM hx
  have hVpos : 0 < (SchwarzschildSource.toGlobal M x).1 1 :=
    SchwarzschildSource.positive_V M hM x hx
  have hTX : z.1 0 + z.1 1 = (SchwarzschildSource.toGlobal M x).1 1 := by
    change ((SchwarzschildSource.toGlobal M x).1 1 + (SchwarzschildSource.toGlobal M x).1 0) / 2 +
      ((SchwarzschildSource.toGlobal M x).1 1 - (SchwarzschildSource.toGlobal M x).1 0) / 2 =
      (SchwarzschildSource.toGlobal M x).1 1
    ring
  refine ⟨(kruskal_sbierski_domain_iff _).mp hdom, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kruskalToSbierski_radius_eq]
    exact SchwarzschildSource.areal_radius_return M hM hx
  · intro u v
    rw [kruskalToSbierski_metric_isometry]
    exact SchwarzschildSource.full_metric_return M hM x u v hx
  · intro kappa
    rw [kruskalToSbierski_metric_isometry]
    exact SchwarzschildSource.original_killing_normalization M hM x hx kappa
  · rw [hTX]; exact hVpos
  · intro p heq
    have hsum : z.1 0 + z.1 1 = 0 := by
      rw [heq]
      change (0 : ℝ) + 0 = 0
      ring
    linarith
  · intro w hw heq
    rw [heq] at hTX
    linarith

private theorem opens_val_hasMFDerivAt {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (U : TopologicalSpace.Opens M) (x : U) :
    HasMFDerivAt I I (Subtype.val : U → M) x
      (show TangentSpace I x →L[ℝ] TangentSpace I x.val from ContinuousLinearMap.id ℝ E) := by
  have hs := U.chartAt_subtype_val_symm_eventuallyEq (H := H) (x := x)
  have ht : Tendsto I.symm (𝓝 ((extChartAt I x) x)) (𝓝 (chartAt H x.val x.val)) := by
    have hh : Tendsto I.symm (𝓝 ((extChartAt I x) x)) (𝓝 (I.symm ((extChartAt I x) x))) :=
      I.continuous_symm.continuousAt.tendsto
    have heq : I.symm ((extChartAt I x) x) = chartAt H x.val x.val := by
      change I.symm (I (chartAt H x x)) = chartAt H x.val x.val
      rw [I.left_inv]
      rfl
    rwa [heq] at hh
  have hi := hs.comp_tendsto ht
  have he : writtenInExtChartAt I I x (Subtype.val : U → M) =ᶠ[𝓝 ((extChartAt I x) x)]
      writtenInExtChartAt I I x.val (id : M → M) := by
    filter_upwards [hi] with y hy
    change extChartAt I x.val (Subtype.val ((chartAt H x).symm (I.symm y))) =
      extChartAt I x.val ((chartAt H x.val).symm (I.symm y))
    exact congrArg (extChartAt I x.val) hy.symm
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hid := (hasMFDerivAt_id (I := I) x.val).2
  change HasFDerivWithinAt (writtenInExtChartAt I I x.val (id : M → M))
    (ContinuousLinearMap.id ℝ E) (Set.range I) ((extChartAt I x) x) at hid
  exact hid.congr_of_eventuallyEq (he.filter_mono inf_le_left) he.eq_of_nhds

private theorem opens_val_mfderiv {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (U : TopologicalSpace.Opens M) (x : U) (X : TangentSpace I x) :
    mfderiv I I (Subtype.val : U → M) x X = X := by
  rw [(opens_val_hasMFDerivAt I U x).mfderiv]
  rfl

private theorem contMDiff_into_opens {E H M E' H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {V : TopologicalSpace.Opens N} {n : WithTop ℕ∞} {f : M → V}
    (hf : ContMDiff I I' n (fun x => (f x).val)) :
    ContMDiff I I' n f := by
  intro x
  have hfx := hf x
  refine ⟨(Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hfx.continuousAt).continuousWithinAt, ?_⟩
  exact hfx.2

/-- Ambient `E2 × E3` realization of `sbierskiToKruskal`. -/
def sbierskiToKruskalAmbient : E2 × E3 →L[ℝ] E2 × E3 :=
  kruskalToSbierskiE2.symm.toContinuousLinearEquiv.toContinuousLinearMap.prodMap
    (ContinuousLinearMap.id ℝ E3)

/-- Smoothness (`C^∞`) of the inverse coordinate map `kruskalToSbierskiHomeomorph.symm`
between the open submanifolds `SbierskiTarget` and `FullTarget`. -/
theorem sbierskiToKruskalHomeomorph_smooth :
    ContMDiff ProductModel ProductModel ∞ kruskalToSbierskiHomeomorph.symm :=
  contMDiff_into_opens ((sbierskiToKruskal_analytic.of_le le_top).comp contMDiff_subtype_val)

/-- Exact identification of the intrinsic manifold differential `mfderiv` of
`kruskalToSbierskiHomeomorph.symm` with `sbierskiToKruskalTangent` via the commuting square
into `E2 × E3`. -/
theorem sbierskiToKruskalHomeomorph_mfderiv (z : SbierskiTarget)
    (X : TangentSpace ProductModel z) :
    actualProductTangentEquiv (kruskalToSbierskiHomeomorph.symm z).val
      (mfderiv ProductModel ProductModel kruskalToSbierskiHomeomorph.symm z X) =
      sbierskiToKruskalTangent (actualProductTangentEquiv z.val X) := by
  have hφ : MDifferentiableAt ProductModel ProductModel kruskalToSbierskiHomeomorph.symm z :=
    sbierskiToKruskalHomeomorph_smooth.mdifferentiable (by simp) z
  have hval_full := opens_val_hasMFDerivAt ProductModel productOpen
    (kruskalToSbierskiHomeomorph.symm z)
  have hval_sb := opens_val_hasMFDerivAt ProductModel sbierskiOpen z
  have hsb : MDifferentiableAt ProductModel ProductModel sbierskiToKruskal z.val :=
    sbierskiToKruskal_analytic.mdifferentiable (by simp) z.val
  have hcomm1 : (Subtype.val : FullTarget → ProductSpace) ∘ kruskalToSbierskiHomeomorph.symm =
      sbierskiToKruskal ∘ (Subtype.val : SbierskiTarget → ProductSpace) := rfl
  have hcomm2 : C2KerrHorizonTransition.Actual.nativeEmbed ∘ sbierskiToKruskal =
      sbierskiToKruskalAmbient ∘ C2KerrHorizonTransition.Actual.nativeEmbed := rfl
  have hmf : mfderiv ProductModel ProductModel kruskalToSbierskiHomeomorph.symm z X =
      mfderiv ProductModel ProductModel sbierskiToKruskal z.val X := by
    calc
      mfderiv ProductModel ProductModel kruskalToSbierskiHomeomorph.symm z X
          = mfderiv ProductModel ProductModel (Subtype.val : FullTarget → ProductSpace)
              (kruskalToSbierskiHomeomorph.symm z)
              (mfderiv ProductModel ProductModel kruskalToSbierskiHomeomorph.symm z X) :=
            (opens_val_mfderiv ProductModel productOpen _ _).symm
      _ = mfderiv ProductModel ProductModel
            ((Subtype.val : FullTarget → ProductSpace) ∘ kruskalToSbierskiHomeomorph.symm) z X :=
            (mfderiv_comp_apply z hval_full.mdifferentiableAt hφ X).symm
      _ = mfderiv ProductModel ProductModel
            (sbierskiToKruskal ∘ (Subtype.val : SbierskiTarget → ProductSpace)) z X := by
            rw [hcomm1]
      _ = mfderiv ProductModel ProductModel sbierskiToKruskal z.val
            (mfderiv ProductModel ProductModel (Subtype.val : SbierskiTarget → ProductSpace) z X) :=
            mfderiv_comp_apply z hsb hval_sb.mdifferentiableAt X
      _ = mfderiv ProductModel ProductModel sbierskiToKruskal z.val X := by
            rw [opens_val_mfderiv ProductModel sbierskiOpen z X]
  rw [hmf]
  apply C2KerrHorizonTransition.Actual.fiberEmbed_injective (sbierskiToKruskal z.val)
  calc
    C2KerrHorizonTransition.Actual.fiberEmbed (sbierskiToKruskal z.val)
        (actualProductTangentEquiv (sbierskiToKruskal z.val)
          (mfderiv ProductModel ProductModel sbierskiToKruskal z.val X))
        = mfderiv ProductModel 𝓘(ℝ, C2KerrHorizonTransition.Actual.Ambient)
            C2KerrHorizonTransition.Actual.nativeEmbed (sbierskiToKruskal z.val)
            (mfderiv ProductModel ProductModel sbierskiToKruskal z.val X) :=
          (C2KerrHorizonTransition.Actual.nativeEmbed_actual_derivative _ _).symm
    _ = mfderiv ProductModel 𝓘(ℝ, C2KerrHorizonTransition.Actual.Ambient)
          (C2KerrHorizonTransition.Actual.nativeEmbed ∘ sbierskiToKruskal) z.val X :=
          (mfderiv_comp_apply z.val
            (C2KerrHorizonTransition.Actual.nativeEmbed_hasMFDerivAt _).mdifferentiableAt hsb X).symm
    _ = mfderiv ProductModel 𝓘(ℝ, C2KerrHorizonTransition.Actual.Ambient)
          (sbierskiToKruskalAmbient ∘ C2KerrHorizonTransition.Actual.nativeEmbed) z.val X := by
          rw [hcomm2]
    _ = mfderiv 𝓘(ℝ, C2KerrHorizonTransition.Actual.Ambient) 𝓘(ℝ, C2KerrHorizonTransition.Actual.Ambient)
          sbierskiToKruskalAmbient (C2KerrHorizonTransition.Actual.nativeEmbed z.val)
          (mfderiv ProductModel 𝓘(ℝ, C2KerrHorizonTransition.Actual.Ambient)
            C2KerrHorizonTransition.Actual.nativeEmbed z.val X) :=
          mfderiv_comp_apply z.val
            sbierskiToKruskalAmbient.differentiableAt.mdifferentiableAt
            (C2KerrHorizonTransition.Actual.nativeEmbed_hasMFDerivAt z.val).mdifferentiableAt X
    _ = sbierskiToKruskalAmbient
          (C2KerrHorizonTransition.Actual.fiberEmbed z.val (actualProductTangentEquiv z.val X)) := by
          rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv,
            C2KerrHorizonTransition.Actual.nativeEmbed_actual_derivative]
          rfl
    _ = C2KerrHorizonTransition.Actual.fiberEmbed (sbierskiToKruskal z.val)
          (sbierskiToKruskalTangent (actualProductTangentEquiv z.val X)) := rfl

/-- Intrinsic Kruskal metric evaluated directly on `TangentSpace ProductModel x` of `FullTarget`. -/
def fullTargetMetric (M : ℝ) (hM : 0 < M) (x : FullTarget)
    (u v : TangentSpace ProductModel x) : ℝ :=
  productPairing M hM x.val
    (actualProductTangentEquiv x.val u) (actualProductTangentEquiv x.val v)

/-- Intrinsic Sbierski metric evaluated directly on `TangentSpace ProductModel z` of `SbierskiTarget`. -/
def sbierskiTargetMetric (M : ℝ) (hM : 0 < M) (z : SbierskiTarget)
    (u v : TangentSpace ProductModel z) : ℝ :=
  sbierskiPairing M hM z.val
    (actualProductTangentEquiv z.val u) (actualProductTangentEquiv z.val v)

/-- Open submanifold carrier of the sampled Eddington--Finkelstein window
`SchwarzschildSource.sourceDomain ⊆ ℝ⁴`. -/
def efSourceOpen : TopologicalSpace.Opens SchwarzschildSource.Coord :=
  ⟨SchwarzschildSource.sourceDomain, C2Kruskal.efDomain_open⟩

abbrev EFSource := ↥efSourceOpen

/-- Ambient admissibility predicate class for `C⁰` Lorentzian extensions (e.g. connected
Hausdorff 4-dimensional smooth manifolds equipped with a `C⁰` Lorentzian metric in Sbierski's
Definition 2.15 and Theorem 4.9). Parameterizing extensions by `Admissible` ensures the
inextendibility hypothesis on `SbierskiTarget` is genuinely non-vacuous. -/
abbrev AmbientAdmissibility :=
  ∀ (A : Type) [TopologicalSpace A] [ChartedSpace (ModelProd E2 E2) A],
    (∀ y : A, TangentSpace ProductModel y → TangentSpace ProductModel y → ℝ) → Prop

/-- A proper `C⁰` isometric extension of a smooth Lorentzian manifold `(X, I_X, gX)` into a
connected, Hausdorff, smooth 4-manifold `(Ambient, ProductModel, gA)` satisfying `Admissible`
(matching Sbierski 2018, Definition 2.15): a smooth (`C^∞`) open embedding `embed : X → Ambient`
onto a proper open subset whose ACTUAL manifold differential `mfderiv I_X ProductModel embed x`
pulls `gA` back to `gX` at every point `x : X`. Binding the pullback directly to `mfderiv`
rules out arbitrary pointwise fiber rescalings unrelated to the derivative of `embed`. -/
structure ProperC0IsometricExtension (Admissible : AmbientAdmissibility)
    {E_X H_X : Type} [NormedAddCommGroup E_X] [NormedSpace ℝ E_X]
    [TopologicalSpace H_X] (I_X : ModelWithCorners ℝ E_X H_X)
    (X : Type) [TopologicalSpace X] [ChartedSpace H_X X]
    (gX : ∀ x : X, TangentSpace I_X x → TangentSpace I_X x → ℝ) where
  Ambient : Type
  ambTop : TopologicalSpace Ambient
  ambCharted : letI := ambTop; ChartedSpace (ModelProd E2 E2) Ambient
  ambSmooth : letI := ambTop; letI := ambCharted; IsManifold ProductModel ∞ Ambient
  connected : letI := ambTop; ConnectedSpace Ambient
  t2 : letI := ambTop; T2Space Ambient
  embed : X → Ambient
  embed_smooth : letI := ambTop; letI := ambCharted; ContMDiff I_X ProductModel ∞ embed
  openEmbedding : letI := ambTop; IsOpenEmbedding embed
  proper : Set.range embed ≠ Set.univ
  gA : letI := ambTop; letI := ambCharted;
    ∀ y : Ambient, TangentSpace ProductModel y → TangentSpace ProductModel y → ℝ
  admissible : letI := ambTop; letI := ambCharted; Admissible Ambient gA
  isometry : letI := ambTop; letI := ambCharted;
    ∀ (x : X) (u v : TangentSpace I_X x),
      gA (embed x) (mfderiv I_X ProductModel embed x u)
        (mfderiv I_X ProductModel embed x v) = gX x u v

/-- Functorial transport of any proper derivative-bound `C⁰` isometric extension of
`C2GlobalSphere.FullTarget` back to a proper derivative-bound `C⁰` isometric extension of
`SbierskiTarget` via our proved global analytic diffeomorphism `kruskalToSbierskiHomeomorph.symm`
and the manifold chain rule `mfderiv_comp_apply`, preserving `Ambient`, its smooth atlas,
connectedness, Hausdorffness, and `Admissible` verbatim. -/
def transportExtensionToSbierski (Admissible : AmbientAdmissibility) (M : ℝ) (hM : 0 < M)
    (ext : ProperC0IsometricExtension Admissible ProductModel FullTarget
      (fullTargetMetric M hM)) :
    ProperC0IsometricExtension Admissible ProductModel SbierskiTarget
      (sbierskiTargetMetric M hM) where
  Ambient := ext.Ambient
  ambTop := ext.ambTop
  ambCharted := ext.ambCharted
  ambSmooth := ext.ambSmooth
  connected := ext.connected
  t2 := ext.t2
  embed := ext.embed ∘ kruskalToSbierskiHomeomorph.symm
  embed_smooth := by
    letI : TopologicalSpace ext.Ambient := ext.ambTop
    letI : ChartedSpace (ModelProd E2 E2) ext.Ambient := ext.ambCharted
    exact ext.embed_smooth.comp sbierskiToKruskalHomeomorph_smooth
  openEmbedding := by
    letI : TopologicalSpace ext.Ambient := ext.ambTop
    exact ext.openEmbedding.comp kruskalToSbierskiHomeomorph.symm.isOpenEmbedding
  proper := by
    rw [Set.range_comp, kruskalToSbierskiHomeomorph.symm.surjective.range_eq, Set.image_univ]
    exact ext.proper
  gA := ext.gA
  admissible := ext.admissible
  isometry := by
    letI : TopologicalSpace ext.Ambient := ext.ambTop
    letI : ChartedSpace (ModelProd E2 E2) ext.Ambient := ext.ambCharted
    intro z u v
    have hφ : MDifferentiableAt ProductModel ProductModel kruskalToSbierskiHomeomorph.symm z :=
      sbierskiToKruskalHomeomorph_smooth.mdifferentiable (by simp) z
    have hemb : MDifferentiableAt ProductModel ProductModel ext.embed
        (kruskalToSbierskiHomeomorph.symm z) :=
      ext.embed_smooth.mdifferentiable (by simp) (kruskalToSbierskiHomeomorph.symm z)
    change ext.gA (ext.embed (kruskalToSbierskiHomeomorph.symm z))
      (mfderiv ProductModel ProductModel (ext.embed ∘ kruskalToSbierskiHomeomorph.symm) z u)
      (mfderiv ProductModel ProductModel (ext.embed ∘ kruskalToSbierskiHomeomorph.symm) z v) =
      sbierskiTargetMetric M hM z u v
    rw [mfderiv_comp_apply z hemb hφ u, mfderiv_comp_apply z hemb hφ v]
    rw [ext.isometry]
    unfold fullTargetMetric sbierskiTargetMetric
    rw [sbierskiToKruskalHomeomorph_mfderiv z u, sbierskiToKruskalHomeomorph_mfderiv z v]
    exact sbierskiToKruskal_metric_isometry M hM z.val
      (actualProductTangentEquiv z.val u) (actualProductTangentEquiv z.val v)

/-- **Conditional `prop:stationary` (i) `C⁰`-inextendibility return:**
For any ambient `C⁰`-Lorentzian admissibility predicate `Admissible` (such as Sbierski's
connected Hausdorff `C⁰`-Lorentzian 4-manifold class), if `SbierskiTarget` admits no proper
smooth-embedding `Admissible` `C⁰` isometric extension (Sbierski 2018, Definition 2.15 and
Theorem 4.9), then the matched Schwarzschild--Kruskal carrier `C2GlobalSphere.FullTarget`
admits none either. -/
theorem kruskal_C0_inextendible_of_sbierski (Admissible : AmbientAdmissibility)
    (M : ℝ) (hM : 0 < M)
    (hSbierski : IsEmpty (ProperC0IsometricExtension Admissible ProductModel SbierskiTarget
      (sbierskiTargetMetric M hM))) :
    IsEmpty (ProperC0IsometricExtension Admissible ProductModel FullTarget
      (fullTargetMetric M hM)) :=
  ⟨fun ext => hSbierski.false (transportExtensionToSbierski Admissible M hM ext)⟩

/-- `C2GlobalSphere.FullTarget` (`{U * V < 1} × S²`) is path-connected (hence connected)
and Hausdorff: `{U * V < 1}` is star-convex from `(0, 0)` and `S²` is path-connected. -/
theorem fullTarget_connected_and_t2 : ConnectedSpace FullTarget ∧ T2Space FullTarget := by
  refine ⟨?_, inferInstance⟩
  let base : FullTarget := fullTargetBifurcation north
  have hS_pc : IsPathConnected (Metric.sphere (0 : E3) 1) := by
    apply isPathConnected_sphere
    · rw [← Module.finrank_eq_rank]
      have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
      rw [hdim]
      norm_num
    · norm_num
  have hjoined : ∀ x : FullTarget, Joined base x := by
    intro x
    obtain ⟨γS, hγS⟩ := hS_pc.joinedIn (north : E3) north.property (x.val.2 : E3) x.val.2.property
    -- First connect ((0,0), north) to ((0,0), x.val.2) along S², then radially scale (0,0) to x.val.1
    let p1 : Path base (fullTargetBifurcation x.val.2) :=
      { toFun := fun t => ⟨(angles 0 0, ⟨γS t, hγS t⟩), by
          change (0 : ℝ) * 0 < 1; norm_num⟩
        continuous_toFun := by
          apply Continuous.subtype_mk
          exact continuous_const.prodMk (γS.continuous.subtype_mk _)
        source' := by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · exact Subtype.ext γS.source
        target' := by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · exact Subtype.ext γS.target }
    let p2 : Path (fullTargetBifurcation x.val.2) x :=
      { toFun := fun t => ⟨((t : ℝ) • x.val.1, x.val.2), by
          change ((t : ℝ) * x.val.1 0) * ((t : ℝ) * x.val.1 1) < 1
          have hmul : ((t : ℝ) * x.val.1 0) * ((t : ℝ) * x.val.1 1) =
              (t : ℝ) ^ 2 * (x.val.1 0 * x.val.1 1) := by ring
          rw [hmul]
          have ht0 : 0 ≤ (t : ℝ) := t.property.1
          have ht1 : (t : ℝ) ≤ 1 := t.property.2
          have ht2 : (t : ℝ) ^ 2 ≤ 1 := by nlinarith
          have hlt : x.val.1 0 * x.val.1 1 < 1 := x.property
          by_cases hneg : x.val.1 0 * x.val.1 1 ≤ 0
          · have hle : (t : ℝ) ^ 2 * (x.val.1 0 * x.val.1 1) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg
            linarith
          · have hpos : 0 < x.val.1 0 * x.val.1 1 := lt_of_not_ge hneg
            have hle : (t : ℝ) ^ 2 * (x.val.1 0 * x.val.1 1) ≤ 1 * (x.val.1 0 * x.val.1 1) :=
              mul_le_mul_of_nonneg_right ht2 hpos.le
            linarith⟩
        continuous_toFun := by
          apply Continuous.subtype_mk
          exact ((continuous_subtype_val.smul continuous_const).prodMk continuous_const)
        source' := by
          apply Subtype.ext; apply Prod.ext
          · ext i; fin_cases i <;> simp [fullTargetBifurcation, bifurcationSphere, angles]
          · rfl
        target' := by
          apply Subtype.ext; apply Prod.ext
          · simp
          · rfl }
    exact ⟨p1.trans p2⟩
  have hpc : PathConnectedSpace FullTarget :=
    ⟨⟨base⟩, fun a b => (hjoined a).symm.trans (hjoined b)⟩
  exact hpc.connectedSpace

/-- **Scope control (non-vacuity of derivative-bound `ProperC0IsometricExtension`):**
For any `Admissible` class containing `FullTarget` (e.g. smooth/analytic Lorentzian 4-manifolds),
the sampled Eddington--Finkelstein window `EFSource` (`SchwarzschildSource.sourceDomain`) DOES
admit a proper smooth (`C^∞`) connected Hausdorff `Admissible` `C⁰` isometric extension into
`FullTarget` whose metric pullback holds via the ACTUAL manifold differential `mfderiv`,
witnessing that the bifurcation sphere and full horizon are essential for `C⁰`-inextendibility. -/
theorem ef_window_admits_proper_C0_isometric_extension (Admissible : AmbientAdmissibility)
    (M : ℝ) (hM : 0 < M)
    (hFull : Admissible FullTarget (fullTargetMetric M hM)) :
    Nonempty (ProperC0IsometricExtension Admissible
      𝓘(ℝ, SchwarzschildSource.Coord) EFSource
      (fun x u v => Calibration.pairing M x.val u v)) := by
  let emb : EFSource → FullTarget :=
    fun x => SchwarzschildSource.targetPoint M hM x.val x.property
  have htoGlobal_smooth : ContMDiff 𝓘(ℝ, SchwarzschildSource.Coord) ProductModel ∞
      (SchwarzschildSource.toGlobal M) := by
    have heq : SchwarzschildSource.toGlobal M = fun x =>
        (C2GlobalSphere.radialCoordinates (C2Kruskal.efToK M x),
          C2GlobalSphere.eulerMap (C2GlobalSphere.angularCoordinates (C2Kruskal.efToK M x))) := by
      funext x
      unfold SchwarzschildSource.toGlobal C2GlobalSphere.oldToProduct
      rw [C2GlobalSphere.radialCoordinates_apply, C2GlobalSphere.angularCoordinates_apply]
    rw [heq]
    have hK : ContMDiff 𝓘(ℝ, SchwarzschildSource.Coord) 𝓘(ℝ, C2Kruskal.Coord) ∞
        (C2Kruskal.efToK M) := (C2Kruskal.efToK_smooth M).contMDiff
    have h1 : ContMDiff 𝓘(ℝ, SchwarzschildSource.Coord) 𝓘(ℝ, E2) ∞
        (fun x => C2GlobalSphere.radialCoordinates (C2Kruskal.efToK M x)) :=
      C2GlobalSphere.radialCoordinates.contDiff.contMDiff.comp hK
    have h2 : ContMDiff 𝓘(ℝ, SchwarzschildSource.Coord) (𝓡 2) ∞
        (fun x => C2GlobalSphere.eulerMap
          (C2GlobalSphere.angularCoordinates (C2Kruskal.efToK M x))) :=
      C2GlobalSphere.eulerMap_smooth.comp
        (C2GlobalSphere.angularCoordinates.contDiff.contMDiff.comp hK)
    exact h1.prodMk h2
  have hemb_smooth : ContMDiff 𝓘(ℝ, SchwarzschildSource.Coord) ProductModel ∞ emb :=
    contMDiff_into_opens (htoGlobal_smooth.comp contMDiff_subtype_val)
  have hemb_mfderiv : ∀ (x : EFSource) (u : SchwarzschildSource.Coord),
      actualProductTangentEquiv (emb x).val
        (mfderiv 𝓘(ℝ, SchwarzschildSource.Coord) ProductModel emb x u) =
        SchwarzschildSource.targetTangent M x.val u := by
    intro x u
    have hval_full := opens_val_hasMFDerivAt ProductModel productOpen (emb x)
    have hval_ef := opens_val_hasMFDerivAt 𝓘(ℝ, SchwarzschildSource.Coord) efSourceOpen x
    have hemb_d : MDifferentiableAt 𝓘(ℝ, SchwarzschildSource.Coord) ProductModel emb x :=
      hemb_smooth.mdifferentiable (by simp) x
    have htoG_d : MDifferentiableAt 𝓘(ℝ, SchwarzschildSource.Coord) ProductModel
        (SchwarzschildSource.toGlobal M) x.val :=
      htoGlobal_smooth.mdifferentiable (by simp) x.val
    have hcomm1 : (Subtype.val : FullTarget → ProductSpace) ∘ emb =
        SchwarzschildSource.toGlobal M ∘ (Subtype.val : EFSource → SchwarzschildSource.Coord) := rfl
    have hcomm2 : C2KerrHorizonTransition.Actual.nativeEmbed ∘ SchwarzschildSource.toGlobal M =
        SchwarzschildSource.targetAmbient M := by
      funext y
      exact C2GlobalSphere.oldToProduct_actual_ambient (C2Kruskal.efToK M y)
    have hmf : mfderiv 𝓘(ℝ, SchwarzschildSource.Coord) ProductModel emb x u =
        mfderiv 𝓘(ℝ, SchwarzschildSource.Coord) ProductModel
          (SchwarzschildSource.toGlobal M) x.val u := by
      calc
        mfderiv 𝓘(ℝ, SchwarzschildSource.Coord) ProductModel emb x u
            = mfderiv ProductModel ProductModel (Subtype.val : FullTarget → ProductSpace) (emb x)
                (mfderiv 𝓘(ℝ, SchwarzschildSource.Coord) ProductModel emb x u) :=
              (opens_val_mfderiv ProductModel productOpen _ _).symm
        _ = mfderiv 𝓘(ℝ, SchwarzschildSource.Coord) ProductModel
              ((Subtype.val : FullTarget → ProductSpace) ∘ emb) x u :=
              (mfderiv_comp_apply x hval_full.mdifferentiableAt hemb_d u).symm
        _ = mfderiv 𝓘(ℝ, SchwarzschildSource.Coord) ProductModel
              (SchwarzschildSource.toGlobal M ∘
                (Subtype.val : EFSource → SchwarzschildSource.Coord)) x u := by
              rw [hcomm1]
        _ = mfderiv 𝓘(ℝ, SchwarzschildSource.Coord) ProductModel
              (SchwarzschildSource.toGlobal M) x.val
              (mfderiv 𝓘(ℝ, SchwarzschildSource.Coord) 𝓘(ℝ, SchwarzschildSource.Coord)
                (Subtype.val : EFSource → SchwarzschildSource.Coord) x u) :=
              mfderiv_comp_apply x htoG_d hval_ef.mdifferentiableAt u
        _ = mfderiv 𝓘(ℝ, SchwarzschildSource.Coord) ProductModel
              (SchwarzschildSource.toGlobal M) x.val u := by
              rw [opens_val_mfderiv 𝓘(ℝ, SchwarzschildSource.Coord) efSourceOpen x u]
    rw [hmf]
    apply C2KerrHorizonTransition.Actual.fiberEmbed_injective (SchwarzschildSource.toGlobal M x.val)
    calc
      C2KerrHorizonTransition.Actual.fiberEmbed (SchwarzschildSource.toGlobal M x.val)
          (actualProductTangentEquiv (SchwarzschildSource.toGlobal M x.val)
            (mfderiv 𝓘(ℝ, SchwarzschildSource.Coord) ProductModel
              (SchwarzschildSource.toGlobal M) x.val u))
          = mfderiv ProductModel 𝓘(ℝ, C2KerrHorizonTransition.Actual.Ambient)
              C2KerrHorizonTransition.Actual.nativeEmbed (SchwarzschildSource.toGlobal M x.val)
              (mfderiv 𝓘(ℝ, SchwarzschildSource.Coord) ProductModel
                (SchwarzschildSource.toGlobal M) x.val u) :=
            (C2KerrHorizonTransition.Actual.nativeEmbed_actual_derivative _ _).symm
      _ = mfderiv 𝓘(ℝ, SchwarzschildSource.Coord) 𝓘(ℝ, C2KerrHorizonTransition.Actual.Ambient)
            (C2KerrHorizonTransition.Actual.nativeEmbed ∘ SchwarzschildSource.toGlobal M) x.val u :=
            (mfderiv_comp_apply x.val
              (C2KerrHorizonTransition.Actual.nativeEmbed_hasMFDerivAt _).mdifferentiableAt htoG_d u).symm
      _ = mfderiv 𝓘(ℝ, SchwarzschildSource.Coord) 𝓘(ℝ, C2KerrHorizonTransition.Actual.Ambient)
            (SchwarzschildSource.targetAmbient M) x.val u := by
            rw [hcomm2]
      _ = fderiv ℝ (SchwarzschildSource.targetAmbient M) x.val u := by
            rw [mfderiv_eq_fderiv]
            rfl
      _ = C2KerrHorizonTransition.Actual.fiberEmbed (SchwarzschildSource.toGlobal M x.val)
            (SchwarzschildSource.targetTangent M x.val u) :=
            SchwarzschildSource.actual_tangent M hM x.val u
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    apply Subtype.ext
    exact SchwarzschildSource.chart_injective M hM x.property y.property
      (congrArg Subtype.val hxy)
  have hemb_cont : Continuous emb := hemb_smooth.continuous
  -- Explicit inverse on the open positive-V + Euler-regular range
  let eulerImage : Set Sphere :=
    {p : Sphere | ¬((p : E3) 0 ≤ 0 ∧ (p : E3) 1 = 0)}
  have heulerImage_open : IsOpen eulerImage := by
    have h0 : Continuous (fun p : Sphere => (p : E3) 0) :=
      (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val)
    have h1 : Continuous (fun p : Sphere => (p : E3) 1) :=
      (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val)
    exact ((isClosed_le h0 continuous_const).inter (isClosed_eq h1 continuous_const)).isOpen_compl
  let openRange : Set FullTarget :=
    {z : FullTarget | 0 < z.val.1 1 ∧ z.val.2 ∈ eulerImage}
  have hopenRange : IsOpen openRange := by
    have hV : Continuous (fun z : FullTarget => z.val.1 1) :=
      (angleProj 1).continuous.comp (continuous_fst.comp continuous_subtype_val)
    have hS : Continuous (fun z : FullTarget => z.val.2) :=
      continuous_snd.comp continuous_subtype_val
    exact (isOpen_lt continuous_const hV).inter (heulerImage_open.preimage hS)
  -- Explicit continuous inverse map from openRange to sourceDomain using Real.arccos / Complex.arg
  let invCoord : FullTarget → SchwarzschildSource.Coord := fun z =>
    ![4 * M * Real.log (z.val.1 1),
      productRadius M hM z.val,
      Real.arccos ((z.val.2 : E3) 2),
      Complex.arg ⟨(z.val.2 : E3) 0, (z.val.2 : E3) 1⟩]
  have hinv_mem : ∀ z ∈ openRange, invCoord z ∈ SchwarzschildSource.sourceDomain := by
    intro z hz
    have hrad : 0 < productRadius M hM z.val := productRadius_positive M hM z.property
    have hnorm : ((z.val.2 : E3) 0) ^ 2 + ((z.val.2 : E3) 1) ^ 2 + ((z.val.2 : E3) 2) ^ 2 = 1 := by
      have hn := norm_eq_of_mem_sphere z.val.2
      have hsq : ‖(z.val.2 : E3)‖ ^ 2 = 1 := by rw [hn]; norm_num
      have hv : ‖(z.val.2 : E3)‖ ^ 2 =
          ((z.val.2 : E3) 0) ^ 2 + ((z.val.2 : E3) 1) ^ 2 + ((z.val.2 : E3) 2) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, C2KerrHorizonTransition.inner_coordinates]
        ring
      linarith
    have hxy_ne : ¬((z.val.2 : E3) 0 = 0 ∧ (z.val.2 : E3) 1 = 0) := by
      rintro ⟨h0, h1⟩
      exact hz.2 ⟨by linarith, h1⟩
    have hxy_pos : 0 < ((z.val.2 : E3) 0) ^ 2 + ((z.val.2 : E3) 1) ^ 2 := by
      rcases not_and_or.mp hxy_ne with h0 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    have hz_abs : |(z.val.2 : E3) 2| < 1 := by
      have hsq : ((z.val.2 : E3) 2) ^ 2 < 1 := by linarith
      exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    have htheta : Real.arccos ((z.val.2 : E3) 2) ∈ Set.Ioo (0 : ℝ) Real.pi := by
      constructor
      · exact Real.arccos_pos.mpr (abs_lt.mp hz_abs).2
      · exact Real.arccos_lt_pi.mpr (abs_lt.mp hz_abs).1
    have hphi : Complex.arg ⟨(z.val.2 : E3) 0, (z.val.2 : E3) 1⟩ ∈ Set.Ioo (-Real.pi) Real.pi := by
      have hle := Complex.neg_pi_lt_arg ⟨(z.val.2 : E3) 0, (z.val.2 : E3) 1⟩
      have hge := Complex.arg_le_pi ⟨(z.val.2 : E3) 0, (z.val.2 : E3) 1⟩
      refine ⟨hle, lt_of_le_of_ne hge ?_⟩
      intro hpi
      have harg := Complex.arg_eq_pi_iff.mp hpi
      exact hz.2 ⟨le_of_lt harg.1, harg.2⟩
    refine ⟨hrad, ?_⟩
    exact ⟨htheta, hphi⟩
  have hinv_right : ∀ z ∈ openRange, SchwarzschildSource.toGlobal M (invCoord z) = z.val := by
    intro z hz
    have hV : 0 < z.val.1 1 := hz.1
    have hrad : 0 < productRadius M hM z.val := productRadius_positive M hM z.property
    have hF : C2Kruskal.radialF M (productRadius M hM z.val) = z.val.1 0 * z.val.1 1 :=
      (C2Kruskal.radius_spec M hM z.property).2
    have hnorm : ((z.val.2 : E3) 0) ^ 2 + ((z.val.2 : E3) 1) ^ 2 + ((z.val.2 : E3) 2) ^ 2 = 1 := by
      have hn := norm_eq_of_mem_sphere z.val.2
      have hsq : ‖(z.val.2 : E3)‖ ^ 2 = 1 := by rw [hn]; norm_num
      have hv : ‖(z.val.2 : E3)‖ ^ 2 =
          ((z.val.2 : E3) 0) ^ 2 + ((z.val.2 : E3) 1) ^ 2 + ((z.val.2 : E3) 2) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, C2KerrHorizonTransition.inner_coordinates]
        ring
      linarith
    have hz_le : -1 ≤ (z.val.2 : E3) 2 ∧ (z.val.2 : E3) 2 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg ((z.val.2 : E3) 0), sq_nonneg ((z.val.2 : E3) 1)]
    let w : ℂ := ⟨(z.val.2 : E3) 0, (z.val.2 : E3) 1⟩
    have hw_norm_sq : ‖w‖ ^ 2 = 1 - ((z.val.2 : E3) 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change (z.val.2 : E3) 0 * (z.val.2 : E3) 0 + (z.val.2 : E3) 1 * (z.val.2 : E3) 1 = _
      linarith
    have hw_norm : ‖w‖ = Real.sin (Real.arccos ((z.val.2 : E3) 2)) := by
      rw [Real.sin_arccos]
      rw [← hw_norm_sq, Real.sqrt_sq (norm_nonneg w)]
    apply Prod.ext
    · ext i
      fin_cases i
      · change C2Kruskal.radialF M (productRadius M hM z.val) *
            Real.exp (-(4 * M * Real.log (z.val.1 1) / (4 * M))) = z.val.1 0
        have h4M : 4 * M ≠ 0 := by positivity
        have hdiv : 4 * M * Real.log (z.val.1 1) / (4 * M) = Real.log (z.val.1 1) := by
          field_simp [h4M]
        rw [hF, hdiv, Real.exp_neg, Real.exp_log hV]
        field_simp [ne_of_gt hV]
      · change Real.exp (4 * M * Real.log (z.val.1 1) / (4 * M)) = z.val.1 1
        have h4M : 4 * M ≠ 0 := by positivity
        have hdiv : 4 * M * Real.log (z.val.1 1) / (4 * M) = Real.log (z.val.1 1) := by
          field_simp [h4M]
        rw [hdiv, Real.exp_log hV]
    · apply Subtype.ext
      ext i
      fin_cases i
      · change Real.sin (Real.arccos ((z.val.2 : E3) 2)) * Real.cos (Complex.arg w) = (z.val.2 : E3) 0
        rw [← hw_norm]
        exact Complex.norm_mul_cos_arg w
      · change Real.sin (Real.arccos ((z.val.2 : E3) 2)) * Real.sin (Complex.arg w) = (z.val.2 : E3) 1
        rw [← hw_norm]
        exact Complex.norm_mul_sin_arg w
      · change Real.cos (Real.arccos ((z.val.2 : E3) 2)) = (z.val.2 : E3) 2
        exact Real.cos_arccos hz_le.1 hz_le.2
  have hrange : Set.range emb = openRange := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨SchwarzschildSource.positive_V M hM x.val x.property, ?_⟩
      rintro ⟨h0, h1⟩
      have hsin_theta : 0 < Real.sin (x.val 2) := C2Kruskal.angular_sin_positive x.property.2
      have hsin_zero : Real.sin (x.val 2) * Real.sin (x.val 3) = 0 := h1
      have hsin_phi : Real.sin (x.val 3) = 0 :=
        (mul_eq_zero.mp hsin_zero).resolve_left (ne_of_gt hsin_theta)
      have hphi_zero : x.val 3 = 0 := by
        have hlt := x.property.2.2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have hneg' : Real.sin (x.val 3) < 0 := by
            have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by linarith [hlt.1])
            rw [Real.sin_neg] at this
            linarith
          linarith
        · have hpos' := Real.sin_pos_of_pos_of_lt_pi hpos hlt.2
          linarith
      have hcos_pos : 0 < Real.sin (x.val 2) * Real.cos (x.val 3) := by
        rw [hphi_zero, Real.cos_zero, mul_one]
        exact hsin_theta
      exact not_lt_of_ge h0 hcos_pos
    · intro hz
      refine ⟨⟨invCoord z, hinv_mem z hz⟩, Subtype.ext (hinv_right z hz)⟩
  have hinv_cont : ContinuousOn invCoord openRange := by
    have hS_e3 : Continuous (fun y : FullTarget => (y.val.2 : E3)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · have hV : ContinuousOn (fun z : FullTarget => z.val.1 1) openRange :=
        ((angleProj 1).continuous.comp
          (continuous_fst.comp continuous_subtype_val)).continuousOn
      exact continuousOn_const.mul (hV.log (fun z hz => ne_of_gt hz.1))
    · have hprod : ContinuousOn (fun z : FullTarget => z.val.1 0 * z.val.1 1) openRange :=
        (((angleProj 0).continuous.comp (continuous_fst.comp continuous_subtype_val)).mul
          ((angleProj 1).continuous.comp (continuous_fst.comp continuous_subtype_val))).continuousOn
      have hrad_c : ContinuousOn (C2Kruskal.radius M hM) (Iio 1) :=
        (C2Kruskal.radius_smooth M hM).continuousOn
      exact hrad_c.comp hprod (fun z _ => z.property)
    · have hz2 : Continuous (fun z : FullTarget => (z.val.2 : E3) 2) :=
        (continuous_apply 2).comp
          ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp hS_e3)
      exact (Real.continuous_arccos.comp hz2).continuousOn
    · intro z hz
      have hw_cont : Continuous (fun y : FullTarget =>
          (⟨(y.val.2 : E3) 0, (y.val.2 : E3) 1⟩ : ℂ)) := by
        have h0 : Continuous (fun y : FullTarget => (y.val.2 : E3) 0) :=
          (continuous_apply 0).comp
            ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp hS_e3)
        have h1 : Continuous (fun y : FullTarget => (y.val.2 : E3) 1) :=
          (continuous_apply 1).comp
            ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp hS_e3)
        have heq : (fun y : FullTarget => (⟨(y.val.2 : E3) 0, (y.val.2 : E3) 1⟩ : ℂ)) =
            (fun y : FullTarget => ((y.val.2 : E3) 0 : ℂ) + ((y.val.2 : E3) 1 : ℂ) * Complex.I) := by
          funext y
          apply Complex.ext <;> simp
        rw [heq]
        exact (Complex.continuous_ofReal.comp h0).add
          ((Complex.continuous_ofReal.comp h1).mul continuous_const)
      have harg_at : ContinuousAt Complex.arg ⟨(z.val.2 : E3) 0, (z.val.2 : E3) 1⟩ := by
        apply Complex.continuousAt_arg
        by_contra h
        rw [Complex.mem_slitPlane_iff] at h
        push_neg at h
        exact hz.2 ⟨h.1, h.2⟩
      exact (ContinuousAt.comp
        (f := fun y : FullTarget => (⟨(y.val.2 : E3) 0, (y.val.2 : E3) 1⟩ : ℂ))
        (g := Complex.arg) harg_at (hw_cont.continuousAt (x := z))).continuousWithinAt
  have hemb_open : IsOpenEmbedding emb := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hemb_cont hemb_inj ?_
    intro U hU
    have hpre : emb '' U = openRange ∩ {z : FullTarget | invCoord z ∈ Subtype.val '' U} := by
      ext z
      constructor
      · rintro ⟨x, hxU, rfl⟩
        have hzmem : emb x ∈ openRange := by rw [← hrange]; exact ⟨x, rfl⟩
        refine ⟨hzmem, ?_⟩
        have hleft : invCoord (emb x) = x.val := by
          have h1 : emb ⟨invCoord (emb x), hinv_mem (emb x) hzmem⟩ = emb x :=
            Subtype.ext (hinv_right (emb x) hzmem)
          exact congrArg Subtype.val (hemb_inj h1)
        change invCoord (emb x) ∈ Subtype.val '' U
        rw [hleft]
        exact ⟨x, hxU, rfl⟩
      · rintro ⟨hzmem, x, hxU, hxeq⟩
        refine ⟨x, hxU, ?_⟩
        have h1 : emb ⟨invCoord z, hinv_mem z hzmem⟩ = z :=
          Subtype.ext (hinv_right z hzmem)
        have h2 : (⟨invCoord z, hinv_mem z hzmem⟩ : ↥SchwarzschildSource.sourceDomain) = x :=
          Subtype.ext hxeq.symm
        rw [← h2]
        exact h1
    rw [hpre]
    have hUopen : IsOpen (Subtype.val '' U) :=
      IsOpen.isOpenMap_subtype_val C2Kruskal.efDomain_open U hU
    exact hinv_cont.isOpen_inter_preimage hopenRange hUopen
  have hproper : Set.range emb ≠ Set.univ := by
    intro huniv
    have hmem : fullTargetBifurcation north ∈ Set.range emb := by
      rw [huniv]; trivial
    rcases hmem with ⟨x, hx⟩
    exact SchwarzschildSource.excludes_bifurcation M hM x.val x.property north hx
  exact ⟨{
    Ambient := FullTarget
    ambTop := inferInstance
    ambCharted := inferInstance
    ambSmooth := fullTarget_is_analytic_manifold.of_le le_top
    connected := fullTarget_connected_and_t2.1
    t2 := fullTarget_connected_and_t2.2
    embed := emb
    embed_smooth := hemb_smooth
    openEmbedding := hemb_open
    proper := hproper
    gA := fullTargetMetric M hM
    admissible := hFull
    isometry := fun x u v => by
      unfold fullTargetMetric
      rw [hemb_mfderiv x u, hemb_mfderiv x v]
      exact SchwarzschildSource.full_metric_return M hM x.val u v x.property
  }⟩

end SchwarzschildSbierski


/-! ============================================================================
    PART (ii): FULL SIGNED-RADIUS KERR CARRIER (0 < |a| < M)
    ============================================================================ -/

section FullSignedRadiusKerr

open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2CarterRegularEF C2CarterRegularEF.Patches C2KerrCornerAttachment
open C2KerrAttachedHausdorff C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
open C2KerrAttachedFutureCone C2KerrAttachedGlobalOrientation C2KerrAttachedRadius
open C2KerrAllChartLocalConnection

/-! ### Section 2.1: Two Global Kerr Curvature Invariants and Ring-Singularity Exclusion -/

/-- The Kerr Boyer--Lindquist metric factor `Σ = r² + a² z²` on `ℝ × ℝ`, where `z = cos θ`. -/
def kerrSigmaCoord (a r z : ℝ) : ℝ :=
  r ^ 2 + a ^ 2 * z ^ 2

/-- The Kerr Boyer--Lindquist metric factor `Σ = r² + a² cos²θ = r² + a² z²` on all of `ℝ × S²`,
valid for negative `r`, off-ring `r = 0`, and both poles. -/
def kerrSigma (a r : ℝ) (p : Sphere) : ℝ :=
  kerrSigmaCoord a r ((p : E3) 2)

/-- Coordinate form of the Kerr Kretschmann scalar `K = Re(48 M² / (r - i a z)⁶)`. -/
def kerrKretschmannCoord (M a r z : ℝ) : ℝ :=
  let y := a * z;
  48 * M ^ 2 * (r ^ 6 - 15 * r ^ 4 * y ^ 2 + 15 * r ^ 2 * y ^ 4 - y ^ 6) /
    (kerrSigmaCoord a r z) ^ 6

/-- Coordinate form of the Kerr dual Weyl contraction `*K = -Im(48 M² / (r - i a z)⁶)`. -/
def kerrDualKretschmannCoord (M a r z : ℝ) : ℝ :=
  let y := a * z;
  -(48 * M ^ 2 * (6 * r ^ 5 * y - 20 * r ^ 3 * y ^ 3 + 6 * r * y ^ 5) /
    (kerrSigmaCoord a r z) ^ 6)

/-- Explicit rational expression for the Kerr Kretschmann scalar
`K = Re(48 M² / (r - i a z)⁶)` on the regular signed-radius carrier `Σ > 0`.
On the equator `z = 0`, `kerr_equator_matches_jet_scalar` proves literal equality with the
mechanized 2-jet contraction `C2KerrRingCurvature.equatorialJetScalar`; the full off-equator
identification with the 4D Riemann contraction `R_{abcd} R^{abcd}` of `signedKerr` belongs
to the external/written dependency record. -/
def kerrKretschmann (M a r : ℝ) (p : Sphere) : ℝ :=
  kerrKretschmannCoord M a r ((p : E3) 2)

/-- Explicit rational expression for the Kerr dual Weyl / Chern--Pontryagin contraction
`*K = -Im(48 M² / (r - i a z)⁶)` on `Σ > 0`. On the equator `z = 0`, it vanishes identically
(`kerr_equator_matches_jet_scalar`); the full off-equator identification with the 4D dual
Weyl contraction `*R_{abcd} R^{abcd}` of `signedKerr` belongs to the external/written
dependency record. -/
def kerrDualKretschmann (M a r : ℝ) (p : Sphere) : ℝ :=
  kerrDualKretschmannCoord M a r ((p : E3) 2)

theorem kerr_two_invariant_identity_coord (M a r z : ℝ) (hS : 0 < kerrSigmaCoord a r z) :
    (kerrKretschmannCoord M a r z) ^ 2 + (kerrDualKretschmannCoord M a r z) ^ 2 =
      (48 * M ^ 2) ^ 2 / (kerrSigmaCoord a r z) ^ 6 := by
  unfold kerrKretschmannCoord kerrDualKretschmannCoord kerrSigmaCoord at *
  dsimp only
  have hsq : a ^ 2 * z ^ 2 = (a * z) ^ 2 := by ring
  rw [hsq] at hS ⊢
  generalize a * z = y at hS ⊢
  have hSne : r ^ 2 + y ^ 2 ≠ 0 := ne_of_gt hS
  field_simp [hSne]
  ring

/-- **Exact two-invariant algebraic identity:**
`K² + (*K)² = (48 M²)² / Σ⁶` at every regular Kerr point (arbitrary signed `r`, arbitrary `p ∈ S²`).
This is the direction-independent curvature identity that excludes approach to the ring
`Σ = r² + a² z² = 0`, whereas `K` alone vanishes along six nodal cones. -/
theorem kerr_two_invariant_identity (M a r : ℝ) (p : Sphere) (hS : 0 < kerrSigma a r p) :
    (kerrKretschmann M a r p) ^ 2 + (kerrDualKretschmann M a r p) ^ 2 =
      (48 * M ^ 2) ^ 2 / (kerrSigma a r p) ^ 6 :=
  kerr_two_invariant_identity_coord M a r ((p : E3) 2) hS

/-- Literal agreement of `kerrKretschmann` with the already-verified equatorial 2-jet contraction
`C2KerrRingCurvature.equatorialJetScalar` on the equator `z = 0`, for both signs `s = ±1` and
both positive and negative `r ≠ 0`. Note: this mechanized curvature-jet verification holds on
the equator `z = 0`; the full off-equator identification of both `kerrKretschmann` and
`kerrDualKretschmann` with the 4D curvature contractions of `signedKerr` is external to this
algebraic 2-jet check. -/
theorem kerr_equator_matches_jet_scalar (s M a r : ℝ) (hs : s ^ 2 = 1) (hr : r ≠ 0)
    (p : Sphere) (hp : (p : E3) 2 = 0) :
    kerrKretschmann M a r p = C2KerrRingCurvature.equatorialJetScalar s M a r ∧
      kerrDualKretschmann M a r p = 0 := by
  rw [C2KerrRingCurvature.equatorialJetScalar_eq s M a r hs hr]
  unfold kerrKretschmann kerrDualKretschmann kerrKretschmannCoord kerrDualKretschmannCoord
    kerrSigmaCoord
  rw [hp]
  constructor
  · field_simp [hr]
    ring
  · simp

/-- **Scope control (why Kretschmann alone is insufficient):**
Along the nodal locus `r = a * z`, `kerrKretschmann` vanishes identically all the way into
the ring singularity `Σ → 0⁺`, while `|kerrDualKretschmann| = 48 M² / Σ³` diverges. -/
theorem kerr_kretschmann_nodal_vanishing_control (M a : ℝ) (p : Sphere)
    (hS : 0 < kerrSigma a (a * (p : E3) 2) p) :
    kerrKretschmann M a (a * (p : E3) 2) p = 0 ∧
      |kerrDualKretschmann M a (a * (p : E3) 2) p| =
        48 * M ^ 2 / (kerrSigma a (a * (p : E3) 2) p) ^ 3 := by
  unfold kerrKretschmann kerrDualKretschmann kerrKretschmannCoord kerrDualKretschmannCoord
    kerrSigma kerrSigmaCoord at *
  dsimp only
  have hsq : a ^ 2 * ((p : E3) 2) ^ 2 = (a * (p : E3) 2) ^ 2 := by ring
  rw [hsq] at hS ⊢
  generalize a * (p : E3) 2 = y at hS ⊢
  have hSne : y ^ 2 + y ^ 2 ≠ 0 := ne_of_gt hS
  constructor
  · have hnum : y ^ 6 - 15 * y ^ 4 * y ^ 2 + 15 * y ^ 2 * y ^ 4 - y ^ 6 = 0 := by ring
    rw [hnum, mul_zero, zero_div]
  · have hsimp : -(48 * M ^ 2 * (6 * y ^ 5 * y - 20 * y ^ 3 * y ^ 3 + 6 * y * y ^ 5) /
        (y ^ 2 + y ^ 2) ^ 6) =
      48 * M ^ 2 / (y ^ 2 + y ^ 2) ^ 3 := by
      field_simp [hSne]
      ring
    rw [hsimp, abs_of_nonneg (by positivity)]

/-- Direction-independent ring-avoidance floor in `(r, z)` coordinates. -/
theorem kerr_ring_avoidance_of_bounded_invariants_coord (M a r z B : ℝ) (hM : 0 < M) (hB : 0 < B)
    (hS : 0 < kerrSigmaCoord a r z)
    (hbound : (kerrKretschmannCoord M a r z) ^ 2 + (kerrDualKretschmannCoord M a r z) ^ 2 ≤ B ^ 2) :
    48 * M ^ 2 / B ≤ (kerrSigmaCoord a r z) ^ 3 ∧
      (48 * M ^ 2 / B) ^ ((1 : ℝ) / 3) ≤ kerrSigmaCoord a r z := by
  rw [kerr_two_invariant_identity_coord M a r z hS] at hbound
  have hS6 : 0 < (kerrSigmaCoord a r z) ^ 6 := pow_pos hS 6
  have hmul : (48 * M ^ 2) ^ 2 ≤ B ^ 2 * (kerrSigmaCoord a r z) ^ 6 :=
    (div_le_iff₀ hS6).mp hbound
  have hsq : (48 * M ^ 2) ^ 2 ≤ (B * (kerrSigmaCoord a r z) ^ 3) ^ 2 := by
    simpa [mul_pow, ← pow_mul] using hmul
  have hlin : 48 * M ^ 2 ≤ B * (kerrSigmaCoord a r z) ^ 3 := by
    nlinarith [sq_nonneg (48 * M ^ 2), sq_nonneg (B * (kerrSigmaCoord a r z) ^ 3),
      mul_pos hB (pow_pos hS 3)]
  have hcube : 48 * M ^ 2 / B ≤ (kerrSigmaCoord a r z) ^ 3 := (div_le_iff₀ hB).mpr (by linarith)
  refine ⟨hcube, ?_⟩
  have hnonneg : 0 ≤ 48 * M ^ 2 / B := by positivity
  have hrpow := Real.rpow_le_rpow hnonneg hcube (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
  have hcancel : ((kerrSigmaCoord a r z) ^ 3) ^ ((1 : ℝ) / 3) = kerrSigmaCoord a r z := by
    rw [← Real.rpow_natCast (kerrSigmaCoord a r z) 3, ← Real.rpow_mul hS.le]
    norm_num
  rwa [hcancel] at hrpow

/-- **Direction-independent ring-avoidance floor:**
If both quadratic curvature contractions satisfy `K² + (*K)² ≤ B²` (`B > 0`), then
`Σ³ ≥ 48 M² / B` and `Σ ≥ (48 M² / B)^(1/3) > 0`, uniformly excluding approach to the ring
singularity from every direction and either radius sign. -/
theorem kerr_ring_avoidance_of_bounded_invariants (M a r B : ℝ) (hM : 0 < M) (hB : 0 < B)
    (p : Sphere) (hS : 0 < kerrSigma a r p)
    (hbound : (kerrKretschmann M a r p) ^ 2 + (kerrDualKretschmann M a r p) ^ 2 ≤ B ^ 2) :
    48 * M ^ 2 / B ≤ (kerrSigma a r p) ^ 3 ∧
      (48 * M ^ 2 / B) ^ ((1 : ℝ) / 3) ≤ kerrSigma a r p :=
  kerr_ring_avoidance_of_bounded_invariants_coord M a r ((p : E3) 2) B hM hB hS hbound

/-- Along ANY filter approaching the Kerr ring (`Σ → 0⁺`), `K² + (*K)² → +∞`. -/
theorem kerr_two_invariant_blowup_at_ring {α : Type*} (F : Filter α)
    (r : α → ℝ) (p : α → Sphere) (M a : ℝ) (hM : 0 < M)
    (hS : Tendsto (fun z => kerrSigma a (r z) (p z)) F (𝓝[>] (0 : ℝ))) :
    Tendsto (fun z => (kerrKretschmann M a (r z) (p z)) ^ 2 +
      (kerrDualKretschmann M a (r z) (p z)) ^ 2) F atTop := by
  have hSpos : ∀ᶠ z in F, 0 < kerrSigma a (r z) (p z) :=
    hS.eventually self_mem_nhdsWithin
  have hS6 : Tendsto (fun z => (kerrSigma a (r z) (p z)) ^ 6) F (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun z => kerrSigma a (r z) (p z)) F (𝓝 0) :=
        hS.mono_right nhdsWithin_le_nhds
      simpa using h0.pow 6
    · filter_upwards [hSpos] with z hz
      exact pow_pos hz 6
  have hc : Tendsto (fun _ : α => (48 * M ^ 2) ^ 2) F (𝓝 ((48 * M ^ 2) ^ 2)) :=
    tendsto_const_nhds
  have hpos : 0 < (48 * M ^ 2) ^ 2 := by positivity
  have hdiv : Tendsto (fun z => (48 * M ^ 2) ^ 2 / (kerrSigma a (r z) (p z)) ^ 6) F atTop := by
    simpa only [div_eq_mul_inv] using
      Filter.Tendsto.pos_mul_atTop hpos hc hS6.inv_tendsto_nhdsGT_zero
  apply hdiv.congr'
  filter_upwards [hSpos] with z hz
  exact (kerr_two_invariant_identity M a (r z) (p z) hz).symm


/-! ### Section 2.2: Carter Radial Potential and Uniform Radial Speed Bound -/

/-- Exact Carter radial potential `R(r) = ((r² + a²) E - a L_z)² - Δ(r)(μ r² + K_c)`. -/
def carterRadialPotential (M a E Lz μ Kc r : ℝ) : ℝ :=
  ((r ^ 2 + a ^ 2) * E - a * Lz) ^ 2 - Delta M a r * (μ * r ^ 2 + Kc)

/-- Explicit uniform radial speed ceiling `C_rad` combining the far region `|r| ≥ R₀`
(where `Σ ≥ r²`) and the near region `|r| ≤ R₀` (where `Σ ≥ σMin > 0`). -/
def carterSpeedBound (M a E Lz μ Kc σMin : ℝ) : ℝ :=
  let R0 : ℝ := max 1 (max (2 * M) |a|)
  let c4 : ℝ := |E ^ 2 - μ|
  let c3 : ℝ := |2 * M * μ|
  let c2 : ℝ := |2 * E * (a ^ 2 * E - a * Lz) - (Kc + a ^ 2 * μ)|
  let c1 : ℝ := |2 * M * Kc|
  let c0 : ℝ := |(a ^ 2 * E - a * Lz) ^ 2 - a ^ 2 * Kc|
  let farSq : ℝ := c4 + c3 / R0 + c2 / R0 ^ 2 + c1 / R0 ^ 3 + c0 / R0 ^ 4
  let nearSq : ℝ := (c4 * R0 ^ 4 + c3 * R0 ^ 3 + c2 * R0 ^ 2 + c1 * R0 + c0) / σMin ^ 2
  Real.sqrt (max farSq nearSq)

theorem carterSpeedBound_nonneg (M a E Lz μ Kc σMin : ℝ) :
    0 ≤ carterSpeedBound M a E Lz μ Kc σMin :=
  Real.sqrt_nonneg _

theorem carterRadialPotential_abs_le (M a E Lz μ Kc r : ℝ) :
    |carterRadialPotential M a E Lz μ Kc r| ≤
      |E ^ 2 - μ| * |r| ^ 4 + |2 * M * μ| * |r| ^ 3 +
      |2 * E * (a ^ 2 * E - a * Lz) - (Kc + a ^ 2 * μ)| * |r| ^ 2 +
      |2 * M * Kc| * |r| + |(a ^ 2 * E - a * Lz) ^ 2 - a ^ 2 * Kc| := by
  have hexp : carterRadialPotential M a E Lz μ Kc r =
      (E ^ 2 - μ) * r ^ 4 + (2 * M * μ) * r ^ 3 +
      (2 * E * (a ^ 2 * E - a * Lz) - (Kc + a ^ 2 * μ)) * r ^ 2 +
      (2 * M * Kc) * r + ((a ^ 2 * E - a * Lz) ^ 2 - a ^ 2 * Kc) := by
    unfold carterRadialPotential Delta
    ring
  rw [hexp]
  let t4 := (E ^ 2 - μ) * r ^ 4
  let t3 := (2 * M * μ) * r ^ 3
  let t2 := (2 * E * (a ^ 2 * E - a * Lz) - (Kc + a ^ 2 * μ)) * r ^ 2
  let t1 := (2 * M * Kc) * r
  let t0 := (a ^ 2 * E - a * Lz) ^ 2 - a ^ 2 * Kc
  have h1 : |t4 + t3 + t2 + t1 + t0| ≤ |t4 + t3 + t2 + t1| + |t0| := abs_add_le _ _
  have h2 : |t4 + t3 + t2 + t1| ≤ |t4 + t3 + t2| + |t1| := abs_add_le _ _
  have h3 : |t4 + t3 + t2| ≤ |t4 + t3| + |t2| := abs_add_le _ _
  have h4 : |t4 + t3| ≤ |t4| + |t3| := abs_add_le _ _
  have htot : |t4 + t3 + t2 + t1 + t0| ≤ |t4| + |t3| + |t2| + |t1| + |t0| := by linarith
  have hrhs : |t4| + |t3| + |t2| + |t1| + |t0| =
      |E ^ 2 - μ| * |r| ^ 4 + |2 * M * μ| * |r| ^ 3 +
      |2 * E * (a ^ 2 * E - a * Lz) - (Kc + a ^ 2 * μ)| * |r| ^ 2 +
      |2 * M * Kc| * |r| + |(a ^ 2 * E - a * Lz) ^ 2 - a ^ 2 * Kc| := by
    simp only [t4, t3, t2, t1, t0, abs_mul, abs_pow]
  rwa [hrhs] at htot

/-- Coordinate form of the uniform Carter radial speed bound across all signed `r ∈ ℝ`
and `z ∈ ℝ` whenever `Σ = r² + a² z² ≥ σMin > 0`. -/
theorem carter_radial_speed_uniform_bound_coord (M a E Lz μ Kc σMin r z rdot : ℝ)
    (hσMin : 0 < σMin) (hσ : σMin ≤ kerrSigmaCoord a r z)
    (hcarter : (kerrSigmaCoord a r z) ^ 2 * rdot ^ 2 = carterRadialPotential M a E Lz μ Kc r) :
    |rdot| ≤ carterSpeedBound M a E Lz μ Kc σMin := by
  let R0 : ℝ := max 1 (max (2 * M) |a|)
  have hR0_ge1 : (1 : ℝ) ≤ R0 := le_max_left _ _
  have hR0_pos : 0 < R0 := lt_of_lt_of_le zero_lt_one hR0_ge1
  let c4 : ℝ := |E ^ 2 - μ|
  let c3 : ℝ := |2 * M * μ|
  let c2 : ℝ := |2 * E * (a ^ 2 * E - a * Lz) - (Kc + a ^ 2 * μ)|
  let c1 : ℝ := |2 * M * Kc|
  let c0 : ℝ := |(a ^ 2 * E - a * Lz) ^ 2 - a ^ 2 * Kc|
  let farSq : ℝ := c4 + c3 / R0 + c2 / R0 ^ 2 + c1 / R0 ^ 3 + c0 / R0 ^ 4
  let nearSq : ℝ := (c4 * R0 ^ 4 + c3 * R0 ^ 3 + c2 * R0 ^ 2 + c1 * R0 + c0) / σMin ^ 2
  have hSpos : 0 < kerrSigmaCoord a r z := lt_of_lt_of_le hσMin hσ
  have hpoly : (kerrSigmaCoord a r z) ^ 2 * rdot ^ 2 ≤
      c4 * |r| ^ 4 + c3 * |r| ^ 3 + c2 * |r| ^ 2 + c1 * |r| + c0 := by
    calc (kerrSigmaCoord a r z) ^ 2 * rdot ^ 2
        = carterRadialPotential M a E Lz μ Kc r := hcarter
      _ ≤ |carterRadialPotential M a E Lz μ Kc r| := le_abs_self _
      _ ≤ _ := carterRadialPotential_abs_le M a E Lz μ Kc r
  have hsq_le : rdot ^ 2 ≤ max farSq nearSq := by
    by_cases hfar : R0 ≤ |r|
    · apply le_trans _ (le_max_left farSq nearSq)
      have hrpos : 0 < |r| := lt_of_lt_of_le hR0_pos hfar
      have hS_ge_r2 : |r| ^ 2 ≤ kerrSigmaCoord a r z := by
        unfold kerrSigmaCoord
        rw [sq_abs]
        linarith [mul_nonneg (sq_nonneg a) (sq_nonneg z)]
      have hS2_ge_r4 : |r| ^ 4 ≤ (kerrSigmaCoord a r z) ^ 2 := by
        have h := pow_le_pow_left₀ (sq_nonneg |r|) hS_ge_r2 2
        have hpow : (|r| ^ 2) ^ 2 = |r| ^ 4 := by ring
        rwa [hpow] at h
      have hmul : |r| ^ 4 * rdot ^ 2 ≤
          c4 * |r| ^ 4 + c3 * |r| ^ 3 + c2 * |r| ^ 2 + c1 * |r| + c0 := by
        exact (mul_le_mul_of_nonneg_right hS2_ge_r4 (sq_nonneg rdot)).trans hpoly
      have hdiv : rdot ^ 2 ≤
          c4 + c3 / |r| + c2 / |r| ^ 2 + c1 / |r| ^ 3 + c0 / |r| ^ 4 := by
        have hr4 : 0 < |r| ^ 4 := pow_pos hrpos 4
        have hle := (le_div_iff₀' hr4).mpr hmul
        have hrew : (c4 * |r| ^ 4 + c3 * |r| ^ 3 + c2 * |r| ^ 2 + c1 * |r| + c0) / |r| ^ 4 =
            c4 + c3 / |r| + c2 / |r| ^ 2 + c1 / |r| ^ 3 + c0 / |r| ^ 4 := by
          field_simp [ne_of_gt hrpos]
        rwa [hrew] at hle
      have hd1 : c3 / |r| ≤ c3 / R0 :=
        div_le_div_of_nonneg_left (abs_nonneg _) hR0_pos hfar
      have hd2 : c2 / |r| ^ 2 ≤ c2 / R0 ^ 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hR0_pos 2)
          (pow_le_pow_left₀ hR0_pos.le hfar 2)
      have hd3 : c1 / |r| ^ 3 ≤ c1 / R0 ^ 3 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hR0_pos 3)
          (pow_le_pow_left₀ hR0_pos.le hfar 3)
      have hd4 : c0 / |r| ^ 4 ≤ c0 / R0 ^ 4 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hR0_pos 4)
          (pow_le_pow_left₀ hR0_pos.le hfar 4)
      linarith
    · apply le_trans _ (le_max_right farSq nearSq)
      have hnear : |r| ≤ R0 := le_of_not_ge hfar
      have hS2 : σMin ^ 2 ≤ (kerrSigmaCoord a r z) ^ 2 :=
        pow_le_pow_left₀ hσMin.le hσ 2
      have hmul : σMin ^ 2 * rdot ^ 2 ≤
          c4 * R0 ^ 4 + c3 * R0 ^ 3 + c2 * R0 ^ 2 + c1 * R0 + c0 := by
        have h1 : σMin ^ 2 * rdot ^ 2 ≤ (kerrSigmaCoord a r z) ^ 2 * rdot ^ 2 :=
          mul_le_mul_of_nonneg_right hS2 (sq_nonneg rdot)
        have hm4 : c4 * |r| ^ 4 ≤ c4 * R0 ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg r) hnear 4) (abs_nonneg _)
        have hm3 : c3 * |r| ^ 3 ≤ c3 * R0 ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg r) hnear 3) (abs_nonneg _)
        have hm2 : c2 * |r| ^ 2 ≤ c2 * R0 ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg r) hnear 2) (abs_nonneg _)
        have hm1 : c1 * |r| ≤ c1 * R0 :=
          mul_le_mul_of_nonneg_left hnear (abs_nonneg _)
        linarith
      exact (le_div_iff₀' (pow_pos hσMin 2)).mpr hmul
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq_le

/-- **Uniform Carter radial speed bound across all signed radii `r ∈ ℝ`:**
Whenever `Σ ≥ σMin > 0` and `Σ² rdot² = R_Carter(r)`, the radial speed satisfies
`|rdot| ≤ carterSpeedBound M a E Lz μ Kc σMin`. -/
theorem carter_radial_speed_uniform_bound (M a E Lz μ Kc σMin r rdot : ℝ)
    (p : Sphere) (hσMin : 0 < σMin) (hσ : σMin ≤ kerrSigma a r p)
    (hcarter : (kerrSigma a r p) ^ 2 * rdot ^ 2 = carterRadialPotential M a E Lz μ Kc r) :
    |rdot| ≤ carterSpeedBound M a E Lz μ Kc σMin :=
  carter_radial_speed_uniform_bound_coord M a E Lz μ Kc σMin r ((p : E3) 2) rdot hσMin hσ hcarter

/-- Compact signed-radius confinement on a finite interval from a uniform radial speed bound
(excluding escape to `r → +∞` or `r → -∞` in finite affine parameter). -/
theorem radial_lipschitz_of_deriv_bound (r : ℝ → ℝ) (τ₀ τ₁ C : ℝ)
    (hcont : ContinuousOn r (Icc τ₀ τ₁))
    (hderiv : ∀ τ ∈ Ioo τ₀ τ₁, DifferentiableAt ℝ r τ ∧ |deriv r τ| ≤ C) :
    ∀ s ∈ Icc τ₀ τ₁, ∀ t ∈ Icc τ₀ τ₁, |r t - r s| ≤ C * |t - s| := by
  have hlip : ∀ s ∈ Icc τ₀ τ₁, ∀ t ∈ Icc τ₀ τ₁, s ≤ t → |r t - r s| ≤ C * (t - s) := by
    intro s hs t ht hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp
    · have hsub : Icc s t ⊆ Icc τ₀ τ₁ := fun u hu => ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
      have hsubo : Ioo s t ⊆ Ioo τ₀ τ₁ := fun u hu => ⟨lt_of_le_of_lt hs.1 hu.1, lt_of_lt_of_le hu.2 ht.2⟩
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope r hlt (hcont.mono hsub)
        (fun u hu => (hderiv u (hsubo hu)).1.differentiableWithinAt)
      have hbd := (hderiv c (hsubo hc)).2
      rw [hslope, abs_div, abs_of_pos (sub_pos.mpr hlt)] at hbd
      exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hbd
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hlip s hs t ht hst
  · rw [abs_sub_comm (r t) (r s), abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hlip t ht s hs hts


/-! ### Section 2.3: Global Height Function `attachedHeight P` on `Attached P` and Finite-Copy Confinement -/

variable (P : C2KerrCornerAttachment.Parameters)

/-- Clipped normalized radius `ρ_clip(r) = (min(r₊, max(r₋, r)) - r₋) / (r₊ - r₋) ∈ [0, 1]`. -/
def clippedRho (r : ℝ) : ℝ :=
  (min (rp P.M P.a) (max (rm P.M P.a) r) - rm P.M P.a) / gap P.M P.a

theorem clippedRho_eq_one_of_ge {r : ℝ} (hr : rp P.M P.a ≤ r) :
    clippedRho P r = 1 := by
  have hord := C2KerrTarget.horizon_radii_distinct P.M P.a P.hsub
  have hg := ne_of_gt (gap_positive P.M P.a P.hsub)
  unfold clippedRho gap
  rw [max_eq_right (le_trans hord.le hr), min_eq_left hr]
  exact div_self hg

theorem clippedRho_eq_zero_of_le {r : ℝ} (hr : r ≤ rm P.M P.a) :
    clippedRho P r = 0 := by
  have hord := C2KerrTarget.horizon_radii_distinct P.M P.a P.hsub
  unfold clippedRho
  rw [max_eq_left hr, min_eq_right hord.le, sub_self, zero_div]

theorem clippedRho_bounds (r : ℝ) :
    0 ≤ clippedRho P r ∧ clippedRho P r ≤ 1 := by
  have hord := C2KerrTarget.horizon_radii_distinct P.M P.a P.hsub
  have hg := gap_positive P.M P.a P.hsub
  unfold clippedRho
  constructor
  · apply div_nonneg _ hg.le
    have h1 : rm P.M P.a ≤ min (rp P.M P.a) (max (rm P.M P.a) r) :=
      le_min hord.le (le_max_left _ _)
    linarith
  · rw [div_le_one hg]
    unfold gap
    have h2 : min (rp P.M P.a) (max (rm P.M P.a) r) ≤ rp P.M P.a := min_le_left _ _
    linarith

theorem clippedRho_continuous : Continuous (clippedRho P) := by
  unfold clippedRho
  exact ((continuous_const.min (continuous_const.max continuous_id)).sub continuous_const).div_const _

theorem clippedRho_lipschitz (r₁ r₂ : ℝ) :
    |clippedRho P r₁ - clippedRho P r₂| ≤ |r₁ - r₂| / gap P.M P.a := by
  have hg := gap_positive P.M P.a P.hsub
  unfold clippedRho
  rw [← sub_div, abs_div, abs_of_pos hg]
  apply div_le_div_of_nonneg_right _ hg.le
  have hsub : (min (rp P.M P.a) (max (rm P.M P.a) r₁) - rm P.M P.a) -
      (min (rp P.M P.a) (max (rm P.M P.a) r₂) - rm P.M P.a) =
      min (rp P.M P.a) (max (rm P.M P.a) r₁) - min (rp P.M P.a) (max (rm P.M P.a) r₂) := by ring
  rw [hsub]
  exact (abs_min_sub_min_le_max _ _ _ _).trans
    (by
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      exact (abs_max_sub_max_le_max _ _ _ _).trans (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]))

/-- Sheetwise height formula on EF sheet `s = (k, b)` at radius `r`. -/
def sheetHeight (s : Sheet) (r : ℝ) : ℝ :=
  if s.2 then 2 * (s.1 : ℝ) + 2 - clippedRho P r else 2 * (s.1 : ℝ) + clippedRho P r

theorem sheetHeight_bounds (s : Sheet) (r : ℝ) :
    2 * (s.1 : ℝ) ≤ sheetHeight P s r ∧ sheetHeight P s r ≤ 2 * (s.1 : ℝ) + 2 := by
  have hb := clippedRho_bounds P r
  rcases s with ⟨k, b⟩
  cases b <;> simp only [sheetHeight, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

theorem sheetHeight_partner_eq (t : Tagged (C2KerrPuncturedCollarEmbeddings.regularParameters P)) :
    sheetHeight P (partner (C2KerrPuncturedCollarEmbeddings.regularParameters P) t).1.2
      ((partner (C2KerrPuncturedCollarEmbeddings.regularParameters P) t).2.val.1 1) =
      sheetHeight P t.1.2 (t.2.val.1 1) := by
  rcases t with ⟨⟨inc, k, b⟩, x⟩
  by_cases hD : Delta P.M P.a (x.val.1 1) = 0
  · simp [partner, C2KerrPuncturedCollarEmbeddings.regularParameters, hD]
  · have hrad : (partner (C2KerrPuncturedCollarEmbeddings.regularParameters P) ((inc, k, b), x)).2.val.1 1 =
        x.val.1 1 := partner_radius P ((inc, k, b), x)
    rw [hrad]
    have hcls := classify_mem (C2KerrPuncturedCollarEmbeddings.regularParameters P) x hD
    simp only [partner, C2KerrPuncturedCollarEmbeddings.regularParameters, hD, dif_neg,
      not_false_eq_true, other]
    cases hreg : classify (C2KerrPuncturedCollarEmbeddings.regularParameters P) (x.val.1 1)
    · -- exterior: r > rp
      rw [hreg] at hcls
      have hrho : clippedRho P (x.val.1 1) = 1 := clippedRho_eq_one_of_ge P (le_of_lt hcls)
      change sheetHeight P (mate (classify (C2KerrPuncturedCollarEmbeddings.regularParameters P)
          (x.val.1 1)) (k, b)) (x.val.1 1) = sheetHeight P (k, b) (x.val.1 1)
      rw [hreg]
      cases b <;> simp [mate, sheetHeight, hrho] <;> ring
    · -- middle: rm < r < rp
      change sheetHeight P (mate (classify (C2KerrPuncturedCollarEmbeddings.regularParameters P)
          (x.val.1 1)) (k, b)) (x.val.1 1) = sheetHeight P (k, b) (x.val.1 1)
      rw [hreg]
      cases b <;> simp [mate, sheetHeight]
    · -- inner: r < rm
      rw [hreg] at hcls
      have hrho : clippedRho P (x.val.1 1) = 0 := clippedRho_eq_zero_of_le P (le_of_lt hcls)
      change sheetHeight P (mate (classify (C2KerrPuncturedCollarEmbeddings.regularParameters P)
          (x.val.1 1)) (k, b)) (x.val.1 1) = sheetHeight P (k, b) (x.val.1 1)
      rw [hreg]
      cases b <;> simp [mate, sheetHeight, hrho] <;> ring

/-- Height function descended to the pre-corner quotient `Old P`. -/
def oldHeight : Old P → ℝ :=
  Quotient.lift
    (fun t : Tagged (C2KerrPuncturedCollarEmbeddings.regularParameters P) =>
      sheetHeight P t.1.2 (t.2.val.1 1))
    (by
      intro t u h
      change Identified (C2KerrPuncturedCollarEmbeddings.regularParameters P) t u at h
      rcases h with rfl | rfl
      · rfl
      · exact (sheetHeight_partner_eq P t).symm)

@[simp] theorem oldHeight_chart (c : Chart)
    (y : Regular (C2KerrPuncturedCollarEmbeddings.regularParameters P)) :
    oldHeight P (chartInto (C2KerrPuncturedCollarEmbeddings.regularParameters P) c y) =
      sheetHeight P c.2 (y.val.1 1) := rfl

theorem oldHeight_continuous : Continuous (oldHeight P) := by
  apply continuous_quot_lift
  have hr : Continuous (fun t : Tagged (C2KerrPuncturedCollarEmbeddings.regularParameters P) =>
      t.2.val.1 1) :=
    (angleProj 1).continuous.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have hrho : Continuous (fun t : Tagged (C2KerrPuncturedCollarEmbeddings.regularParameters P) =>
      clippedRho P (t.2.val.1 1)) := (clippedRho_continuous P).comp hr
  rw [continuous_iff_continuousAt]
  intro t
  have hconst : ∀ᶠ u in 𝓝 t, u.1 = t.1 := by
    have hopen : IsOpen ({u : Tagged (C2KerrPuncturedCollarEmbeddings.regularParameters P) |
        u.1 = t.1}) := isOpen_discrete {t.1} |>.preimage continuous_fst
    exact hopen.mem_nhds rfl
  have hbase : ContinuousAt (fun u : Tagged (C2KerrPuncturedCollarEmbeddings.regularParameters P) =>
      sheetHeight P t.1.2 (u.2.val.1 1)) t := by
    cases hb : t.1.2.2
    · simp only [sheetHeight, hb, Bool.false_eq_true, ↓reduceIte]
      exact continuousAt_const.add hrho.continuousAt
    · simp only [sheetHeight, hb, ↓reduceIte]
      exact continuousAt_const.sub hrho.continuousAt
  apply hbase.congr
  filter_upwards [hconst] with u hu
  rw [hu]

/-- Corner height value: `2k + 1` at outer bifurcation corner `(false, k)` and
`2k` at inner bifurcation corner `(true, k)`. -/
def cornerHeight (t : Tag) : ℝ :=
  if t.1 then 2 * (t.2 : ℝ) else 2 * (t.2 : ℝ) + 1

/-- **Global height function on the full signed-radius Kerr carrier `Attached P`.** -/
def attachedHeight (z : Attached P) : ℝ :=
  match z with
  | Sum.inl q => oldHeight P q
  | Sum.inr c => cornerHeight c.1

@[simp] theorem attachedHeight_old (q : Old P) :
    attachedHeight P (old P q) = oldHeight P q := rfl

@[simp] theorem attachedHeight_corner (t : Tag) (p : Sphere) :
    attachedHeight P (Sum.inr (t, p)) = cornerHeight t := rfl

/-- Exact distance from `cornerHeight t` on every outer or inner corner collar:
equals `1 - clippedRho(r)` on outer collars and `clippedRho(r)` on inner collars. -/
def cornerHeightDist (inner : Bool) (r : ℝ) : ℝ :=
  if inner then clippedRho P r else 1 - clippedRho P r

theorem cornerHeightDist_nonneg (inner : Bool) (r : ℝ) :
    0 ≤ cornerHeightDist P inner r := by
  have hb := clippedRho_bounds P r
  cases inner <;> simp only [cornerHeightDist, Bool.false_eq_true, ↓reduceIte] <;> linarith

theorem cornerHeightDist_continuous (inner : Bool) :
    Continuous (cornerHeightDist P inner) := by
  cases inner
  · exact continuous_const.sub (clippedRho_continuous P)
  · exact clippedRho_continuous P

theorem cornerHeightDist_lipschitz (inner : Bool) (r₁ r₂ : ℝ) :
    |cornerHeightDist P inner r₁ - cornerHeightDist P inner r₂| ≤ |r₁ - r₂| / gap P.M P.a := by
  cases inner <;> simp only [cornerHeightDist, Bool.false_eq_true, ↓reduceIte]
  · have h : (1 - clippedRho P r₁) - (1 - clippedRho P r₂) = -(clippedRho P r₁ - clippedRho P r₂) := by ring
    rw [h, abs_neg]
    exact clippedRho_lipschitz P r₁ r₂
  · exact clippedRho_lipschitz P r₁ r₂

/-- Exact distance identity `|H(z) - cornerHeight t| = cornerHeightDist P t.1 (attachedRadius P z)`
on the ENTIRE corner collar `fullChart P t` (including corner, horizon axes, and all four quadrants). -/
theorem attachedHeight_fullChart_dist (t : Tag) (x : Collar P t.1) :
    |attachedHeight P (fullChart P t x) - cornerHeight t| =
      cornerHeightDist P t.1 (attachedRadius P (fullChart P t x)) := by
  have hrad_eq : attachedRadius P (fullChart P t x) =
      C2KerrPuncturedCollarEmbeddings.radialValue P t.1 x.val :=
    attachedRadius_fullChart P t x
  by_cases hcor : isCorner x.val
  · rw [fullChart, dif_pos hcor]
    have hr0 : attachedRadius P (Sum.inr (t, x.val.2)) = rootRadius P t.1 := rfl
    rw [attachedHeight_corner, sub_self, abs_zero, hr0]
    cases ht : t.1
    · simp [cornerHeightDist, rootRadius, clippedRho_eq_one_of_ge P le_rfl]
    · simp [cornerHeightDist, rootRadius, clippedRho_eq_zero_of_le P le_rfl]
  · let px : C2KerrCornerAttachment.Punctured P t.1 := ⟨x.val, x.property, hcor⟩
    have hfc : fullChart P t x = old P (attach P t px) := by
      simp [fullChart, hcor, px]
    rw [hfc, attachedHeight_old, attach_rep, oldHeight_chart]
    have hrad : (rep P t px).val.1 1 =
        attachedRadius P (old P (chartInto (C2KerrPuncturedCollarEmbeddings.regularParameters P)
          (repLabel P t px) (rep P t px))) := rfl
    rw [hrad]
    have hidx : cornerIndex t.1 (repLabel P t px) = t.2 :=
      cornerIndex_label t.1 t.2 _ _
    rcases hlab : repLabel P t px with ⟨inc, k, b⟩
    rw [hlab] at hidx
    rcases t with ⟨inner, m⟩
    have hbounds := clippedRho_bounds P (attachedRadius P
      (old P (chartInto (C2KerrPuncturedCollarEmbeddings.regularParameters P)
        (inc, k, b) (rep P (inner, m) px))))
    cases inner
    · -- Outer corner (false, m): cornerIndex false = k = m
      dsimp only [cornerIndex] at hidx
      subst hidx
      cases b <;> simp only [sheetHeight, cornerHeight, cornerHeightDist,
        Bool.false_eq_true, ↓reduceIte]
      · exact (by
          intro ρ (_h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
          rw [show 2 * (k : ℝ) + ρ - (2 * (k : ℝ) + 1) = -(1 - ρ) by ring,
            abs_neg, abs_of_nonneg (by linarith)] :
          ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → |2 * (k : ℝ) + ρ - (2 * (k : ℝ) + 1)| = 1 - ρ)
          _ hbounds.1 hbounds.2
      · exact (by
          intro ρ (_h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
          rw [show 2 * (k : ℝ) + 2 - ρ - (2 * (k : ℝ) + 1) = 1 - ρ by ring,
            abs_of_nonneg (by linarith)] :
          ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → |2 * (k : ℝ) + 2 - ρ - (2 * (k : ℝ) + 1)| = 1 - ρ)
          _ hbounds.1 hbounds.2
    · -- Inner corner (true, m): if b then k+1=m else k=m
      cases b
      · dsimp only [cornerIndex] at hidx
        subst hidx
        simp only [sheetHeight, cornerHeight, cornerHeightDist, Bool.false_eq_true, ↓reduceIte]
        exact (by
          intro ρ (h0 : 0 ≤ ρ)
          rw [show 2 * (k : ℝ) + ρ - 2 * (k : ℝ) = ρ by ring, abs_of_nonneg h0] :
          ∀ ρ : ℝ, 0 ≤ ρ → |2 * (k : ℝ) + ρ - 2 * (k : ℝ)| = ρ)
          _ hbounds.1
      · dsimp only [cornerIndex] at hidx
        subst hidx
        simp only [sheetHeight, cornerHeight, cornerHeightDist, ↓reduceIte]
        exact (by
          intro ρ (h0 : 0 ≤ ρ)
          rw [show 2 * (k : ℝ) + 2 - ρ - 2 * ((k + 1 : ℤ) : ℝ) = -ρ by push_cast; ring,
            abs_neg, abs_of_nonneg h0] :
          ∀ ρ : ℝ, 0 ≤ ρ → |2 * (k : ℝ) + 2 - ρ - 2 * ((k + 1 : ℤ) : ℝ)| = ρ)
          _ hbounds.1

/-- **Global continuity of `attachedHeight P` on the full signed-radius Kerr carrier `Attached P`**,
including across every EF gluing and every outer and inner bifurcation sphere. -/
theorem attachedHeight_continuous : Continuous (attachedHeight P) := by
  apply continuous_def.mpr
  intro U hU
  apply (C2KerrCornerAttachment.isOpen_iff P _).mpr
  constructor
  · simpa only [Set.preimage_preimage, Function.comp_def, attachedHeight_old] using
      hU.preimage (oldHeight_continuous P)
  · intro t
    have hcomp : Continuous (fun x : Collar P t.1 => attachedHeight P (fullChart P t x)) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hcor : isCorner x.val
      · -- At the corner sphere itself, use the exact distance bound to cornerHeight t
        have hval : attachedHeight P (fullChart P t x) = cornerHeight t := by
          simp [fullChart, hcor]
        have hrad_c : Continuous (fun y : Collar P t.1 =>
            cornerHeightDist P t.1 (attachedRadius P (fullChart P t y))) :=
          (cornerHeightDist_continuous P t.1).comp
            ((attachedRadius_continuous P).comp (fullChart_continuous P t))
        have hzero : cornerHeightDist P t.1 (attachedRadius P (fullChart P t x)) = 0 := by
          rw [← attachedHeight_fullChart_dist P t x, hval, sub_self, abs_zero]
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        have hcont_at := Metric.tendsto_nhds.mp (hrad_c.continuousAt (x := x)) ε hε
        filter_upwards [hcont_at] with y hy
        rw [Real.dist_eq, hzero, sub_zero, abs_of_nonneg (cornerHeightDist_nonneg P t.1 _)] at hy
        rw [Real.dist_eq, hval, attachedHeight_fullChart_dist P t y]
        exact hy
      · -- Away from the corner, fullChart factors through the open embedding old ∘ attach
        have hopen : IsOpen ({y : Collar P t.1 | ¬isCorner y.val}) := by
          have h0 : Continuous (fun y : Collar P t.1 => y.val.1 0) :=
            (angleProj 0).continuous.comp (continuous_fst.comp continuous_subtype_val)
          have h1 : Continuous (fun y : Collar P t.1 => y.val.1 1) :=
            (angleProj 1).continuous.comp (continuous_fst.comp continuous_subtype_val)
          exact ((isClosed_eq h0 continuous_const).inter
            (isClosed_eq h1 continuous_const)).isOpen_compl
        have hnhds : {y : Collar P t.1 | ¬isCorner y.val} ∈ 𝓝 x := hopen.mem_nhds hcor
        let f : C2KerrCornerAttachment.Punctured P t.1 → ℝ :=
          fun y => oldHeight P (attach P t y)
        have hf : Continuous f := (oldHeight_continuous P).comp (attach_openEmbedding P t).continuous
        have hpx_cont : ContinuousAt
            (fun y : Collar P t.1 => attachedHeight P (fullChart P t y)) x := by
          have hmem_range : x ∈ Set.range (collarInclusion P t.1) :=
            ⟨⟨x.val, x.property, hcor⟩, rfl⟩
          have hci := collarInclusion_open P t.1
          -- Use local inverse of open embedding collarInclusion
          have heq : ∀ y : C2KerrCornerAttachment.Punctured P t.1,
              attachedHeight P (fullChart P t (collarInclusion P t.1 y)) = f y := by
            intro y
            rw [fullChart_punctured, attachedHeight_old]
          have hopen_im : ∀ V : Set ℝ, IsOpen V →
              IsOpen ((fun y : Collar P t.1 => attachedHeight P (fullChart P t y)) ⁻¹' V ∩
                Set.range (collarInclusion P t.1)) := by
            intro V hV
            have him : (fun y : Collar P t.1 => attachedHeight P (fullChart P t y)) ⁻¹' V ∩
                Set.range (collarInclusion P t.1) =
                collarInclusion P t.1 '' (f ⁻¹' V) := by
              ext y
              constructor
              · rintro ⟨hyV, z, rfl⟩
                refine ⟨z, ?_, rfl⟩
                change f z ∈ V
                rw [← heq z]
                exact hyV
              · rintro ⟨z, hzV, rfl⟩
                refine ⟨?_, z, rfl⟩
                change attachedHeight P (fullChart P t (collarInclusion P t.1 z)) ∈ V
                rw [heq z]
                exact hzV
            rw [him]
            exact hci.isOpenMap _ (hV.preimage hf)
          rw [continuousAt_def]
          intro V hV
          rcases _root_.mem_nhds_iff.mp hV with ⟨W, hWV, hWopen, hxW⟩
          exact _root_.mem_nhds_iff.mpr
            ⟨(fun y : Collar P t.1 => attachedHeight P (fullChart P t y)) ⁻¹' W ∩
                Set.range (collarInclusion P t.1),
              fun y hy => hWV hy.1, hopen_im W hWopen, ⟨hxW, hmem_range⟩⟩
        exact hpx_cont
    exact hU.preimage hcomp

/-- Exact copy-index control of `attachedHeight P` on every EF chart and every corner,
plus non-constancy witness in the middle region. -/
theorem attachedHeight_controls_copies_and_nonconstant :
    (∀ (c : Chart) (x : Space), x ∈ (parameter P (.ef c)).source →
      2 * (c.2.1 : ℝ) ≤ attachedHeight P (parameter P (.ef c) x) ∧
      attachedHeight P (parameter P (.ef c) x) ≤ 2 * (c.2.1 : ℝ) + 2) ∧
    (∀ (k : ℤ) (p : Sphere),
      attachedHeight P (Sum.inr ((false, k), p)) = 2 * (k : ℝ) + 1 ∧
      attachedHeight P (Sum.inr ((true, k), p)) = 2 * (k : ℝ)) ∧
    (∀ (k : ℤ) (p : Sphere),
      let rMid := C2KerrCornerAttachment.midpoint P
      let xMid : Space := (angles 0 rMid, p)
      xMid ∈ (parameter P (.ef (true, (k, false)))).source ∧
      attachedHeight P (parameter P (.ef (true, (k, false))) xMid) = 2 * (k : ℝ) + 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c x hx
    have hd : x ∈ domainSet P (.ef c) := by rwa [← parameter_source]
    rw [parameter_apply P (.ef c) ⟨x, hd⟩]
    change 2 * (c.2.1 : ℝ) ≤ oldHeight P (chartInto _ c ⟨x, hd⟩) ∧
      oldHeight P (chartInto _ c ⟨x, hd⟩) ≤ 2 * (c.2.1 : ℝ) + 2
    rw [oldHeight_chart]
    exact sheetHeight_bounds P c.2 (x.1 1)
  · intro k p
    exact ⟨rfl, rfl⟩
  · intro k p
    dsimp only
    have hrpos : 0 < C2KerrCornerAttachment.midpoint P :=
      lt_trans (C2KerrOuterBifurcation.radii_positive P).1 (midpoint_bounds P).1
    have hx : (angles 0 (C2KerrCornerAttachment.midpoint P), p) ∈
        (parameter P (.ef (true, (k, false)))).source := by
      rw [parameter_source]
      exact C2CarterRegularEF.regular_of_radius_ne_zero _ _ (by
        simpa [angles] using ne_of_gt hrpos)
    refine ⟨hx, ?_⟩
    have hd : (angles 0 (C2KerrCornerAttachment.midpoint P), p) ∈
        domainSet P (.ef (true, (k, false))) := by
      rwa [← parameter_source]
    rw [parameter_apply P (.ef (true, (k, false))) ⟨_, hd⟩]
    change oldHeight P (chartInto _ (true, (k, false)) ⟨_, hd⟩) = 2 * (k : ℝ) + 1 / 2
    rw [oldHeight_chart]
    have hmb := midpoint_bounds P
    have hrho : clippedRho P (C2KerrCornerAttachment.midpoint P) = 1 / 2 := by
      unfold clippedRho
      rw [max_eq_right hmb.1.le, min_eq_right hmb.2.le]
      unfold C2KerrCornerAttachment.midpoint gap
      have hg : rp P.M P.a - rm P.M P.a ≠ 0 := ne_of_gt (gap_positive P.M P.a P.hsub)
      field_simp [hg]
      ring
    simp only [sheetHeight, angles, Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte]
    change 2 * (k : ℝ) + clippedRho P (C2KerrCornerAttachment.midpoint P) = 2 * (k : ℝ) + 1 / 2
    rw [hrho]

/-- **Chartwise Lipschitz bound for `attachedHeight P` (INCLUDING across quadrant switches
at outer and inner corner points!):**
If a continuous curve `γ` stays inside ANY single parameter chart `(parameter P a).target`
on `[s, t]` and `attachedRadius P ∘ γ` is `C`-Lipschitz on `[s, t]`, then
`|H(γ t) - H(γ s)| ≤ (C / gap) * (t - s)`. -/
theorem attachedHeight_local_chart_lipschitz (a : Piece) (γ : ℝ → Attached P)
    (s t C : ℝ) (hst : s ≤ t)
    (hcont : ContinuousOn γ (Icc s t))
    (hin : ∀ u ∈ Icc s t, γ u ∈ (parameter P a).target)
    (hrad : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t,
      |attachedRadius P (γ v) - attachedRadius P (γ u)| ≤ C * |v - u|) :
    |attachedHeight P (γ t) - attachedHeight P (γ s)| ≤ (C / gap P.M P.a) * (t - s) := by
  have hg := gap_positive P.M P.a P.hsub
  cases a with
  | ef c =>
    have hH : ∀ u ∈ Icc s t,
        attachedHeight P (γ u) = sheetHeight P c.2 (attachedRadius P (γ u)) := by
      intro u hu
      let x := (parameter P (.ef c)).symm (γ u)
      have hx : x ∈ (parameter P (.ef c)).source := (parameter P (.ef c)).map_target (hin u hu)
      have hd : x ∈ domainSet P (.ef c) := by rwa [← parameter_source]
      have heq : γ u = parameter P (.ef c) x := ((parameter P (.ef c)).right_inv (hin u hu)).symm
      rw [heq, parameter_apply P (.ef c) ⟨x, hd⟩]
      change oldHeight P (chartInto _ c ⟨x, hd⟩) =
        sheetHeight P c.2 (oldRadius P (chartInto _ c ⟨x, hd⟩))
      rw [oldHeight_chart, oldRadius_chart]
    rw [hH t (right_mem_Icc.mpr hst), hH s (left_mem_Icc.mpr hst)]
    have hdiff : |sheetHeight P c.2 (attachedRadius P (γ t)) -
        sheetHeight P c.2 (attachedRadius P (γ s))| =
        |clippedRho P (attachedRadius P (γ t)) - clippedRho P (attachedRadius P (γ s))| := by
      cases hb : c.2.2
      · simp only [sheetHeight, hb, Bool.false_eq_true, ↓reduceIte]
        congr 1; ring
      · simp only [sheetHeight, hb, ↓reduceIte]
        rw [show (2 * (c.2.1 : ℝ) + 2 - clippedRho P (attachedRadius P (γ t))) -
            (2 * (c.2.1 : ℝ) + 2 - clippedRho P (attachedRadius P (γ s))) =
            -(clippedRho P (attachedRadius P (γ t)) -
              clippedRho P (attachedRadius P (γ s))) by ring, abs_neg]
    rw [hdiff]
    calc |clippedRho P (attachedRadius P (γ t)) - clippedRho P (attachedRadius P (γ s))|
        ≤ |attachedRadius P (γ t) - attachedRadius P (γ s)| / gap P.M P.a :=
          clippedRho_lipschitz P _ _
      _ ≤ (C * |t - s|) / gap P.M P.a :=
          div_le_div_of_nonneg_right
            (hrad s (left_mem_Icc.mpr hst) t (right_mem_Icc.mpr hst)) hg.le
      _ = (C / gap P.M P.a) * (t - s) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hst)]; ring
  | corner tag =>
    let h0 := cornerHeight tag
    have hdist : ∀ u ∈ Icc s t,
        |attachedHeight P (γ u) - h0| = cornerHeightDist P tag.1 (attachedRadius P (γ u)) := by
      intro u hu
      let x := (parameter P (.corner tag)).symm (γ u)
      have hx : x ∈ (parameter P (.corner tag)).source :=
        (parameter P (.corner tag)).map_target (hin u hu)
      have hd : x ∈ domainSet P (.corner tag) := by rwa [← parameter_source]
      have heq : γ u = fullChart P tag ⟨x, hd⟩ := by
        have h1 := ((parameter P (.corner tag)).right_inv (hin u hu)).symm
        rw [parameter_apply P (.corner tag) ⟨x, hd⟩] at h1
        exact h1
      rw [heq]
      exact attachedHeight_fullChart_dist P tag ⟨x, hd⟩
    let ds := attachedHeight P (γ s) - h0
    let dt := attachedHeight P (γ t) - h0
    by_cases hsame : 0 ≤ ds * dt
    · -- Same side of cornerHeight: |dt - ds| = | |dt| - |ds| |
      have habs : |dt - ds| = abs (|dt| - |ds|) := by
        rcases le_or_gt 0 ds with hs0 | hs0
        · rcases eq_or_lt_of_le hs0 with hsz | hsp
          · rw [← hsz, sub_zero, abs_zero, sub_zero, abs_abs]
          · have ht0 : 0 ≤ dt := nonneg_of_mul_nonneg_right hsame hsp
            rw [abs_of_nonneg hs0, abs_of_nonneg ht0]
        · have ht0 : dt ≤ 0 := nonpos_of_mul_nonneg_right hsame hs0
          rw [abs_of_neg hs0, abs_of_nonpos ht0]
          rw [show -dt - -ds = -(dt - ds) by ring, abs_neg]
      have hrew : attachedHeight P (γ t) - attachedHeight P (γ s) = dt - ds := by
        dsimp only [dt, ds]; ring
      rw [hrew, habs]
      dsimp only [dt, ds]
      rw [hdist t (right_mem_Icc.mpr hst), hdist s (left_mem_Icc.mpr hst)]
      calc |cornerHeightDist P tag.1 (attachedRadius P (γ t)) -
              cornerHeightDist P tag.1 (attachedRadius P (γ s))|
          ≤ |attachedRadius P (γ t) - attachedRadius P (γ s)| / gap P.M P.a :=
            cornerHeightDist_lipschitz P tag.1 _ _
        _ ≤ (C * |t - s|) / gap P.M P.a :=
            div_le_div_of_nonneg_right
              (hrad s (left_mem_Icc.mpr hst) t (right_mem_Icc.mpr hst)) hg.le
        _ = (C / gap P.M P.a) * (t - s) := by
            rw [abs_of_nonneg (sub_nonneg.mpr hst)]; ring
    · -- Quadrant switch across cornerHeight: apply IVT to find intermediate crossing u*
      have hopp : ds * dt < 0 := lt_of_not_ge hsame
      have hHcont : ContinuousOn (fun u => attachedHeight P (γ u) - h0) (Icc s t) :=
        ((attachedHeight_continuous P).comp_continuousOn hcont).sub continuousOn_const
      have hzero_mem : ∃ u ∈ Icc s t, attachedHeight P (γ u) - h0 = 0 := by
        rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt hopp)) with hs_neg | hs_pos
        · have ht_pos : 0 < dt := pos_of_mul_neg_right hopp hs_neg.le
          exact intermediate_value_Icc hst hHcont ⟨hs_neg.le, ht_pos.le⟩
        · have ht_neg : dt < 0 := neg_of_mul_neg_right hopp hs_pos.le
          exact intermediate_value_Icc' hst hHcont ⟨ht_neg.le, hs_pos.le⟩
      rcases hzero_mem with ⟨u, hu, hzu⟩
      have hdist_u : cornerHeightDist P tag.1 (attachedRadius P (γ u)) = 0 := by
        rw [← hdist u hu, hzu, abs_zero]
      have htri : |attachedHeight P (γ t) - attachedHeight P (γ s)| ≤
          |attachedHeight P (γ t) - h0| + |attachedHeight P (γ s) - h0| := by
        have h := abs_add_le (attachedHeight P (γ t) - h0) (h0 - attachedHeight P (γ s))
        rw [abs_sub_comm h0 (attachedHeight P (γ s))] at h
        simpa [sub_add_sub_cancel] using h
      have h1 : |attachedHeight P (γ t) - h0| ≤ (C / gap P.M P.a) * (t - u) := by
        have hrew1 : cornerHeightDist P tag.1 (attachedRadius P (γ t)) =
            |cornerHeightDist P tag.1 (attachedRadius P (γ t)) -
              cornerHeightDist P tag.1 (attachedRadius P (γ u))| := by
          rw [hdist_u, sub_zero, abs_of_nonneg (cornerHeightDist_nonneg P tag.1 _)]
        rw [hdist t (right_mem_Icc.mpr hst), hrew1]
        calc |cornerHeightDist P tag.1 (attachedRadius P (γ t)) -
                cornerHeightDist P tag.1 (attachedRadius P (γ u))|
            ≤ |attachedRadius P (γ t) - attachedRadius P (γ u)| / gap P.M P.a :=
              cornerHeightDist_lipschitz P tag.1 _ _
          _ ≤ (C * |t - u|) / gap P.M P.a :=
              div_le_div_of_nonneg_right (hrad u hu t (right_mem_Icc.mpr hst)) hg.le
          _ = (C / gap P.M P.a) * (t - u) := by
              rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]; ring
      have h2 : |attachedHeight P (γ s) - h0| ≤ (C / gap P.M P.a) * (u - s) := by
        have hrew2 : cornerHeightDist P tag.1 (attachedRadius P (γ s)) =
            |cornerHeightDist P tag.1 (attachedRadius P (γ s)) -
              cornerHeightDist P tag.1 (attachedRadius P (γ u))| := by
          rw [hdist_u, sub_zero, abs_of_nonneg (cornerHeightDist_nonneg P tag.1 _)]
        rw [hdist s (left_mem_Icc.mpr hst), hrew2]
        calc |cornerHeightDist P tag.1 (attachedRadius P (γ s)) -
                cornerHeightDist P tag.1 (attachedRadius P (γ u))|
            ≤ |attachedRadius P (γ s) - attachedRadius P (γ u)| / gap P.M P.a :=
              cornerHeightDist_lipschitz P tag.1 _ _
          _ ≤ (C * |s - u|) / gap P.M P.a :=
              div_le_div_of_nonneg_right (hrad u hu s (left_mem_Icc.mpr hst)) hg.le
          _ = (C / gap P.M P.a) * (u - s) := by
              rw [abs_sub_comm s u, abs_of_nonneg (sub_nonneg.mpr hu.1)]; ring
      linarith

/-- **Global Lipschitz bound for `attachedHeight P` on any compact interval `[τ₀, τ₁]`
(via supremum of admissible times and chartwise extension):**
Every continuous curve `γ : ℝ → Attached P` whose signed radius is `C`-Lipschitz on `[τ₀, τ₁]`
satisfies `|H(γ τ₁) - H(γ τ₀)| ≤ (C / gap) * (τ₁ - τ₀)` globally across all charts and corners. -/
theorem attachedHeight_global_lipschitz (γ : ℝ → Attached P) (τ₀ τ₁ C : ℝ)
    (hord : τ₀ ≤ τ₁) (hC : 0 ≤ C)
    (hcont : ContinuousOn γ (Icc τ₀ τ₁))
    (hrad : ∀ u ∈ Icc τ₀ τ₁, ∀ v ∈ Icc τ₀ τ₁,
      |attachedRadius P (γ v) - attachedRadius P (γ u)| ≤ C * |v - u|) :
    |attachedHeight P (γ τ₁) - attachedHeight P (γ τ₀)| ≤ (C / gap P.M P.a) * (τ₁ - τ₀) := by
  have hg := gap_positive P.M P.a P.hsub
  -- Bootstrap using supremum of good prefix endpoints in [τ₀, τ₁]
  let L : ℝ := C / gap P.M P.a
  have hL : 0 ≤ L := div_nonneg hC hg.le
  -- Show for every ε > 0, the bound holds with slope L + ε, or directly use closedness of S!
  let S : Set ℝ := {t ∈ Icc τ₀ τ₁ | |attachedHeight P (γ t) - attachedHeight P (γ τ₀)| ≤ L * (t - τ₀)}
  have hτ₀_mem : τ₀ ∈ S := ⟨left_mem_Icc.mpr hord, by simp⟩
  have hS_ne : S.Nonempty := ⟨τ₀, hτ₀_mem⟩
  have hS_bdd : BddAbove S := ⟨τ₁, fun t ht => ht.1.2⟩
  let m : ℝ := sSup S
  have hm_Icc : m ∈ Icc τ₀ τ₁ := ⟨le_csSup hS_bdd hτ₀_mem, csSup_le hS_ne (fun t ht => ht.1.2)⟩
  have hS_closed : IsClosed S := by
    let T := Icc τ₀ τ₁
    have hcompT : IsCompact T := isCompact_Icc
    have hHcont : Continuous (fun t : T => |attachedHeight P (γ t.val) - attachedHeight P (γ τ₀)|) :=
      (((attachedHeight_continuous P).comp_continuousOn hcont).restrict.sub continuous_const).abs
    have hlin : Continuous (fun t : T => L * (t.val - τ₀)) :=
      continuous_const.mul (continuous_subtype_val.sub continuous_const)
    have hcl_sub : IsClosed {t : T | |attachedHeight P (γ t.val) - attachedHeight P (γ τ₀)| ≤ L * (t.val - τ₀)} :=
      isClosed_le hHcont hlin
    letI : CompactSpace T := isCompact_iff_compactSpace.mp hcompT
    have hcl_im : IsClosed ((Subtype.val : T → ℝ) ''
        {t : T | |attachedHeight P (γ t.val) - attachedHeight P (γ τ₀)| ≤ L * (t.val - τ₀)}) :=
      (hcl_sub.isCompact.image continuous_subtype_val).isClosed
    have heqS : S = (Subtype.val : T → ℝ) ''
        {t : T | |attachedHeight P (γ t.val) - attachedHeight P (γ τ₀)| ≤ L * (t.val - τ₀)} := by
      ext x
      constructor
      · rintro ⟨hxT, hbd⟩
        exact ⟨⟨x, hxT⟩, hbd, rfl⟩
      · rintro ⟨⟨x, hxT⟩, hbd, rfl⟩
        exact ⟨hxT, hbd⟩
    rw [heqS]
    exact hcl_im
  have hm_mem : m ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  -- Pick a chart containing γ m; by continuity, γ maps a neighborhood of m into that chart
  obtain ⟨a, ha⟩ := parameter_cover P (γ m)
  have hopen_a : IsOpen (parameter P a).target := (parameter P a).open_target
  have hnhds : (γ ⁻¹' (parameter P a).target) ∈ 𝓝[Icc τ₀ τ₁] m :=
    (hcont m hm_Icc).preimage_mem_nhdsWithin (hopen_a.mem_nhds ha)
  rcases Metric.mem_nhdsWithin_iff.mp hnhds with ⟨δ, hδ, hball⟩
  by_cases hm_eq : m = τ₁
  · rw [← hm_eq]
    exact hm_mem.2
  · exfalso
    have hm_lt : m < τ₁ := lt_of_le_of_ne hm_Icc.2 hm_eq
    let t' : ℝ := min τ₁ (m + δ / 2)
    have hmt' : m < t' := lt_min hm_lt (by linarith)
    have ht'_Icc : t' ∈ Icc τ₀ τ₁ := ⟨hm_Icc.1.trans hmt'.le, min_le_left _ _⟩
    have hsub : Icc m t' ⊆ Icc τ₀ τ₁ := fun u hu => ⟨hm_Icc.1.trans hu.1, hu.2.trans ht'_Icc.2⟩
    have hin : ∀ u ∈ Icc m t', γ u ∈ (parameter P a).target := by
      intro u hu
      apply hball
      refine ⟨?_, hsub hu⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      have hle : u ≤ m + δ / 2 := hu.2.trans (min_le_right _ _)
      linarith
    have hloc := attachedHeight_local_chart_lipschitz P a γ m t' C hmt'.le
      (hcont.mono hsub) hin (fun u hu v hv => hrad u (hsub hu) v (hsub hv))
    have htri : |attachedHeight P (γ t') - attachedHeight P (γ τ₀)| ≤
        |attachedHeight P (γ t') - attachedHeight P (γ m)| +
        |attachedHeight P (γ m) - attachedHeight P (γ τ₀)| := by
      have h := abs_add_le (attachedHeight P (γ t') - attachedHeight P (γ m))
        (attachedHeight P (γ m) - attachedHeight P (γ τ₀))
      simpa [sub_add_sub_cancel] using h
    have ht'_mem : t' ∈ S := by
      refine ⟨ht'_Icc, ?_⟩
      have hm_bd := hm_mem.2
      dsimp only [L] at hm_bd ⊢
      linarith
    exact not_lt_of_ge (le_csSup hS_bdd ht'_mem) hmt'

/-- **Finite copy-index confinement on a finite affine-parameter interval `[τ₀, T)`:**
If `γ : ℝ → Attached P` is continuous on `[τ₀, T)` with `C`-Lipschitz signed radius,
then `attachedHeight P (γ τ)` stays bounded on `[τ₀, T)` and only finitely many integer
copies `k : ℤ` (both EF charts and bifurcation corners) are ever visited. -/
theorem kerr_finite_copy_confinement (γ : ℝ → Attached P) (τ₀ T C : ℝ)
    (hC : 0 ≤ C) (hcont : ContinuousOn γ (Ico τ₀ T))
    (hrad : ∀ u ∈ Ico τ₀ T, ∀ v ∈ Ico τ₀ T,
      |attachedRadius P (γ v) - attachedRadius P (γ u)| ≤ C * |v - u|) :
    let M_H := |attachedHeight P (γ τ₀)| + (C / gap P.M P.a) * (T - τ₀)
    (∀ τ ∈ Ico τ₀ T, |attachedHeight P (γ τ)| ≤ M_H) ∧
    (∀ τ ∈ Ico τ₀ T, ∀ (c : Chart) (x : Space),
      x ∈ (parameter P (.ef c)).source → γ τ = parameter P (.ef c) x →
      |2 * (c.2.1 : ℝ)| ≤ M_H + 2) ∧
    (∀ τ ∈ Ico τ₀ T, ∀ (tag : Tag) (p : Sphere),
      γ τ = Sum.inr (tag, p) → |2 * (tag.2 : ℝ)| ≤ M_H + 1) := by
  intro M_H
  have hg := gap_positive P.M P.a P.hsub
  have hHbd : ∀ τ ∈ Ico τ₀ T, |attachedHeight P (γ τ)| ≤ M_H := by
    intro τ hτ
    have hsub : Icc τ₀ τ ⊆ Ico τ₀ T := fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 hτ.2⟩
    have hlip := attachedHeight_global_lipschitz P γ τ₀ τ C hτ.1 hC
      (hcont.mono hsub) (fun u hu v hv => hrad u (hsub hu) v (hsub hv))
    have hmono : (C / gap P.M P.a) * (τ - τ₀) ≤ (C / gap P.M P.a) * (T - τ₀) :=
      mul_le_mul_of_nonneg_left (by linarith [hτ.2]) (div_nonneg hC hg.le)
    have htri := abs_sub_abs_le_abs_sub (attachedHeight P (γ τ)) (attachedHeight P (γ τ₀))
    linarith
  refine ⟨hHbd, ?_, ?_⟩
  · intro τ hτ c x hx hγ
    have hbd := hHbd τ hτ
    rw [hγ] at hbd
    have hcp := (attachedHeight_controls_copies_and_nonconstant P).1 c x hx
    rw [abs_le] at hbd ⊢
    constructor <;> linarith
  · intro τ hτ tag p hγ
    have hbd := hHbd τ hτ
    rw [hγ, attachedHeight_corner] at hbd
    cases ht : tag.1 <;> simp only [cornerHeight, ht, Bool.false_eq_true, ↓reduceIte] at hbd <;>
      rw [abs_le] at hbd ⊢ <;> constructor <;> linarith

/-- Polar latitude coordinate `cos θ = (p : E3) 2` descended to `Old P`.
Every EF overlap transition acts on `S²` by axial `sphereRotate`, which preserves `z = cos θ`
identically. -/
def oldCosTheta : Old P → ℝ :=
  Quotient.lift
    (fun t : Tagged (C2KerrPuncturedCollarEmbeddings.regularParameters P) =>
      (t.2.val.2 : E3) 2)
    (by
      intro t u h
      change Identified (C2KerrPuncturedCollarEmbeddings.regularParameters P) t u at h
      rcases h with rfl | rfl
      · rfl
      · rcases t with ⟨i, x⟩
        by_cases hD : Delta P.M P.a (x.val.1 1) = 0
        · simp [partner, C2KerrPuncturedCollarEmbeddings.regularParameters, hD]
        · simp [partner, C2KerrPuncturedCollarEmbeddings.regularParameters, hD,
            coordinateChange, regularTransition, C2KerrHorizonTransition.transition,
            sphereRotate, rotate, vec3])

@[simp] theorem oldCosTheta_chart (c : Chart)
    (y : Regular (C2KerrPuncturedCollarEmbeddings.regularParameters P)) :
    oldCosTheta P (chartInto (C2KerrPuncturedCollarEmbeddings.regularParameters P) c y) =
      (y.val.2 : E3) 2 := rfl

/-- Intrinsic polar coordinate `cos θ` on the entire signed-radius Kerr carrier `Attached P`. -/
def attachedCosTheta (z : Attached P) : ℝ :=
  match z with
  | Sum.inl q => oldCosTheta P q
  | Sum.inr c => (c.2 : E3) 2

theorem attachedCosTheta_fullChart (t : Tag) (x : Collar P t.1) :
    attachedCosTheta P (fullChart P t x) = (x.val.2 : E3) 2 := by
  rcases t with ⟨inner, m⟩
  by_cases hcor : isCorner x.val
  · simp [fullChart, hcor, attachedCosTheta]
  · let px : C2KerrCornerAttachment.Punctured P inner := ⟨x.val, x.property, hcor⟩
    have hfc : fullChart P (inner, m) x = old P (attach P (inner, m) px) := by
      simp [fullChart, hcor, px]
    rw [hfc]
    change oldCosTheta P (attach P (inner, m) px) = (x.val.2 : E3) 2
    rw [attach_rep, oldCosTheta_chart]
    have hval : (rep P (inner, m) px).val =
        C2KerrPuncturedCollarEmbeddings.pointMap P inner
          (C2KerrPuncturedCollarEmbeddings.chosenKind x.val) x.val :=
      C2KerrPuncturedCollarEmbeddings.regularEFPoint_val P inner _ _ _
    rw [hval]
    cases inner
    · simp [C2KerrPuncturedCollarEmbeddings.pointMap, C2KerrOuterBifurcation.efPoint,
        sphereRotate, rotate, vec3]
    · simp [C2KerrPuncturedCollarEmbeddings.pointMap, C2KerrInnerBifurcation.efPoint,
        sphereRotate, rotate, vec3]

theorem attachedCosTheta_continuous : Continuous (attachedCosTheta P) := by
  apply continuous_def.mpr
  intro U hU
  apply (C2KerrCornerAttachment.isOpen_iff P _).mpr
  constructor
  · have hold : Continuous (oldCosTheta P) := by
      apply continuous_quot_lift
      exact (continuous_apply 2).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
          (continuous_subtype_val.comp
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
    simpa only [Set.preimage_preimage, Function.comp_def, attachedCosTheta] using hU.preimage hold
  · intro t
    have hfc : Continuous (fun x : Collar P t.1 => attachedCosTheta P (fullChart P t x)) := by
      have heq : (fun x : Collar P t.1 => attachedCosTheta P (fullChart P t x)) =
          (fun x : Collar P t.1 => (x.val.2 : E3) 2) := funext (attachedCosTheta_fullChart P t)
      rw [heq]
      exact (continuous_apply 2).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
    exact hU.preimage hfc

/-- Intrinsic Kerr factor `Σ(z) = r(z)² + a² cos²θ(z)` defined directly on `Attached P`. -/
def attachedSigma (z : Attached P) : ℝ :=
  kerrSigmaCoord P.a (attachedRadius P z) (attachedCosTheta P z)

/-- **Unconditional strict positivity of `attachedSigma` on the entire carrier `Attached P`:**
every point of the signed-radius Kerr carrier (including negative `r`, off-ring `r = 0`, and
every outer/inner bifurcation sphere) has `Σ(z) > 0` without any external positivity premise. -/
theorem attachedSigma_pos (z : Attached P) : 0 < attachedSigma P z := by
  cases z with
  | inl q =>
    obtain ⟨c, y, rfl⟩ := chartInto_cover (C2KerrPuncturedCollarEmbeddings.regularParameters P) q
    exact y.property
  | inr c =>
    rcases c with ⟨⟨inner, k⟩, p⟩
    unfold attachedSigma kerrSigmaCoord
    rw [attachedRadius_corner]
    have hr : 0 < rootRadius P inner := by
      cases inner
      · exact (C2KerrOuterBifurcation.radii_positive P).2
      · exact (C2KerrOuterBifurcation.radii_positive P).1
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (by positivity)

/-- Intrinsic Kerr Kretschmann scalar `K(z)` defined directly on `Attached P`. -/
def attachedKretschmann (z : Attached P) : ℝ :=
  kerrKretschmannCoord P.M P.a (attachedRadius P z) (attachedCosTheta P z)

/-- Intrinsic Kerr dual Weyl contraction `*K(z)` defined directly on `Attached P`. -/
def attachedDualKretschmann (z : Attached P) : ℝ :=
  kerrDualKretschmannCoord P.M P.a (attachedRadius P z) (attachedCosTheta P z)

/-- **Exact 4D Levi-Civita geodesic predicate on the full signed-radius Kerr carrier `Attached P`:**
A curve `γ : ℝ → Attached P` is a Kerr geodesic on `[τ₀, T)` if it is continuous on `[τ₀, T)`,
`C²` on `(τ₀, T)`, and in EVERY regular stereographic EF or bifurcation-corner chart
`allChart P a p` (covering every point of `Attached P` including both poles, with no `sin θ`
denominator), its coordinate curve `x(t) = allChart P a p (γ t)` satisfies the actual Levi-Civita
geodesic ODE `allDerivativeEquiv P a p u hu (x''(τ)) + correction P a p u hu (x'(τ)) (x'(τ)) = 0`. -/
def IsKerrGeodesic (γ : ℝ → Attached P) (τ₀ T : ℝ) : Prop :=
  ContinuousOn γ (Ico τ₀ T) ∧
  ContMDiffOn 𝓘(ℝ, ℝ) ProductModel 2 γ (Ioo τ₀ T) ∧
  ∀ τ ∈ Ioo τ₀ T, ∀ (a : Piece) (p : Sphere) (hmem : γ τ ∈ (allChart P a p).source),
    let x : ℝ → C2KerrNativeMusicalChristoffel.E4 := fun t => allChart P a p (γ t)
    let u : C2KerrNativeMusicalChristoffel.E4 := x τ
    let hu : u ∈ (allChart P a p).target := (allChart P a p).map_source hmem
    allDerivativeEquiv P a p u hu (deriv (deriv x) τ) +
      correction P a p u hu (deriv x τ) (deriv x τ) = 0

/-- **Non-vacuity control:** every constant curve in `Attached P` satisfies `IsKerrGeodesic`. -/
theorem constant_curve_isKerrGeodesic (z₀ : Attached P) (τ₀ T : ℝ) :
    IsKerrGeodesic P (fun _ => z₀) τ₀ T := by
  refine ⟨continuousOn_const, contMDiffOn_const, ?_⟩
  intro τ _ a p hmem
  dsimp only
  have hdx : deriv (fun _ : ℝ => allChart P a p z₀) =
      fun _ => (0 : C2KerrNativeMusicalChristoffel.E4) := by
    funext t
    exact deriv_const t (allChart P a p z₀)
  have hddx : deriv (deriv (fun _ : ℝ => allChart P a p z₀)) τ = 0 := by
    rw [hdx]
    exact deriv_const τ (0 : C2KerrNativeMusicalChristoffel.E4)
  have hdxτ : deriv (fun _ : ℝ => allChart P a p z₀) τ = 0 := by
    rw [hdx]
  rw [hddx, hdxτ, map_zero, zero_add]
  unfold correction
  simp

/-- Every Kerr geodesic `γ` automatically has a differentiable signed-radius profile
`t ↦ attachedRadius P (γ t)` at every interior point `τ ∈ (τ₀, T)`. -/
theorem isKerrGeodesic_radius_differentiableAt {γ : ℝ → Attached P} {τ₀ T : ℝ}
    (hgeo : IsKerrGeodesic P γ τ₀ T) :
    ∀ τ ∈ Ioo τ₀ T, DifferentiableAt ℝ (fun t => attachedRadius P (γ t)) τ := by
  intro τ hτ
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) ProductModel 2 γ τ :=
    hgeo.2.1.contMDiffAt (isOpen_Ioo.mem_nhds hτ)
  have hr : ContMDiffAt ProductModel 𝓘(ℝ, ℝ) 2 (attachedRadius P) (γ τ) :=
    ((attachedRadius_analytic P).of_le (by simp)).contMDiffAt
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (fun t => attachedRadius P (γ t)) τ :=
    hr.comp τ hγ
  exact (hcomp.mdifferentiableAt (by norm_num)).differentiableAt

/-- **Whole-carrier `C²`-inextendibility confinement bridge (`prop:stationary` ii):**
Given a finite-affine-parameter curve `γ : [τ₀, T) → Attached P` evaluated on the ACTUAL
intrinsic carrier functions `attachedRadius P`, `attachedSigma P`, `attachedKretschmann P`,
`attachedDualKretschmann P`, and `attachedHeight P` (with NO decoupled sphere curve and NO
external `Σ > 0` hypothesis), boundedness `K(γ τ)² + (*K(γ τ))² ≤ B²` (`B > 0`) together
with Carter's radial identity `Σ(γ τ)² (r')² = R_Carter(r(γ τ))` unconditionally implies
ALL THREE global confinement pillars:
1. uniform ring avoidance `Σ(γ τ) ≥ (48 M² / B)^(1/3) > 0`;
2. compact signed-radius confinement `|r(γ τ) - r(γ τ₀)| ≤ C_rad (T - τ₀)`;
3. finite copy-index confinement `|2k| ≤ |H(γ τ₀)| + (C_rad / gap)(T - τ₀) + 2`. -/
theorem kerr_global_confinement_and_C2_inextendibility_bridge
    (γ : ℝ → Attached P) (τ₀ T B E Lz μ Kc : ℝ)
    (hτ : τ₀ < T) (hB : 0 < B)
    (hcont : ContinuousOn γ (Ico τ₀ T))
    (hdiffR : ∀ τ ∈ Ioo τ₀ T, DifferentiableAt ℝ (fun t => attachedRadius P (γ t)) τ)
    (hCurvBound : ∀ τ ∈ Ico τ₀ T,
      (attachedKretschmann P (γ τ)) ^ 2 + (attachedDualKretschmann P (γ τ)) ^ 2 ≤ B ^ 2)
    (hCarter : ∀ τ ∈ Ioo τ₀ T,
      (attachedSigma P (γ τ)) ^ 2 * (deriv (fun t => attachedRadius P (γ t)) τ) ^ 2 =
      carterRadialPotential P.M P.a E Lz μ Kc (attachedRadius P (γ τ))) :
    let σMin := (48 * P.M ^ 2 / B) ^ ((1 : ℝ) / 3)
    let C_rad := carterSpeedBound P.M P.a E Lz μ Kc σMin
    let M_H := |attachedHeight P (γ τ₀)| + (C_rad / gap P.M P.a) * (T - τ₀)
    0 < σMin ∧
    (∀ τ ∈ Ico τ₀ T, σMin ≤ attachedSigma P (γ τ)) ∧
    (∀ τ ∈ Ico τ₀ T, |attachedRadius P (γ τ) - attachedRadius P (γ τ₀)| ≤ C_rad * (T - τ₀)) ∧
    (∀ τ ∈ Ico τ₀ T, |attachedHeight P (γ τ)| ≤ M_H) ∧
    (∀ τ ∈ Ico τ₀ T, ∀ (c : Chart) (x : Space),
      x ∈ (parameter P (.ef c)).source → γ τ = parameter P (.ef c) x →
      |2 * (c.2.1 : ℝ)| ≤ M_H + 2) := by
  intro σMin C_rad M_H
  have hσMin_pos : 0 < σMin := Real.rpow_pos_of_pos (by have := P.hM; positivity) _
  have hRing : ∀ τ ∈ Ico τ₀ T, σMin ≤ attachedSigma P (γ τ) :=
    fun τ hτm => (kerr_ring_avoidance_of_bounded_invariants_coord P.M P.a
      (attachedRadius P (γ τ)) (attachedCosTheta P (γ τ)) B P.hM hB
      (attachedSigma_pos P (γ τ)) (hCurvBound τ hτm)).2
  have hSpeed : ∀ τ ∈ Ioo τ₀ T, |deriv (fun t => attachedRadius P (γ t)) τ| ≤ C_rad :=
    fun τ hτm => carter_radial_speed_uniform_bound_coord P.M P.a E Lz μ Kc σMin
      (attachedRadius P (γ τ)) (attachedCosTheta P (γ τ))
      (deriv (fun t => attachedRadius P (γ t)) τ)
      hσMin_pos (hRing τ ⟨hτm.1.le, hτm.2⟩) (hCarter τ hτm)
  have hC_nn : 0 ≤ C_rad := carterSpeedBound_nonneg P.M P.a E Lz μ Kc σMin
  have hRadLip : ∀ u ∈ Ico τ₀ T, ∀ v ∈ Ico τ₀ T,
      |attachedRadius P (γ v) - attachedRadius P (γ u)| ≤ C_rad * |v - u| := by
    intro u hu v hv
    let m := max u v
    have hm_lt : m < T := max_lt hu.2 hv.2
    have hsub : Icc τ₀ m ⊆ Ico τ₀ T := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hm_lt⟩
    have hsub_oo : Ioo τ₀ m ⊆ Ioo τ₀ T := fun t ht => ⟨ht.1, lt_trans ht.2 hm_lt⟩
    have hlip := radial_lipschitz_of_deriv_bound (fun t => attachedRadius P (γ t)) τ₀ m C_rad
      (((attachedRadius_continuous P).comp_continuousOn hcont).mono hsub)
      (fun t ht => ⟨hdiffR t (hsub_oo ht), hSpeed t (hsub_oo ht)⟩)
    exact hlip u ⟨hu.1, le_max_left u v⟩ v ⟨hv.1, le_max_right u v⟩
  have hCopy := kerr_finite_copy_confinement P γ τ₀ T C_rad hC_nn hcont hRadLip
  refine ⟨hσMin_pos, hRing, ?_, hCopy.1, hCopy.2.1⟩
  intro τ hτm
  have h := hRadLip τ₀ ⟨le_rfl, hτ⟩ τ hτm
  rw [abs_of_nonneg (sub_nonneg.mpr hτm.1)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hτm.2]) hC_nn)

/-- **Conditional whole-carrier `C²`-inextendibility contradiction return (`prop:stationary` ii):**
Explicitly separates the two written global-analysis inputs:
1. `hFirstExit`: a purported proper `C²` extension yields a finite-parameter first-exit Kerr
   geodesic (`IsKerrGeodesic P γ τ₀ T`) with bounded intrinsic curvature invariants
   `(attachedKretschmann, attachedDualKretschmann)`, Carter's radial equation, and no interior
   endpoint `¬ ∃ z, Tendsto γ (𝓝[<] T) (𝓝 z)`.
2. `hConfinedHasEndpoint`: any genuine Kerr geodesic (`IsKerrGeodesic P γ τ₀ T`) obeying Carter's
   radial equation on `(τ₀, T)` with uniform positive ring-avoidance floor
   `0 < σMin ≤ attachedSigma P (γ τ)`, compact signed-radius bound, and bounded global height
   `|attachedHeight P (γ τ)| ≤ HBound` admits an interior limit in `Attached P`. Restricting to
   `IsKerrGeodesic P γ τ₀ T` excludes non-geodesic oscillatory curves (e.g. `v(τ) = sin(1/(T-τ))`
   at constant `r, Σ, H`) and matches the written horizon-root and axis geodesic analysis.

Our proved global confinement bridge connects (1) to (2) and derives `¬ ProperC2Ext`. -/
theorem kerr_no_proper_C2_extension_of_confined_endpoint
    (ProperC2Ext : Prop)
    (hFirstExit : ProperC2Ext →
      ∃ (γ : ℝ → Attached P) (τ₀ T B E Lz μ Kc : ℝ),
        τ₀ < T ∧ 0 < B ∧
        IsKerrGeodesic P γ τ₀ T ∧
        (∀ τ ∈ Ico τ₀ T,
          (attachedKretschmann P (γ τ)) ^ 2 + (attachedDualKretschmann P (γ τ)) ^ 2 ≤ B ^ 2) ∧
        (∀ τ ∈ Ioo τ₀ T,
          (attachedSigma P (γ τ)) ^ 2 * (deriv (fun t => attachedRadius P (γ t)) τ) ^ 2 =
          carterRadialPotential P.M P.a E Lz μ Kc (attachedRadius P (γ τ))) ∧
        ¬ ∃ z : Attached P, Tendsto γ (𝓝[<] T) (𝓝 z))
    (hConfinedHasEndpoint :
      ∀ (γ : ℝ → Attached P) (τ₀ T E Lz μ Kc σMin RBound HBound : ℝ),
        τ₀ < T → 0 < σMin → IsKerrGeodesic P γ τ₀ T →
        (∀ τ ∈ Ioo τ₀ T,
          (attachedSigma P (γ τ)) ^ 2 * (deriv (fun t => attachedRadius P (γ t)) τ) ^ 2 =
          carterRadialPotential P.M P.a E Lz μ Kc (attachedRadius P (γ τ))) →
        (∀ τ ∈ Ico τ₀ T, σMin ≤ attachedSigma P (γ τ)) →
        (∀ τ ∈ Ico τ₀ T, |attachedRadius P (γ τ) - attachedRadius P (γ τ₀)| ≤ RBound) →
        (∀ τ ∈ Ico τ₀ T, |attachedHeight P (γ τ)| ≤ HBound) →
        ∃ z : Attached P, Tendsto γ (𝓝[<] T) (𝓝 z)) :
    ¬ ProperC2Ext := by
  intro hExt
  obtain ⟨γ, τ₀, T, B, E, Lz, μ, Kc, hτ, hB, hgeo, hCurvBound, hCarter, hNoEndpoint⟩ :=
    hFirstExit hExt
  obtain ⟨hσPos, hRing, hRad, hHeight, _⟩ :=
    kerr_global_confinement_and_C2_inextendibility_bridge P γ τ₀ T B E Lz μ Kc
      hτ hB hgeo.1 (isKerrGeodesic_radius_differentiableAt P hgeo) hCurvBound hCarter
  exact hNoEndpoint
    (hConfinedHasEndpoint γ τ₀ T E Lz μ Kc _ _ _ hτ hσPos hgeo hCarter hRing hRad hHeight)


/-! ### Section 2.4: Chosen-End Event Horizon, Two-Ended Spacelike Slice, and Future Cauchy Branches -/

/-- The chosen left exterior end of `Attached P` (matching `KerrFutureInfinity.incoming`
and `KerrFutureInfinity.outgoing`, where `other .exterior outgoing = incoming`). -/
def chosenExterior : Set (Attached P) :=
  parameter P (.ef KerrFutureInfinity.incoming) ''
    {x : Space | x ∈ (parameter P (.ef KerrFutureInfinity.incoming)).source ∧ rp P.M P.a < x.1 1}

/-- The future black-hole middle region `II₀⁺` (`rm < r < rp` on sheet `(0, false)`),
where every nonzero future causal vector has strictly decreasing radius. -/
def futureMiddle : Set (Attached P) :=
  parameter P (.ef (true, (0, false))) ''
    {x : Space | x ∈ (parameter P (.ef (true, (0, false)))).source ∧
      rm P.M P.a < x.1 1 ∧ x.1 1 < rp P.M P.a}

/-- The chosen-end future event horizon branch `U ≥ 0, V = 0` in outer corner `(false, 0)`
(including the outer bifurcation sphere `U = V = 0` at `Sum.inr ((false, 0), p)`). -/
def chosenEventHorizon : Set (Attached P) :=
  parameter P (.corner (false, 0)) ''
    {x : Space | x ∈ collarSet P false ∧ 0 ≤ x.1 0 ∧ x.1 1 = 0}

/-- **Chosen-end event horizon nullity, future orientation, radius/height identification,
strict radial trapping in `II₀⁺`, and future-directed outgoing escape from the chosen collar:**
1. Every point of `chosenEventHorizon P` lies at `r = r₊` and `H = 1`;
2. Along `V = 0` in outer corner `(false, 0)`, `∂_U = (angles 1 0, 0)` is null, metric-normal
   to the entire `V = 0` horizon hypersurface, and future-directed relative to
   `cornerDirection false`;
3. At EVERY point of `futureMiddle P` (`rm < r < rp`, sheet `(0, false)`), EVERY nonzero
   future-directed causal tangent `X` has strictly negative radial derivative
   `mfderiv (attachedRadius P) z X < 0` (so no future causal curve in `II₀⁺` can ever return
   to `r = r₊` or escape to `chosenExterior P`);
4. Every point `x ∈ KerrFutureInfinity.chosenPhysicalCollar P` lies strictly outside `r₊`
   (`rp < attachedRadius P (nativePoint P x)`) and sits on the smooth future-directed outgoing
   null curve `KerrFutureInfinity.futureApproach (x.1 0) x.2` (evaluated at `t = -R x < 0`),
   which is future-causal for all `t < 0` (`futureApproach_native_future`) and escapes to
   `attachedRadius P → +∞` as `t → 0⁻`. -/
theorem chosen_event_horizon_null_and_radial_trapping :
    (∀ z ∈ chosenEventHorizon P,
      attachedRadius P z = rp P.M P.a ∧ attachedHeight P z = 1) ∧
    (∀ (x : Space), x.1 1 = 0 →
      C2KerrOuterBifurcation.metric P x (angles 1 0, 0) (angles 1 0, 0) = 0 ∧
      C2KerrOuterBifurcation.metric P x (angles 1 0, 0)
        (C2KerrActualTimeOrientation.cornerDirection false x) < 0 ∧
      ∀ Y : Fiber x, C2KerrOuterBifurcation.metric P x (angles 1 0, 0) Y =
        -C2KerrOuterBifurcation.c0 P (rp P.M P.a) x.2 * Y.1 1) ∧
    (∀ (x : Space), x ∈ regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P) →
      rm P.M P.a < x.1 1 → x.1 1 < rp P.M P.a →
      ∀ (X : GlobalNative P (parameter P (.ef (true, (0, false))) x)),
        metric P (parameter P (.ef (true, (0, false))) x) X X ≤ 0 →
        X ≠ 0 →
        metric P (parameter P (.ef (true, (0, false))) x) X
          (globalField P (parameter P (.ef (true, (0, false))) x)) < 0 →
        (· * · : ℝ → ℝ → ℝ) 1 (mfderiv ProductModel 𝓘(ℝ, ℝ) (attachedRadius P)
          (parameter P (.ef (true, (0, false))) x) X) < 0) ∧
    (∀ (x : KerrFutureInfinity.Collar), x ∈ KerrFutureInfinity.chosenPhysicalCollar P →
      let w := x.1 0
      let p := x.2
      rp P.M P.a < attachedRadius P (KerrFutureInfinity.nativePoint P x) ∧
      -KerrFutureInfinity.R x < 0 ∧
      KerrFutureInfinity.futureApproach w p (-KerrFutureInfinity.R x) = x ∧
      (∀ t : ℝ, t < 0 →
        C2KerrNativeLocalOrders.Future P
          (KerrFutureInfinity.nativePoint P (KerrFutureInfinity.futureApproach w p t))
          (mfderiv 𝓘(ℝ, ℝ) ProductModel
            (fun s => KerrFutureInfinity.nativePoint P (KerrFutureInfinity.futureApproach w p s))
            t 1)) ∧
      Tendsto (fun t : ℝ => attachedRadius P
        (KerrFutureInfinity.nativePoint P (KerrFutureInfinity.futureApproach w p t)))
        (𝓝[<] (0 : ℝ)) atTop) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro z ⟨x, ⟨hcol, _, hV⟩, rfl⟩
    have hsrc : x ∈ (parameter P (.corner (false, 0))).source := by
      rwa [parameter_source]
    have hs0 : C2KerrCornerAttachment.s x = 0 := by
      simp [C2KerrCornerAttachment.s, hV]
    have hrad : attachedRadius P (parameter P (.corner (false, 0)) x) = rp P.M P.a := by
      rw [radius_parameter_return P (.corner (false, 0)) x hsrc]
      change radialInverse P false (C2KerrCornerAttachment.s x) = rp P.M P.a
      rw [hs0, inverse_zero]
      rfl
    refine ⟨hrad, ?_⟩
    have hdist : |attachedHeight P (parameter P (.corner (false, 0)) x) -
        cornerHeight (false, 0)| =
        cornerHeightDist P false (attachedRadius P (parameter P (.corner (false, 0)) x)) := by
      have hfc : parameter P (.corner (false, 0)) x = fullChart P (false, 0) ⟨x, hcol⟩ :=
        parameter_apply P (.corner (false, 0)) ⟨x, hcol⟩
      rw [hfc]
      exact attachedHeight_fullChart_dist P (false, 0) ⟨x, hcol⟩
    rw [hrad] at hdist
    have hzero : cornerHeightDist P false (rp P.M P.a) = 0 := by
      simp [cornerHeightDist, clippedRho_eq_one_of_ge P le_rfl]
    rw [hzero, abs_eq_zero] at hdist
    have hch : cornerHeight (false, (0 : ℤ)) = 1 := by simp [cornerHeight]
    linarith
  · intro x hV
    have hc0 := C2KerrOuterBifurcation.c0_positive P _ (C2KerrOuterBifurcation.radii_order P) x.2
    refine ⟨?_, ?_, fun Y => C2KerrOuterBifurcation.axisV_metric_normal P x hV Y⟩
    · rw [C2KerrOuterBifurcation.axisV_metric_normal P x hV]
      simp [angles]
    · rw [C2KerrOuterBifurcation.axisV_metric_normal P x hV]
      change -C2KerrOuterBifurcation.c0 P (C2KerrOuterBifurcation.outer P) x.2 * 1 < 0
      linarith
  · intro x hx hrm hrp X hX hX0 hf
    have hD : Delta P.M P.a (x.1 1) < 0 := by
      rw [Delta_factor P.M P.a (x.1 1) P.hsub]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hrp) (sub_pos.mpr hrm)
    have hsign := global_future_old_native_radial_sign P (true, (0, false)) x hx hD X hX hX0 hf
    exact hsign
  · intro x hx
    dsimp only
    have hret := KerrFutureInfinity.chosenPhysicalCollar_native_return P x hx
    have hrp_lt_2M : rp P.M P.a < 2 * P.M := by
      have hsum := root_sum P.M P.a
      have hrm : 0 < rm P.M P.a := (C2KerrOuterBifurcation.radii_positive P).1
      linarith
    have hRpos : 0 < KerrFutureInfinity.R x := hx.1
    have hpt : KerrFutureInfinity.futureApproach (x.1 0) x.2 (-KerrFutureInfinity.R x) = x := by
      apply Prod.ext
      · ext i
        fin_cases i
        · simp [KerrFutureInfinity.futureApproach, angles]
        · simp [KerrFutureInfinity.futureApproach, KerrFutureInfinity.R, angles]
      · rfl
    have hR_tendsto : Tendsto (fun t : ℝ =>
        KerrFutureInfinity.R (KerrFutureInfinity.futureApproach (x.1 0) x.2 t))
        (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      have heq : (fun t : ℝ =>
          KerrFutureInfinity.R (KerrFutureInfinity.futureApproach (x.1 0) x.2 t)) =
          (fun t : ℝ => -t) := by
        funext t
        simp [KerrFutureInfinity.futureApproach, KerrFutureInfinity.R, angles]
      rw [heq]
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_pos.mpr (show t < 0 from ht)
    refine ⟨lt_trans hrp_lt_2M hret.2, neg_lt_zero.mpr hRpos, hpt,
      fun t ht => KerrFutureInfinity.futureApproach_native_future P (x.1 0) x.2 t ht,
      KerrFutureInfinity.native_radius_tendsto_of_R P (𝓝[<] (0 : ℝ))
        (KerrFutureInfinity.futureApproach (x.1 0) x.2) hR_tendsto⟩

/-- **Exact equivalence matching the two-ended Boyer--Lindquist `t_BL = 0` slice with
`U + V = 0` across the outer bifurcation sphere `Sum.inr ((false, 0), p)`:**
For every exterior radius `r > r₊`, `exp(2 κ₊ r_*(r)) = F_out(r)`, and for every ingoing EF
time `v : ℝ` in BOTH exterior ends (`positiveV = true` and `positiveV = false`),
the image `uv = C2KerrOuterEFCharts.inverseNull P true positiveV (angles v r)` satisfies
`uv 0 + uv 1 = 0 ↔ v = tortoise P.M P.a r` (i.e. `U + V = 0 ↔ t_BL = 0`). -/
theorem two_ended_slice_collar_identity (r : ℝ) (hr : rp P.M P.a < r) (positiveV : Bool) :
    Real.exp (2 * C2KerrOuterBifurcation.kappa P * tortoise P.M P.a r) =
      C2KerrOuterBifurcation.radialF P r ∧
    ∀ v : ℝ,
      let uv := C2KerrOuterEFCharts.inverseNull P true positiveV (angles v r)
      uv 0 + uv 1 = 0 ↔ v = tortoise P.M P.a r := by
  have hord := C2KerrTarget.horizon_radii_distinct P.M P.a P.hsub
  have hr_rm : rm P.M P.a < r := lt_trans hord hr
  have hR_out : C2KerrOuterBifurcation.R P (rp P.M P.a) = 2 * P.M * rp P.M P.a :=
    C2KerrOuterBifurcation.outer_R P
  have hR_pos : 0 < C2KerrOuterBifurcation.R P (rp P.M P.a) :=
    C2KerrOuterBifurcation.R_positive P _
  have hgap_pos : 0 < gap P.M P.a := gap_positive P.M P.a P.hsub
  have hrp_pos : 0 < rp P.M P.a := (C2KerrOuterBifurcation.radii_positive P).2
  have hkappa_pos : 0 < C2KerrOuterBifurcation.kappa P := by
    unfold C2KerrOuterBifurcation.kappa C2KerrOuterBifurcation.outer C2KerrOuterBifurcation.inner
    exact div_pos hgap_pos (mul_pos (by norm_num) hR_pos)
  have hk_rp : 2 * C2KerrOuterBifurcation.kappa P * (2 * P.M * rp P.M P.a / gap P.M P.a) = 1 := by
    unfold C2KerrOuterBifurcation.kappa C2KerrOuterBifurcation.outer C2KerrOuterBifurcation.inner
    rw [hR_out]
    have hg : gap P.M P.a = rp P.M P.a - rm P.M P.a := rfl
    rw [hg]
    have hMpos := P.hM
    have hne1 : 2 * P.M * rp P.M P.a ≠ 0 := by positivity
    have hne2 : rp P.M P.a - rm P.M P.a ≠ 0 := ne_of_gt hgap_pos
    field_simp [hne1, hne2]
  have hk_rm : 2 * C2KerrOuterBifurcation.kappa P * (2 * P.M * rm P.M P.a / gap P.M P.a) =
      rm P.M P.a / rp P.M P.a := by
    unfold C2KerrOuterBifurcation.kappa C2KerrOuterBifurcation.outer C2KerrOuterBifurcation.inner
    rw [hR_out]
    have hg : gap P.M P.a = rp P.M P.a - rm P.M P.a := rfl
    rw [hg]
    have hMpos := P.hM
    have hne1 : 2 * P.M * rp P.M P.a ≠ 0 := by positivity
    have hne2 : rp P.M P.a - rm P.M P.a ≠ 0 := ne_of_gt hgap_pos
    have hne3 : rp P.M P.a ≠ 0 := ne_of_gt hrp_pos
    field_simp [hne1, hne2, hne3]
  have hexp_eq : Real.exp (2 * C2KerrOuterBifurcation.kappa P * tortoise P.M P.a r) =
      C2KerrOuterBifurcation.radialF P r := by
    have harg : 2 * C2KerrOuterBifurcation.kappa P * tortoise P.M P.a r =
        Real.log (r - rp P.M P.a) +
          (2 * C2KerrOuterBifurcation.kappa P * r -
            rm P.M P.a / rp P.M P.a * Real.log (r - rm P.M P.a)) := by
      unfold tortoise
      have hdist : 2 * C2KerrOuterBifurcation.kappa P *
            (r + 2 * P.M * rp P.M P.a / gap P.M P.a * Real.log (r - rp P.M P.a) -
              2 * P.M * rm P.M P.a / gap P.M P.a * Real.log (r - rm P.M P.a)) =
          2 * C2KerrOuterBifurcation.kappa P * r +
            (2 * C2KerrOuterBifurcation.kappa P * (2 * P.M * rp P.M P.a / gap P.M P.a)) *
              Real.log (r - rp P.M P.a) -
            (2 * C2KerrOuterBifurcation.kappa P * (2 * P.M * rm P.M P.a / gap P.M P.a)) *
              Real.log (r - rm P.M P.a) := by ring
      rw [hdist, hk_rp, hk_rm]
      ring
    rw [harg, Real.exp_add, Real.exp_log (sub_pos.mpr hr)]
    rfl
  refine ⟨hexp_eq, fun v => ?_⟩
  dsimp only [C2KerrOuterEFCharts.inverseNull, C2KerrOuterEFCharts.nullPair,
    C2KerrOuterEFCharts.selectedExp, C2KerrOuterBifurcation.esign, angles]
  let w : ℝ := C2KerrOuterEFCharts.branchSign positiveV *
    Real.exp (1 * C2KerrOuterBifurcation.kappa P * v)
  have hw_ne : w ≠ 0 :=
    mul_ne_zero (C2KerrOuterEFCharts.branchSign_ne positiveV) (ne_of_gt (Real.exp_pos _))
  have hw_sq : w ^ 2 = Real.exp (2 * C2KerrOuterBifurcation.kappa P * v) := by
    dsimp only [w]
    rw [mul_pow, C2KerrOuterEFCharts.branchSign_square, one_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  change -C2KerrOuterBifurcation.radialF P r / w + w = 0 ↔ v = tortoise P.M P.a r
  constructor
  · intro hsum
    have hmul : (-C2KerrOuterBifurcation.radialF P r / w + w) * w = 0 := by rw [hsum, zero_mul]
    have hsq_eq : w ^ 2 = C2KerrOuterBifurcation.radialF P r := by
      have h1 : (-C2KerrOuterBifurcation.radialF P r / w + w) * w =
          w ^ 2 - C2KerrOuterBifurcation.radialF P r := by
        field_simp [hw_ne]
        ring
      linarith
    rw [hw_sq, ← hexp_eq] at hsq_eq
    have hlin := Real.exp_injective hsq_eq
    have h2k : 2 * C2KerrOuterBifurcation.kappa P ≠ 0 := ne_of_gt (mul_pos (by norm_num) hkappa_pos)
    exact mul_left_cancel₀ h2k hlin
  · intro hv
    rw [hv] at hw_sq
    rw [hexp_eq] at hw_sq
    rw [← hw_sq]
    field_simp [hw_ne]
    ring

/-- Boyer--Lindquist `dt = 0` tangent vector lifted into the ingoing EF fiber at `(v, r, p)`:
`((r² + a²) / Δ * dr, dr, w + (a / Δ * dr) • axialVector p)`. -/
def blSliceTangent (v r : ℝ) (p : Sphere) (dr : ℝ) (w : Tangent p) :
    Fiber (angles v r, p) :=
  (angles ((r ^ 2 + P.a ^ 2) / Delta P.M P.a r * dr) dr,
    w + (P.a / Delta P.M P.a r * dr) • axialVector p)

/-- **Exact pullback of the actual Kerr metric `signedKerr 1 P.M P.a` onto the Boyer--Lindquist
`dt = 0` exterior slice:**
The cross-terms between `dr` and `axial p w` cancel identically, yielding the exact induced
3-metric `(Σ / Δ) dr² + Σ round p w w + a² (1 + 2 M r / Σ) (axial p w)²`. -/
theorem blSliceTangent_signedKerr_pullback (v r : ℝ) (hr : rp P.M P.a < r) (p : Sphere)
    (dr : ℝ) (w : Tangent p) :
    signedKerr 1 P.M P.a (angles v r, p)
      (blSliceTangent P v r p dr w) (blSliceTangent P v r p dr w) =
      (kerrSigma P.a r p / Delta P.M P.a r) * dr ^ 2 +
        kerrSigma P.a r p * C2GlobalSphere.round p w w +
        P.a ^ 2 * (1 + 2 * P.M * r / kerrSigma P.a r p) * (axial p w) ^ 2 := by
  have hord := C2KerrTarget.horizon_radii_distinct P.M P.a P.hsub
  have hrpos : 0 < r := lt_trans (C2KerrOuterBifurcation.radii_positive P).2 hr
  have hD : 0 < Delta P.M P.a r := by
    rw [Delta_factor P.M P.a r P.hsub]
    exact mul_pos (sub_pos.mpr hr) (sub_pos.mpr (lt_trans hord hr))
  have hS : 0 < kerrSigma P.a r p := by
    unfold kerrSigma kerrSigmaCoord
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hrpos) (by positivity)
  have hDne : Delta P.M P.a r ≠ 0 := ne_of_gt hD
  have hSne : r ^ 2 + P.a ^ 2 * ((p : E3) 2) ^ 2 ≠ 0 := ne_of_gt hS
  let c : ℝ := P.a / Delta P.M P.a r * dr
  have hax_add : axial p (w + c • axialVector p) = axial p w + c * q p := by
    rw [map_add, map_smul, smul_eq_mul, axial_axialVector]
  have hround_add : C2GlobalSphere.round p (w + c • axialVector p) (w + c • axialVector p) =
      C2GlobalSphere.round p w w + 2 * c * axial p w + c ^ 2 * q p := by
    have h1 : inner ℝ ((w : E3) + c • (axialVector p : E3)) ((w : E3) + c • (axialVector p : E3)) =
        inner ℝ (w : E3) (w : E3) + 2 * c * inner ℝ (axialVector p : E3) (w : E3) +
        c ^ 2 * inner ℝ (axialVector p : E3) (axialVector p : E3) := by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial]
      rw [real_inner_comm (w : E3) (axialVector p : E3)]
      ring
    have h2 : inner ℝ (axialVector p : E3) (w : E3) = axial p w := round_axialVector p w
    have h3 : inner ℝ (axialVector p : E3) (axialVector p : E3) = q p :=
      (round_axialVector p (axialVector p)).trans (axial_axialVector p)
    change inner ℝ ((w : E3) + c • (axialVector p : E3)) ((w : E3) + c • (axialVector p : E3)) = _
    rw [h1, h2, h3]
    rfl
  unfold signedKerr blSliceTangent
  change -(1 - kerrH P.M P.a (angles v r, p)) *
      ((r ^ 2 + P.a ^ 2) / Delta P.M P.a r * dr) * ((r ^ 2 + P.a ^ 2) / Delta P.M P.a r * dr) +
    1 * (((r ^ 2 + P.a ^ 2) / Delta P.M P.a r * dr) * dr + dr * ((r ^ 2 + P.a ^ 2) / Delta P.M P.a r * dr)) -
    1 * P.a * (axial p (w + c • axialVector p) * dr + dr * axial p (w + c • axialVector p)) -
    P.a * kerrH P.M P.a (angles v r, p) *
      (axial p (w + c • axialVector p) * ((r ^ 2 + P.a ^ 2) / Delta P.M P.a r * dr) +
        ((r ^ 2 + P.a ^ 2) / Delta P.M P.a r * dr) * axial p (w + c • axialVector p)) +
    rhoSq P.a (angles v r, p) * C2GlobalSphere.round p (w + c • axialVector p) (w + c • axialVector p) +
    P.a ^ 2 * (1 + kerrH P.M P.a (angles v r, p)) *
      axial p (w + c • axialVector p) * axial p (w + c • axialVector p) = _
  rw [hax_add, hround_add, q_eq]
  dsimp only [c, kerrH, rhoSq, kerrSigma, kerrSigmaCoord, Delta, angles,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hDne hSne ⊢
  generalize C2GlobalSphere.round p w w = rww
  generalize axial p w = axw
  generalize (p : E3) 2 = z at hSne ⊢
  generalize hDeq : r ^ 2 - 2 * P.M * r + P.a ^ 2 = D at hDne ⊢
  generalize hSeq : r ^ 2 + P.a ^ 2 * z ^ 2 = S at hSne ⊢
  field_simp [hDne, hSne]
  rw [← hDeq, ← hSeq]
  ring

/-- **Spacelike positive-definiteness of the two-ended slice (from the actual Kerr metric):**
1. At EVERY point of the outer bifurcation sphere `corner p` (including both poles),
   every nonzero tangent vector `(angles v (-v), w)` to `U + V = 0` is strictly spacelike
   for `C2KerrOuterBifurcation.metric P`;
2. At EVERY exterior point `r > r₊` and every `p ∈ S²`, the ACTUAL pullback of
   `signedKerr 1 P.M P.a` along the Boyer--Lindquist `dt = 0` tangent vector
   `blSliceTangent P v r p dr w` is strictly positive for every nonzero `(dr, w)`. -/
theorem two_ended_slice_spacelike :
    (∀ (p : Sphere) (v : ℝ) (w : Tangent p), (v ≠ 0 ∨ w ≠ 0) →
      0 < C2KerrOuterBifurcation.metric P (C2KerrOuterBifurcation.corner p)
        (angles v (-v), w) (angles v (-v), w)) ∧
    (∀ (v r : ℝ), rp P.M P.a < r → ∀ (p : Sphere) (dr : ℝ) (w : Tangent p),
      (dr ≠ 0 ∨ w ≠ 0) →
      0 < signedKerr 1 P.M P.a (angles v r, p)
        (blSliceTangent P v r p dr w) (blSliceTangent P v r p dr w)) := by
  refine ⟨?_, ?_⟩
  · intro p v w hne
    rw [C2KerrOuterBifurcation.metric_corner]
    have hc := C2KerrOuterBifurcation.c0_positive P _ (C2KerrOuterBifurcation.radii_order P) p
    have hrad_term : -C2KerrOuterBifurcation.c0 P (C2KerrOuterBifurcation.outer P) p *
        (v * (-v) + (-v) * v) =
        2 * C2KerrOuterBifurcation.c0 P (C2KerrOuterBifurcation.outer P) p * v ^ 2 := by ring
    change -C2KerrOuterBifurcation.c0 P (C2KerrOuterBifurcation.outer P) p *
        (v * (-v) + (-v) * v) +
        C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.outer P) p * round p w w +
        P.a ^ 2 * (1 + C2KerrOuterBifurcation.HH P (C2KerrOuterBifurcation.outer P) p) *
          axial p w * axial p w > 0
    rw [hrad_term]
    have hSigma := C2KerrOuterBifurcation.Sigma_positive P _
      (C2KerrOuterBifurcation.radii_positive P).2 p
    have hH : 0 < C2KerrOuterBifurcation.HH P (C2KerrOuterBifurcation.outer P) p :=
      div_pos (mul_pos (mul_pos (by norm_num) P.hM) (C2KerrOuterBifurcation.radii_positive P).2)
        hSigma
    have hang_nn : 0 ≤ C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.outer P) p *
        round p w w + P.a ^ 2 * (1 + C2KerrOuterBifurcation.HH P (C2KerrOuterBifurcation.outer P) p) *
        axial p w * axial p w := by
      rw [round_positive]
      have hsq : P.a ^ 2 * (1 + C2KerrOuterBifurcation.HH P (C2KerrOuterBifurcation.outer P) p) *
          axial p w * axial p w =
          P.a ^ 2 * (1 + C2KerrOuterBifurcation.HH P (C2KerrOuterBifurcation.outer P) p) *
          (axial p w) ^ 2 := by ring
      rw [hsq]
      positivity
    rcases hne with hv | hw
    · have h1 : 0 < 2 * C2KerrOuterBifurcation.c0 P (C2KerrOuterBifurcation.outer P) p * v ^ 2 :=
        mul_pos (mul_pos (by norm_num) hc) (sq_pos_of_ne_zero hv)
      linarith
    · have h1 : 0 ≤ 2 * C2KerrOuterBifurcation.c0 P (C2KerrOuterBifurcation.outer P) p * v ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hc.le) (sq_nonneg v)
      have h2 := C2KerrOuterBifurcation.corner_angular_positive P p w hw
      have hsq : axial p w * axial p w = (axial p w) ^ 2 := by ring
      linarith
  · intro v r hr p dr w hne
    rw [blSliceTangent_signedKerr_pullback P v r hr p dr w]
    have hord := C2KerrTarget.horizon_radii_distinct P.M P.a P.hsub
    have hrpos : 0 < r := lt_trans (C2KerrOuterBifurcation.radii_positive P).2 hr
    have hD : 0 < Delta P.M P.a r := by
      rw [Delta_factor P.M P.a r P.hsub]
      exact mul_pos (sub_pos.mpr hr) (sub_pos.mpr (lt_trans hord hr))
    have hS : 0 < kerrSigma P.a r p := by
      unfold kerrSigma kerrSigmaCoord
      exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hrpos) (by positivity)
    have h3 : 0 ≤ P.a ^ 2 * (1 + 2 * P.M * r / kerrSigma P.a r p) * (axial p w) ^ 2 := by
      have := P.hM; positivity
    rcases hne with hdr | hw
    · have h1 : 0 < (kerrSigma P.a r p / Delta P.M P.a r) * dr ^ 2 :=
        mul_pos (div_pos hS hD) (sq_pos_of_ne_zero hdr)
      have h2 : 0 ≤ kerrSigma P.a r p * round p w w := by
        rw [round_positive]; positivity
      linarith
    · have h1 : 0 ≤ (kerrSigma P.a r p / Delta P.M P.a r) * dr ^ 2 :=
        mul_nonneg (div_nonneg hS.le hD.le) (sq_nonneg dr)
      have h2 : 0 < kerrSigma P.a r p * round p w w := by
        rw [round_positive]
        exact mul_pos hS (sq_pos_of_pos (norm_pos_iff.mpr hw))
      linarith

/-- Inner Cauchy bifurcation sphere `Sum.inr ((true, 0), p)` (`p ∈ S²`) at the future
boundary of `II₀⁺`. -/
def cauchyBifurcationSphere : Set (Attached P) :=
  Set.range (fun p : Sphere => (Sum.inr ((true, 0), p) : Attached P))

/-- Open incoming future Cauchy horizon branch (`U = 0, V > 0` in inner corner `(true, 0)`,
corresponding to `r = r₋` in chart `(true, (0, false))`). -/
def futureCauchyInBranch : Set (Attached P) :=
  parameter P (.corner (true, 0)) ''
    {x : Space | x ∈ collarSet P true ∧ x.1 0 = 0 ∧ 0 < x.1 1}

/-- Open outgoing future Cauchy horizon branch (`U < 0, V = 0` in inner corner `(true, 0)`,
corresponding to `r = r₋` in chart `(false, (0, false))`). -/
def futureCauchyOutBranch : Set (Attached P) :=
  parameter P (.corner (true, 0)) ''
    {x : Space | x ∈ collarSet P true ∧ x.1 0 < 0 ∧ x.1 1 = 0}

/-- Closed incoming future Cauchy horizon branch (`U = 0, V ≥ 0`, including bifurcation sphere). -/
def futureCauchyInClosed : Set (Attached P) :=
  parameter P (.corner (true, 0)) ''
    {x : Space | x ∈ collarSet P true ∧ x.1 0 = 0 ∧ 0 ≤ x.1 1}

/-- Closed outgoing future Cauchy horizon branch (`U ≤ 0, V = 0`, including bifurcation sphere). -/
def futureCauchyOutClosed : Set (Attached P) :=
  parameter P (.corner (true, 0)) ''
    {x : Space | x ∈ collarSet P true ∧ x.1 0 ≤ 0 ∧ x.1 1 = 0}

/-- **Two future Cauchy branches, their exact bifurcation sphere intersection, future-null
generators, and smooth continuation across `r = r₋` into regular `r ≤ 0` inner regions:**
1. Every point on both closed Cauchy branches has `r = r₋` and `H = 0`;
2. The two open Cauchy branches are pairwise disjoint and disjoint from the bifurcation sphere;
3. The two closed Cauchy branches intersect in EXACTLY the full embedded 2-sphere
   `cauchyBifurcationSphere P` (retaining every angle and both poles);
4. Along `U = 0`, `-∂_V = (angles 0 (-1), 0)` is null, orthogonal to `U = 0`, and future-directed
   relative to `cornerDirection true = (angles 1 (-1), 0)`; along `V = 0`, `+∂_U = (angles 1 0, 0)`
   is null, orthogonal to `V = 0`, and future-directed;
5. Both future Cauchy branches lie in regular EF charts `(true, (0, false))` and `(false, (0, false))`
   that continue smoothly into `r < r₋`, including all negative radii `r < 0` and all regular
   off-ring zero-radius points (`r = 0, z ≠ 0`), showing that the maximal globally hyperbolic
   development of the two-ended slice extends smoothly inside `Attached P`. -/
theorem kerr_future_cauchy_branches_and_bifurcation :
    (∀ z ∈ futureCauchyInClosed P ∪ futureCauchyOutClosed P,
      attachedRadius P z = rm P.M P.a ∧ attachedHeight P z = 0) ∧
    Disjoint (futureCauchyInBranch P) (futureCauchyOutBranch P) ∧
    Disjoint (futureCauchyInBranch P) (cauchyBifurcationSphere P) ∧
    Disjoint (futureCauchyOutBranch P) (cauchyBifurcationSphere P) ∧
    futureCauchyInClosed P ∩ futureCauchyOutClosed P = cauchyBifurcationSphere P ∧
    (∀ (x : Space), x.1 0 = 0 →
      C2KerrInnerBifurcation.metric P x (angles 0 (-1), 0) (angles 0 (-1), 0) = 0 ∧
      C2KerrInnerBifurcation.metric P x (angles 0 (-1), 0)
        (C2KerrActualTimeOrientation.cornerDirection true x) < 0) ∧
    (∀ (x : Space), x.1 1 = 0 →
      C2KerrInnerBifurcation.metric P x (angles 1 0, 0) (angles 1 0, 0) = 0 ∧
      C2KerrInnerBifurcation.metric P x (angles 1 0, 0)
        (C2KerrActualTimeOrientation.cornerDirection true x) < 0) ∧
    (∀ (t r : ℝ), r < 0 → ∀ (p : Sphere),
      (angles t r, p) ∈ (parameter P (.ef (true, (0, false)))).source ∧
      (angles t r, p) ∈ (parameter P (.ef (false, (0, false)))).source) ∧
    (∀ (t : ℝ) (p : Sphere), (p : E3) 2 ≠ 0 →
      (angles t 0, p) ∈ (parameter P (.ef (true, (0, false)))).source ∧
      (angles t 0, p) ∈ (parameter P (.ef (false, (0, false)))).source) := by
  have hcol_inj : Set.InjOn (parameter P (.corner (true, 0))) (collarSet P true) := by
    intro x hx y hy hxy
    have hx' : x ∈ (parameter P (.corner (true, 0))).source := by rwa [parameter_source]
    have hy' : y ∈ (parameter P (.corner (true, 0))).source := by rwa [parameter_source]
    exact (parameter P (.corner (true, 0))).injOn hx' hy' hxy
  have hcor_eq : ∀ p : Sphere,
      parameter P (.corner (true, 0)) (angles 0 0, p) = Sum.inr ((true, 0), p) := by
    intro p
    have hmem : (angles 0 0, p) ∈ domainSet P (.corner (true, 0)) :=
      (cornerPoint P (true, 0) p).property
    rw [parameter_apply P (.corner (true, 0)) ⟨(angles 0 0, p), hmem⟩]
    exact fullChart_corner P (true, 0) p
  have hradH : ∀ x ∈ collarSet P true, (x.1 0 = 0 ∨ x.1 1 = 0) →
      attachedRadius P (parameter P (.corner (true, 0)) x) = rm P.M P.a ∧
      attachedHeight P (parameter P (.corner (true, 0)) x) = 0 := by
    intro x hx hax
    have hsrc : x ∈ (parameter P (.corner (true, 0))).source := by rwa [parameter_source]
    have hs0 : C2KerrCornerAttachment.s x = 0 := by
      rcases hax with h | h <;> simp [C2KerrCornerAttachment.s, h]
    have hrad : attachedRadius P (parameter P (.corner (true, 0)) x) = rm P.M P.a := by
      rw [radius_parameter_return P (.corner (true, 0)) x hsrc]
      change radialInverse P true (C2KerrCornerAttachment.s x) = rm P.M P.a
      rw [hs0, inverse_zero]
      rfl
    refine ⟨hrad, ?_⟩
    have hfc : parameter P (.corner (true, 0)) x = fullChart P (true, 0) ⟨x, hx⟩ :=
      parameter_apply P (.corner (true, 0)) ⟨x, hx⟩
    have hdist := attachedHeight_fullChart_dist P (true, 0) ⟨x, hx⟩
    rw [← hfc, hrad] at hdist
    have hzero : cornerHeightDist P true (rm P.M P.a) = 0 := by
      simp [cornerHeightDist, clippedRho_eq_zero_of_le P le_rfl]
    rw [hzero, abs_eq_zero] at hdist
    have hch : cornerHeight (true, (0 : ℤ)) = 0 := by simp [cornerHeight]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro z (⟨x, ⟨hx, hU, _⟩, rfl⟩ | ⟨x, ⟨hx, _, hV⟩, rfl⟩)
    · exact hradH x hx (Or.inl hU)
    · exact hradH x hx (Or.inr hV)
  · rw [Set.disjoint_left]
    rintro z ⟨x, ⟨hx, hU, hV⟩, rfl⟩ ⟨y, ⟨hy, hUy, hVy⟩, hxy⟩
    have heq := hcol_inj hy hx hxy
    rw [heq] at hVy
    linarith
  · rw [Set.disjoint_left]
    rintro z ⟨x, ⟨hx, hU, hV⟩, rfl⟩ ⟨p, hp⟩
    have hmem : (angles 0 0, p) ∈ collarSet P true := (cornerPoint P (true, 0) p).property
    have heq := hcol_inj hmem hx ((hcor_eq p).trans hp)
    have hV0 : x.1 1 = 0 := by
      rw [← heq]; rfl
    linarith
  · rw [Set.disjoint_left]
    rintro z ⟨x, ⟨hx, hU, hV⟩, rfl⟩ ⟨p, hp⟩
    have hmem : (angles 0 0, p) ∈ collarSet P true := (cornerPoint P (true, 0) p).property
    have heq := hcol_inj hmem hx ((hcor_eq p).trans hp)
    have hU0 : x.1 0 = 0 := by
      rw [← heq]; rfl
    linarith
  · ext z
    constructor
    · rintro ⟨⟨x, ⟨hx, hU, _⟩, rfl⟩, ⟨y, ⟨hy, _, hVy⟩, hxy⟩⟩
      have heq := hcol_inj hy hx hxy
      have hVx : x.1 1 = 0 := by rw [← heq]; exact hVy
      have hx_cor : x = (angles 0 0, x.2) := by
        apply Prod.ext
        · ext i; fin_cases i
          · exact hU
          · exact hVx
        · rfl
      refine ⟨x.2, ?_⟩
      rw [hx_cor]
      exact (hcor_eq x.2).symm
    · rintro ⟨p, rfl⟩
      have hmem : (angles 0 0, p) ∈ collarSet P true := (cornerPoint P (true, 0) p).property
      exact ⟨⟨(angles 0 0, p), ⟨hmem, rfl, le_rfl⟩, hcor_eq p⟩,
        ⟨(angles 0 0, p), ⟨hmem, le_rfl, rfl⟩, hcor_eq p⟩⟩
  · intro x hU
    have hc0 := C2KerrInnerBifurcation.c0_negative P _
      (C2KerrInnerBifurcation.radii_positive P).2 (C2KerrInnerBifurcation.radii_order P) x.2
    have hneg : (angles 0 (-1), (0 : Tangent x.2)) = (-1 : ℝ) • (angles 0 1, (0 : Tangent x.2)) := by
      apply Prod.ext
      · ext i; fin_cases i <;> simp [angles]
      · simp
    refine ⟨?_, ?_⟩
    · rw [hneg]
      have hlin := fiberMetric_smul_left P (.corner (true, 0)) x (-1)
        (angles 0 1, 0) ((-1 : ℝ) • (angles 0 1, 0))
      have hsym := fiberMetric_symmetric P (.corner (true, 0)) x
        (angles 0 1, 0) ((-1 : ℝ) • (angles 0 1, 0))
      have hlin2 := fiberMetric_smul_left P (.corner (true, 0)) x (-1)
        (angles 0 1, 0) (angles 0 1, 0)
      change fiberMetric P (.corner (true, 0)) x ((-1 : ℝ) • (angles 0 1, 0))
        ((-1 : ℝ) • (angles 0 1, 0)) = 0
      rw [hlin, hsym, hlin2]
      change (-1 : ℝ) * ((-1 : ℝ) *
        C2KerrInnerBifurcation.metric P x (angles 0 1, 0) (angles 0 1, 0)) = 0
      rw [C2KerrInnerBifurcation.axisU_null P x hU]
      ring
    · rw [hneg]
      have hlin := fiberMetric_smul_left P (.corner (true, 0)) x (-1)
        (angles 0 1, 0) (C2KerrActualTimeOrientation.cornerDirection true x)
      change fiberMetric P (.corner (true, 0)) x ((-1 : ℝ) • (angles 0 1, 0))
        (C2KerrActualTimeOrientation.cornerDirection true x) < 0
      rw [hlin]
      change (-1 : ℝ) * C2KerrInnerBifurcation.metric P x (angles 0 1, 0)
        (C2KerrActualTimeOrientation.cornerDirection true x) < 0
      rw [C2KerrInnerBifurcation.axisU_metric_normal P x hU]
      change (-1 : ℝ) * (-C2KerrInnerBifurcation.c0 P (C2KerrInnerBifurcation.center P) x.2 * 1) < 0
      linarith
  · intro x hV
    have hc0 := C2KerrInnerBifurcation.c0_negative P _
      (C2KerrInnerBifurcation.radii_positive P).2 (C2KerrInnerBifurcation.radii_order P) x.2
    refine ⟨?_, ?_⟩
    · rw [C2KerrInnerBifurcation.axisV_metric_normal P x hV]
      simp [angles]
    · rw [C2KerrInnerBifurcation.axisV_metric_normal P x hV]
      change -C2KerrInnerBifurcation.c0 P (C2KerrInnerBifurcation.center P) x.2 * (-1) < 0
      linarith
  · intro t r hr p
    have hreg : (angles t r, p) ∈ regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P) :=
      C2CarterRegularEF.regular_of_radius_ne_zero _ _ (by simpa [angles] using ne_of_lt hr)
    exact ⟨by rwa [parameter_source], by rwa [parameter_source]⟩
  · intro t p hp
    have hreg : (angles t 0, p) ∈ regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P) :=
      (C2CarterRegularEF.regular_at_radius_zero _ t p).mpr hp
    exact ⟨by rwa [parameter_source], by rwa [parameter_source]⟩

end FullSignedRadiusKerr

end SixBirdsBH.Singularity.C2.GlobalCausalBridges

/-! ============================================================================
    AXIOM AUDIT FOR ALL EXPORTED THEOREMS
    ============================================================================ -/

#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.sbierskiDomain_open
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.sbierskiRadius_spec
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.sbierskiRadius_unique
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.sbierskiConformalFactor_pos
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.sbierskiTimeAxis_timelike
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kruskalToSbierski_left_inv
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kruskalToSbierski_right_inv
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kruskalToSbierski_quad_eq
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.sbierskiToKruskal_prod_eq
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kruskal_sbierski_domain_iff
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.sbierski_kruskal_domain_iff
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kruskalToSbierski_analytic
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.sbierskiToKruskal_analytic
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kruskalToSbierski_actual_fderiv
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kruskalToSbierski_radius_eq
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kruskalToSbierski_conformal_eq
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kruskalToSbierski_metric_isometry
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.sbierskiToKruskal_metric_isometry
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kruskalToSbierski_orientation_aligned
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kruskalToSbierski_future_iff
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.sbierski_horizon_and_bifurcation
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.ef_window_to_sbierski_and_omission
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.sbierskiToKruskalHomeomorph_smooth
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.sbierskiToKruskalHomeomorph_mfderiv
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kruskal_C0_inextendible_of_sbierski
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.fullTarget_connected_and_t2
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.ef_window_admits_proper_C0_isometric_extension
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kerr_two_invariant_identity_coord
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kerr_two_invariant_identity
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kerr_equator_matches_jet_scalar
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kerr_kretschmann_nodal_vanishing_control
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kerr_ring_avoidance_of_bounded_invariants_coord
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kerr_ring_avoidance_of_bounded_invariants
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kerr_two_invariant_blowup_at_ring
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.carterSpeedBound_nonneg
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.carterRadialPotential_abs_le
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.carter_radial_speed_uniform_bound_coord
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.carter_radial_speed_uniform_bound
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.radial_lipschitz_of_deriv_bound
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.clippedRho_eq_one_of_ge
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.clippedRho_eq_zero_of_le
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.clippedRho_bounds
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.clippedRho_continuous
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.clippedRho_lipschitz
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.sheetHeight_bounds
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.sheetHeight_partner_eq
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.oldHeight_chart
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.oldHeight_continuous
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.attachedHeight_old
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.attachedHeight_corner
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.cornerHeightDist_nonneg
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.cornerHeightDist_continuous
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.cornerHeightDist_lipschitz
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.attachedHeight_fullChart_dist
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.attachedHeight_continuous
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.attachedHeight_controls_copies_and_nonconstant
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.attachedHeight_local_chart_lipschitz
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.attachedHeight_global_lipschitz
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kerr_finite_copy_confinement
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.oldCosTheta_chart
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.attachedCosTheta_fullChart
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.attachedCosTheta_continuous
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.attachedSigma_pos
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.constant_curve_isKerrGeodesic
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.isKerrGeodesic_radius_differentiableAt
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kerr_global_confinement_and_C2_inextendibility_bridge
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kerr_no_proper_C2_extension_of_confined_endpoint
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.chosen_event_horizon_null_and_radial_trapping
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.two_ended_slice_collar_identity
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.blSliceTangent_signedKerr_pullback
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.two_ended_slice_spacelike
#print axioms SixBirdsBH.Singularity.C2.GlobalCausalBridges.kerr_future_cauchy_branches_and_bifurcation
