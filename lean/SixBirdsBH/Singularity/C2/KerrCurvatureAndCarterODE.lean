import SixBirdsBH.Singularity.C2.GlobalCausalBridges
import SixBirdsQGGR.Continuum.KerrRingCurvature
import SixBirdsQGGR.Continuum.KerrNativeMusicalChristoffel
import SixBirdsQGGR.Continuum.KerrAllChartLocalConnection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Off-Equator 4D Kerr Curvature Contractions, All-Chart Intrinsic Extension, Carter Killing Tensor, and Global Geodesic Conservation

This module mechanizes:
1. **Part A (Off-Equator 4D Kerr Curvature Contractions on Regular EF Charts):**
   An explicit Eddington--Finkelstein principal null coframe `kerrCoframe` and Levi-Civita spin
   connection `kerrSpinConn` for the full 4D Kerr metric `C2KerrRingCurvature.fullMetric`
   (matching `C2KerrHorizonTransition.signedKerr` and `C2KerrAttachedMetric.metric` on
   `C2KerrCornerAttachment.Attached P`) valid across ALL signed radii `r ∈ ℝ`, all `Δ ∈ ℝ`
   (exterior, horizons, interior), and all polar angles `θ` with `Σ = r² + a² cos²θ > 0`.
   We prove exact metric compatibility, Cartan's First Structure Equation (torsion-freeness),
   uniqueness of the resulting Levi-Civita Christoffel symbols (matching
   `C2KerrNativeMusicalChristoffel.actualFirstKind` and `nativeChristoffel`), equivalence of
   Cartan's Second Structure Equation with the exact coordinate Riemann tensor, Ricci-flatness,
   and exact off-equator equality of BOTH 4D quadratic curvature contractions on the nonpolar
   EF chart (`sin θ ≠ 0`), with oriented volume form declared via `leviCivita4`:
   - Kretschmann scalar `R_{abcd} R^{abcd} = GlobalCausalBridges.kerrKretschmannCoord M a r (cos θ)`,
   - Dual Weyl / Chern--Pontryagin contraction `R_{abcd} (*R)^{abcd} = GlobalCausalBridges.kerrDualKretschmannCoord M a r (cos θ)`,
   together with `K² + (*K)² = (48 M²)² / Σ⁶` and continuous rational-scalar limits as `θ → 0, π`.

2. **Part B (Killing & Carter Conservation Laws and Exact Radial Equation from the Geodesic ODE):**
   We construct the symmetric Walker--Penrose / Carter Killing tensor `K_{ab}` in frame,
   coordinate, and pole-free global sphere forms; prove its transition invariance across
   ingoing/outgoing EF overlaps; prove the exact Killing tensor equation `∇_{(a} K_{bc)} = 0`
   and Killing vector equations for `∂_v, ∂_φ` directly from the actual Levi-Civita connection;
   prove Euler--Lagrange coordinate naturality linking `GlobalCausalBridges.IsKerrGeodesic` on
   `Attached P` to the EF coordinate geodesic ODE; prove strict conservation (`deriv = 0`) of
   mass-shell `μ` (globally on every chart of `Attached P`), Killing energy `E`, axial angular
   momentum `L_z`, Carter constant `K_c`, and `Q = K_c - (L_z - a E)²`; and derive the exact
   Carter radial equation `Σ² (dr/dτ)² = R_Carter(r)` globally on `E2 × S²`.

3. **Part C (Section 6 — All-Chart Intrinsic Curvature, Global Killing/Carter Conservation Across
   Poles and Corner Spheres, & Unconditional Return into `GlobalCausalBridges`):**
   Using the full all-point stereographic atlas `C2KerrAllChartLocalConnection.allChart P a p`
   (covering EVERY EF chart, BOTH poles, AND ALL outer and inner Kruskal bifurcation corner
   spheres), density of the nonpolar EF locus in every all-chart, and `C³` metric-isometry
   pullback of Levi-Civita connections, Riemann curvature, and covariant derivatives, we lift
   BOTH Part A and Part B globally onto ALL of `Attached P`:
   - **Intrinsic all-chart 4D curvature contractions (`allCoordRicci`, `allCoordKretschmann`,
     `allCoordDualKretschmann`) at EVERY point of `Attached P`** (zero `sin θ ≠ 0` hypothesis;
     poles and all inner/outer corner bifurcation spheres included!): Ricci-flatness (`= 0`),
     exact Kretschmann match (`= attachedKretschmann`), exact squared/signed dual Weyl match
     (`= ±attachedDualKretschmann`), and `K² + (*K)² = (48 M²)² / Σ⁶`.
   - **Global intrinsic Killing fields `ξ, ψ` and Walker--Penrose / Carter Killing tensor `K` on
     ALL of `Attached P`** (including explicit regular analytic Kruskal corner-collar formulas on
     both outer and inner bifurcation collars, compatible across every EF/EF and corner/EF
     overlap), satisfying all-chart Killing equations on every `(a, p, u)`.
   - **Unconditional global 5-invariant conservation and Carter radial law for EVERY
     `IsKerrGeodesic P γ τ₀ T`** on `Attached P` (NO single-chart lift hypothesis, NO `sin θ ≠ 0`
     hypothesis; axis-confined geodesics and corner-sphere crossings are all covered!).
   - **Direct composition into `GlobalCausalBridges.kerr_no_proper_C2_extension_of_confined_endpoint`
     (`kerr_no_proper_C2_extension_from_intrinsic_geodesic`)** removing Carter's radial law and
     shortcut curvature formulas from `hFirstExit`.

**Scope boundary:** Global first-exit geodesic extraction from a purported proper `C²` extension
(`hFirstExit`, now needing ONLY `IsKerrGeodesic` + actual 4D all-chart curvature bound + no
interior endpoint), horizon-root/axis limit convergence of a confined geodesic
(`hConfinedHasEndpoint`), and causal-curve slice intersection for global future domains of
dependence `D⁺` remain external global-analysis inputs in `GlobalCausalBridges`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2000

noncomputable section

open Set Filter Function
open scoped BigOperators Topology Manifold ContDiff Classical Matrix

namespace SixBirdsBH.Singularity.C2.KerrCurvatureAndCarterODE

open SixBirdsQGGR.Continuum
open SixBirdsQGGR.Continuum.C2GlobalSphere
open SixBirdsQGGR.Continuum.C2KerrVaidya
open SixBirdsQGGR.Continuum.C2KerrHorizonTransition
open SixBirdsQGGR.Continuum.C2KerrHorizonTransition.Actual
open SixBirdsQGGR.Continuum.C2CarterRegularEF
open SixBirdsQGGR.Continuum.C2CarterRegularEF.Patches
open SixBirdsQGGR.Continuum.C2KerrCornerAttachment
open SixBirdsQGGR.Continuum.C2KerrAttachedAnalyticAtlas
open SixBirdsQGGR.Continuum.C2KerrAttachedMetric
open SixBirdsQGGR.Continuum.C2KerrAttachedHausdorff
open SixBirdsQGGR.Continuum.C2KerrAttachedRadius
open SixBirdsQGGR.Continuum.C2KerrRingCurvature
open SixBirdsQGGR.Continuum.C2KerrNativeEulerCoordinates
open SixBirdsQGGR.Continuum.C2KerrNativeMusicalChristoffel
open SixBirdsQGGR.Continuum.C2KerrAllChartLocalConnection
open SixBirdsBH.Singularity.C2.GlobalCausalBridges

abbrev E4 := C2KerrRingCurvature.Coord
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-! ### Algebraic Reduction Helper for `(ρ = √Σ, sn = sin θ, c = cos θ)` -/

private lemma kerr_pow_reduce {r a c sn ρ : ℝ}
    (hρ : ρ ^ 2 = r ^ 2 + a ^ 2 * c ^ 2) (hsn : sn ^ 2 = 1 - c ^ 2) :
    (ρ ^ 2 = r ^ 2 + a ^ 2 * c ^ 2) ∧
    (ρ ^ 3 = ρ * (r ^ 2 + a ^ 2 * c ^ 2)) ∧
    (ρ ^ 4 = (r ^ 2 + a ^ 2 * c ^ 2) ^ 2) ∧
    (ρ ^ 5 = ρ * (r ^ 2 + a ^ 2 * c ^ 2) ^ 2) ∧
    (ρ ^ 6 = (r ^ 2 + a ^ 2 * c ^ 2) ^ 3) ∧
    (ρ ^ 7 = ρ * (r ^ 2 + a ^ 2 * c ^ 2) ^ 3) ∧
    (ρ ^ 8 = (r ^ 2 + a ^ 2 * c ^ 2) ^ 4) ∧
    (sn ^ 2 = 1 - c ^ 2) ∧
    (sn ^ 3 = sn * (1 - c ^ 2)) ∧
    (sn ^ 4 = (1 - c ^ 2) ^ 2) ∧
    (sn ^ 5 = sn * (1 - c ^ 2) ^ 2) ∧
    (sn ^ 6 = (1 - c ^ 2) ^ 3) := by
  refine ⟨hρ, ?_, ?_, ?_, ?_, ?_, ?_, hsn, ?_, ?_, ?_, ?_⟩
  · calc ρ ^ 3 = ρ * ρ ^ 2 := by ring
      _ = ρ * (r ^ 2 + a ^ 2 * c ^ 2) := by rw [hρ]
  · calc ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
      _ = (r ^ 2 + a ^ 2 * c ^ 2) ^ 2 := by rw [hρ]
  · calc ρ ^ 5 = ρ * (ρ ^ 2) ^ 2 := by ring
      _ = ρ * (r ^ 2 + a ^ 2 * c ^ 2) ^ 2 := by rw [hρ]
  · calc ρ ^ 6 = (ρ ^ 2) ^ 3 := by ring
      _ = (r ^ 2 + a ^ 2 * c ^ 2) ^ 3 := by rw [hρ]
  · calc ρ ^ 7 = ρ * (ρ ^ 2) ^ 3 := by ring
      _ = ρ * (r ^ 2 + a ^ 2 * c ^ 2) ^ 3 := by rw [hρ]
  · calc ρ ^ 8 = (ρ ^ 2) ^ 4 := by ring
      _ = (r ^ 2 + a ^ 2 * c ^ 2) ^ 4 := by rw [hρ]
  · calc sn ^ 3 = sn * sn ^ 2 := by ring
      _ = sn * (1 - c ^ 2) := by rw [hsn]
  · calc sn ^ 4 = (sn ^ 2) ^ 2 := by ring
      _ = (1 - c ^ 2) ^ 2 := by rw [hsn]
  · calc sn ^ 5 = sn * (sn ^ 2) ^ 2 := by ring
      _ = sn * (1 - c ^ 2) ^ 2 := by rw [hsn]
  · calc sn ^ 6 = (sn ^ 2) ^ 3 := by ring
      _ = (1 - c ^ 2) ^ 3 := by rw [hsn]

/-! ### Section 1: Kerr EF Principal Null Coframe, Dual Frame, and Exact Metric Identity -/

/-- Kerr metric factor `Σ(x) = r² + a² cos²θ` on `E4 = (v, r, θ, φ)`. -/
def kerrSigmaVal (a : ℝ) (x : E4) : ℝ :=
  (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2

theorem kerrSigmaVal_eq_coord (a : ℝ) (x : E4) :
    kerrSigmaVal a x = kerrSigmaCoord a (x 1) (Real.cos (x 2)) := rfl

/-- Positive radial-polar scale `ρ(x) = √Σ(x)`. -/
def kerrRho (a : ℝ) (x : E4) : ℝ :=
  Real.sqrt (kerrSigmaVal a x)

theorem kerrRho_sq {a : ℝ} {x : E4} (hS : 0 < kerrSigmaVal a x) :
    (kerrRho a x) ^ 2 = kerrSigmaVal a x :=
  Real.sq_sqrt hS.le

theorem kerrRho_pos {a : ℝ} {x : E4} (hS : 0 < kerrSigmaVal a x) :
    0 < kerrRho a x :=
  Real.sqrt_pos.mpr hS

theorem kerrRho_ne_zero {a : ℝ} {x : E4} (hS : 0 < kerrSigmaVal a x) :
    kerrRho a x ≠ 0 :=
  ne_of_gt (kerrRho_pos hS)

/-- Constant null-orthonormal frame metric `η = [[0,1,0,0],[1,0,0,0],[0,0,1,0],[0,0,0,1]]`. -/
def kerrEta : Mat4
  | 0, 1 => 1
  | 1, 0 => 1
  | 2, 2 => 1
  | 3, 3 => 1
  | _, _ => 0

theorem kerrEta_symm (a b : Fin 4) : kerrEta a b = kerrEta b a := by
  fin_cases a <;> fin_cases b <;> rfl

theorem kerrEta_mul_self : kerrEta * kerrEta = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, kerrEta, Fin.sum_univ_four]

/-- Eddington--Finkelstein principal null coframe `θ^a_μ` (`rows = frame a`, `cols = coord μ`),
smooth on ALL of `Σ > 0` with NO `Δ = 0` or `sin θ = 0` denominator. -/
def kerrCoframe (s M a : ℝ) (x : E4) : Mat4
  | 0, 0 => 1
  | 0, 3 => -a * (Real.sin (x 2)) ^ 2
  | 1, 0 => -Delta M a (x 1) / (2 * kerrSigmaVal a x)
  | 1, 1 => s
  | 1, 3 => a * Delta M a (x 1) * (Real.sin (x 2)) ^ 2 / (2 * kerrSigmaVal a x)
  | 2, 2 => kerrRho a x
  | 3, 0 => -a * Real.sin (x 2) / kerrRho a x
  | 3, 3 => ((x 1) ^ 2 + a ^ 2) * Real.sin (x 2) / kerrRho a x
  | _, _ => 0

/-- Dual frame `E^μ_a` (`rows = coord μ`, `cols = frame a`), inverse to `kerrCoframe` whenever
`Σ > 0`, `sin θ ≠ 0`, and `s² = 1`. -/
def kerrDualFrame (s M a : ℝ) (x : E4) : Mat4
  | 0, 0 => ((x 1) ^ 2 + a ^ 2) / kerrSigmaVal a x
  | 0, 3 => a * Real.sin (x 2) / kerrRho a x
  | 1, 0 => s * Delta M a (x 1) / (2 * kerrSigmaVal a x)
  | 1, 1 => s
  | 2, 2 => 1 / kerrRho a x
  | 3, 0 => a / kerrSigmaVal a x
  | 3, 3 => 1 / (kerrRho a x * Real.sin (x 2))
  | _, _ => 0

/-- Exact pullback of the constant frame metric `kerrEta` by `kerrCoframe` recovers
`C2KerrRingCurvature.fullMetric s M a x` for ALL `r, θ ∈ ℝ` with `Σ > 0`
(no restriction to the equator, no `Δ ≠ 0` restriction, no `sin θ ≠ 0` restriction). -/
theorem kerrCoframe_metric (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x) :
    (kerrCoframe s M a x)ᵀ * kerrEta * kerrCoframe s M a x = fullMetric s M a x := by
  have hSne : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 ≠ 0 := ne_of_gt hS
  have hρ2 : (kerrRho a x) ^ 2 = (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := kerrRho_sq hS
  have hρne : kerrRho a x ≠ 0 := kerrRho_ne_zero hS
  have hcs : (Real.sin (x 2)) ^ 2 = 1 - (Real.cos (x 2)) ^ 2 := Real.sin_sq (x 2)
  have hred := kerr_pow_reduce hρ2 hcs
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, kerrCoframe, kerrEta, fullMetric,
      kerrSigmaVal, Fin.sum_univ_four, Delta] <;>
    (try field_simp [hSne, hρne]) <;>
    (try ring_nf) <;>
    (try simp only [hred.1, hred.2.2.2.2.2.2.2.1, hred.2.2.2.2.2.2.2.2.2.1]) <;>
    ring

theorem kerrCoframe_metric_entry (s M a : ℝ) (x : E4)
    (hS : 0 < kerrSigmaVal a x) (μ ν : Fin 4) :
    ∑ i, ∑ j, kerrEta i j * kerrCoframe s M a x i μ * kerrCoframe s M a x j ν =
      fullMetric s M a x μ ν := by
  have h := congrFun (congrFun (kerrCoframe_metric s M a x hS) μ) ν
  rw [← h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Direct identification of the coframe metric with `C2KerrHorizonTransition.signedKerr`
on `EulerPoint x` for all `Σ > 0`. -/
theorem kerrCoframe_matches_signedKerr (s M a : ℝ) (x u v : E4)
    (hS : 0 < kerrSigmaVal a x) :
    signedKerr s M a (EulerPoint x) (EulerTangent x u) (EulerTangent x v) =
      ∑ i, ∑ j, kerrEta i j *
        (∑ μ, kerrCoframe s M a x i μ * u μ) * (∑ ν, kerrCoframe s M a x j ν * v ν) := by
  rw [actual_Euler_metric_return, ← fullMetric_pairing]
  simp_rw [← kerrCoframe_metric_entry s M a x hS]
  calc
    ∑ μ, ∑ ν, (∑ i, ∑ j, kerrEta i j * kerrCoframe s M a x i μ * kerrCoframe s M a x j ν) * u μ * v ν
      = ∑ μ, ∑ i, ∑ ν, ∑ j, kerrEta i j * (kerrCoframe s M a x i μ * u μ) * (kerrCoframe s M a x j ν * v ν) := by
        apply Finset.sum_congr rfl; intro μ _
        have hinner : ∀ ν : Fin 4,
            (∑ i, ∑ j, kerrEta i j * kerrCoframe s M a x i μ * kerrCoframe s M a x j ν) * u μ * v ν =
            ∑ i, ∑ j, kerrEta i j * (kerrCoframe s M a x i μ * u μ) * (kerrCoframe s M a x j ν * v ν) := by
          intro ν
          simp only [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          ring
        simp_rw [hinner]
        exact Finset.sum_comm
    _ = ∑ i, ∑ μ, ∑ j, ∑ ν, kerrEta i j * (kerrCoframe s M a x i μ * u μ) * (kerrCoframe s M a x j ν * v ν) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro μ _
        exact Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ μ, ∑ ν, kerrEta i j * (kerrCoframe s M a x i μ * u μ) * (kerrCoframe s M a x j ν * v ν) := by
        apply Finset.sum_congr rfl; intro i _
        exact Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        have h1 : ∀ μ : Fin 4,
            (∑ ν, kerrEta i j * (kerrCoframe s M a x i μ * u μ) * (kerrCoframe s M a x j ν * v ν)) =
            kerrEta i j * (kerrCoframe s M a x i μ * u μ) * (∑ ν, kerrCoframe s M a x j ν * v ν) := by
          intro μ; rw [Finset.mul_sum]
        simp_rw [h1]
        rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Direct identification of the coframe metric with the native attached Kerr metric
`C2KerrAttachedMetric.metric P` on `Attached P`. -/
theorem kerrCoframe_matches_attachedMetric (P : C2KerrCornerAttachment.Parameters)
    (c : Chart) (x u v : E4) (hx : x ∈ eulerRegularSet P) :
    metric P (attachedEuler P c x)
      (mfderiv CoordinateModel NativeModel (attachedEuler P c) x u)
      (mfderiv CoordinateModel NativeModel (attachedEuler P c) x v) =
      ∑ i, ∑ j, kerrEta i j *
        (∑ μ, kerrCoframe (chartSign c) P.M P.a x i μ * u μ) *
        (∑ ν, kerrCoframe (chartSign c) P.M P.a x j ν * v ν) := by
  have hS : 0 < kerrSigmaVal P.a x := (eulerRegularSet_formula P x).mp hx
  rw [attachedEuler_metric_return P c x u v hx, ← actual_Euler_metric_return]
  exact kerrCoframe_matches_signedKerr (chartSign c) P.M P.a x u v hS

theorem kerrCoframe_mul_dualFrame (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) :
    kerrCoframe s M a x * kerrDualFrame s M a x = 1 := by
  have hSne : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 ≠ 0 := ne_of_gt hS
  have hρ2 : (kerrRho a x) ^ 2 = (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := kerrRho_sq hS
  have hρne : kerrRho a x ≠ 0 := kerrRho_ne_zero hS
  have hcs : (Real.sin (x 2)) ^ 2 = 1 - (Real.cos (x 2)) ^ 2 := Real.sin_sq (x 2)
  have hred := kerr_pow_reduce hρ2 hcs
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, kerrCoframe, kerrDualFrame, kerrSigmaVal, Fin.sum_univ_four, Delta] <;>
      (try field_simp [hSne, hρne, hsn]) <;>
      (try ring_nf) <;>
      (try simp only [hred.1, hred.2.2.2.2.2.2.2.1]) <;>
      ring

theorem kerrDualFrame_mul_coframe (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) :
    kerrDualFrame s M a x * kerrCoframe s M a x = 1 :=
  mul_eq_one_comm.mp (kerrCoframe_mul_dualFrame s M a x hs hS hsn)

/-- Determinant of the coframe: `det(θ) = s * Σ * sin θ`. -/
theorem kerrCoframe_det (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x) :
    (kerrCoframe s M a x).det = s * kerrSigmaVal a x * Real.sin (x 2) := by
  have hρne : kerrRho a x ≠ 0 := kerrRho_ne_zero hS
  have hcs : (Real.sin (x 2)) ^ 2 = 1 - (Real.cos (x 2)) ^ 2 := Real.sin_sq (x 2)
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue]
  have h00 : (0 : Fin 4).succAbove 0 = 1 := by decide
  have h01 : (0 : Fin 4).succAbove 1 = 2 := by decide
  have h02 : (0 : Fin 4).succAbove 2 = 3 := by decide
  have h10 : (1 : Fin 4).succAbove 0 = 0 := by decide
  have h11 : (1 : Fin 4).succAbove 1 = 2 := by decide
  have h12 : (1 : Fin 4).succAbove 2 = 3 := by decide
  have h20 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have h21 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have h22 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have h30 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have h31 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have h32 : (3 : Fin 4).succAbove 2 = 2 := by decide
  have hs2 : Fin.succ (2 : Fin 3) = 3 := by decide
  have h3v : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, hs2]
  simp only [kerrCoframe, Fin.val_zero, Fin.val_one, Fin.val_two, h3v,
    pow_zero, pow_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  field_simp [hρne]
  simp only [kerrSigmaVal]
  rw [hcs]
  ring

theorem kerrDualFrame_det (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) :
    (kerrDualFrame s M a x).det = s / (kerrSigmaVal a x * Real.sin (x 2)) := by
  have hmul : (kerrCoframe s M a x).det * (kerrDualFrame s M a x).det = 1 := by
    rw [← Matrix.det_mul, kerrCoframe_mul_dualFrame s M a x hs hS hsn, Matrix.det_one]
  rw [kerrCoframe_det s M a x hS] at hmul
  have hSne : kerrSigmaVal a x ≠ 0 := ne_of_gt hS
  have hsne : s ≠ 0 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  have h1 : (kerrDualFrame s M a x).det = 1 / (s * kerrSigmaVal a x * Real.sin (x 2)) :=
    eq_one_div_of_mul_eq_one_right hmul
  rw [h1]
  field_simp [hsne, hSne, hsn]
  linarith [hs]

/-- Explicit off-equator inverse metric `g^{μν} = E^μ_a η^{ab} E^ν_b`. -/
def kerrFullInverse (s M a : ℝ) (x : E4) : Mat4 :=
  kerrDualFrame s M a x * kerrEta * (kerrDualFrame s M a x)ᵀ

theorem kerrFullInverse_symm (s M a : ℝ) (x : E4) (μ ν : Fin 4) :
    kerrFullInverse s M a x μ ν = kerrFullInverse s M a x ν μ := by
  simp only [kerrFullInverse, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [kerrEta_symm]
  ring

theorem fullMetric_mul_kerrFullInverse (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) :
    fullMetric s M a x * kerrFullInverse s M a x = 1 := by
  rw [← kerrCoframe_metric s M a x hS, kerrFullInverse]
  have h1 := kerrCoframe_mul_dualFrame s M a x hs hS hsn
  have h2 : (kerrCoframe s M a x)ᵀ * (kerrDualFrame s M a x)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, kerrDualFrame_mul_coframe s M a x hs hS hsn, Matrix.transpose_one]
  calc
    (kerrCoframe s M a x)ᵀ * kerrEta * kerrCoframe s M a x *
        (kerrDualFrame s M a x * kerrEta * (kerrDualFrame s M a x)ᵀ)
      = (kerrCoframe s M a x)ᵀ * kerrEta * (kerrCoframe s M a x * kerrDualFrame s M a x) *
          kerrEta * (kerrDualFrame s M a x)ᵀ := by simp only [Matrix.mul_assoc]
    _ = (kerrCoframe s M a x)ᵀ * (kerrEta * kerrEta) * (kerrDualFrame s M a x)ᵀ := by
          rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (kerrCoframe s M a x)ᵀ * (kerrDualFrame s M a x)ᵀ := by
          rw [kerrEta_mul_self, Matrix.mul_one]
    _ = 1 := h2

theorem kerrFullInverse_mul_fullMetric (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) :
    kerrFullInverse s M a x * fullMetric s M a x = 1 :=
  mul_eq_one_comm.mp (fullMetric_mul_kerrFullInverse s M a x hs hS hsn)

/-! ### Section 2: Levi-Civita Spin Connection `kerrSpinConn` and Exact `HasDerivAt` Calculus -/

/-- Lowered spin connection 1-form `ω_{ab, μ}` (`antisymmetric in a, b`), smooth on ALL of `Σ > 0`
with ZERO `Δ = 0` or `sin θ = 0` denominators. -/
def kerrSpinConnLow (s M a : ℝ) (x : E4) : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 1, 0 => -M * s * ((x 1) ^ 2 - a ^ 2 * (Real.cos (x 2)) ^ 2) / (kerrSigmaVal a x) ^ 2
  | 0, 1, 2 => -a ^ 2 * Real.cos (x 2) * Real.sin (x 2) / kerrSigmaVal a x
  | 0, 1, 3 => a * s * (Real.sin (x 2)) ^ 2 *
      (M * ((x 1) ^ 2 - a ^ 2 * (Real.cos (x 2)) ^ 2) + x 1 * kerrSigmaVal a x) / (kerrSigmaVal a x) ^ 2
  | 1, 0, 0 => -(-M * s * ((x 1) ^ 2 - a ^ 2 * (Real.cos (x 2)) ^ 2) / (kerrSigmaVal a x) ^ 2)
  | 1, 0, 2 => -(-a ^ 2 * Real.cos (x 2) * Real.sin (x 2) / kerrSigmaVal a x)
  | 1, 0, 3 => -(a * s * (Real.sin (x 2)) ^ 2 *
      (M * ((x 1) ^ 2 - a ^ 2 * (Real.cos (x 2)) ^ 2) + x 1 * kerrSigmaVal a x) / (kerrSigmaVal a x) ^ 2)
  | 0, 2, 1 => -a ^ 2 * Real.cos (x 2) * s * Real.sin (x 2) / (kerrRho a x * kerrSigmaVal a x)
  | 0, 2, 2 => -x 1 * s * Delta M a (x 1) / (2 * kerrRho a x * kerrSigmaVal a x)
  | 0, 2, 3 => a * Real.cos (x 2) * Real.sin (x 2) * Delta M a (x 1) / (2 * kerrRho a x * kerrSigmaVal a x)
  | 2, 0, 1 => -(-a ^ 2 * Real.cos (x 2) * s * Real.sin (x 2) / (kerrRho a x * kerrSigmaVal a x))
  | 2, 0, 2 => -(-x 1 * s * Delta M a (x 1) / (2 * kerrRho a x * kerrSigmaVal a x))
  | 2, 0, 3 => -(a * Real.cos (x 2) * Real.sin (x 2) * Delta M a (x 1) / (2 * kerrRho a x * kerrSigmaVal a x))
  | 0, 3, 1 => a * x 1 * Real.sin (x 2) / (kerrRho a x * kerrSigmaVal a x)
  | 0, 3, 2 => -a * Real.cos (x 2) * Delta M a (x 1) / (2 * kerrRho a x * kerrSigmaVal a x)
  | 0, 3, 3 => -x 1 * s * Real.sin (x 2) * Delta M a (x 1) / (2 * kerrRho a x * kerrSigmaVal a x)
  | 3, 0, 1 => -(a * x 1 * Real.sin (x 2) / (kerrRho a x * kerrSigmaVal a x))
  | 3, 0, 2 => -(-a * Real.cos (x 2) * Delta M a (x 1) / (2 * kerrRho a x * kerrSigmaVal a x))
  | 3, 0, 3 => -(-x 1 * s * Real.sin (x 2) * Delta M a (x 1) / (2 * kerrRho a x * kerrSigmaVal a x))
  | 1, 2, 2 => -x 1 * s / kerrRho a x
  | 1, 2, 3 => -a * Real.cos (x 2) * Real.sin (x 2) / kerrRho a x
  | 2, 1, 2 => -(-x 1 * s / kerrRho a x)
  | 2, 1, 3 => -(-a * Real.cos (x 2) * Real.sin (x 2) / kerrRho a x)
  | 1, 3, 2 => a * Real.cos (x 2) / kerrRho a x
  | 1, 3, 3 => -x 1 * s * Real.sin (x 2) / kerrRho a x
  | 3, 1, 2 => -(a * Real.cos (x 2) / kerrRho a x)
  | 3, 1, 3 => -(-x 1 * s * Real.sin (x 2) / kerrRho a x)
  | 2, 3, 0 => 2 * M * a * Real.cos (x 2) * x 1 / (kerrSigmaVal a x) ^ 2
  | 2, 3, 1 => a * Real.cos (x 2) * s / kerrSigmaVal a x
  | 2, 3, 3 => -Real.cos (x 2) * (kerrSigmaVal a x * ((x 1) ^ 2 + a ^ 2) +
      2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2) / (kerrSigmaVal a x) ^ 2
  | 3, 2, 0 => -(2 * M * a * Real.cos (x 2) * x 1 / (kerrSigmaVal a x) ^ 2)
  | 3, 2, 1 => -(a * Real.cos (x 2) * s / kerrSigmaVal a x)
  | 3, 2, 3 => -(-Real.cos (x 2) * (kerrSigmaVal a x * ((x 1) ^ 2 + a ^ 2) +
      2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2) / (kerrSigmaVal a x) ^ 2)
  | _, _, _ => 0

theorem kerrSpinConnLow_antisymm (s M a : ℝ) (x : E4) (i j μ : Fin 4) :
    kerrSpinConnLow s M a x i j μ + kerrSpinConnLow s M a x j i μ = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases μ <;> simp [kerrSpinConnLow]

/-- Index involution implementing multiplication by `kerrEta` (`0 ↔ 1`, `2 ↦ 2`, `3 ↦ 3`). -/
def kerrEtaSwap : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 3

/-- Raised spin connection 1-form `ω^i_{j, μ} = ∑ d, η^{id} ω_{dj, μ} = ω_{(η i) j, μ}`. -/
def kerrSpinConn (s M a : ℝ) (x : E4) (i j μ : Fin 4) : ℝ :=
  kerrSpinConnLow s M a x (kerrEtaSwap i) j μ

theorem kerrSpinConn_eq_sum (s M a : ℝ) (x : E4) (i j μ : Fin 4) :
    kerrSpinConn s M a x i j μ = ∑ d, kerrEta i d * kerrSpinConnLow s M a x d j μ := by
  fin_cases i <;> simp [kerrSpinConn, kerrEtaSwap, kerrEta, Fin.sum_univ_four]

theorem kerrEta_mul_kerrSpinConn (s M a : ℝ) (x : E4) (i j μ : Fin 4) :
    ∑ d, kerrEta i d * kerrSpinConn s M a x d j μ = kerrSpinConnLow s M a x i j μ := by
  fin_cases i <;> simp [kerrSpinConn, kerrEtaSwap, kerrEta, Fin.sum_univ_four]

/-- **Exact metric compatibility** of `kerrSpinConn`: `ω_{ij,μ} + ω_{ji,μ} = 0` for all `i, j, μ`. -/
theorem kerrSpinConn_metric_compatible (s M a : ℝ) (x : E4) (i j μ : Fin 4) :
    ∑ d, (kerrEta i d * kerrSpinConn s M a x d j μ +
          kerrEta j d * kerrSpinConn s M a x d i μ) = 0 := by
  rw [Finset.sum_add_distrib, kerrEta_mul_kerrSpinConn, kerrEta_mul_kerrSpinConn]
  exact kerrSpinConnLow_antisymm s M a x i j μ

/-! #### Elementary 1-Variable `HasDerivAt` Building Blocks for `r = x 1` and `θ = x 2` -/

private lemma hasDerivAt_sigma_r (a c r : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 2 + a ^ 2 * c ^ 2) (2 * r) r := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
  have h2 := h1.add (hasDerivAt_const r (a ^ 2 * c ^ 2))
  convert h2 using 1; ring

private lemma hasDerivAt_sigma_th (a r θ : ℝ) :
    HasDerivAt (fun t : ℝ => r ^ 2 + a ^ 2 * (Real.cos t) ^ 2)
      (-2 * a ^ 2 * Real.cos θ * Real.sin θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (Real.cos t) ^ 2)
      (2 * (Real.cos θ) ^ (2 - 1) * (-Real.sin θ)) θ := (Real.hasDerivAt_cos θ).pow 2
  have h2 := (hasDerivAt_const θ (r ^ 2)).add (h1.const_mul (a ^ 2))
  convert h2 using 1; ring

private lemma hasDerivAt_rho_r (a c r : ℝ) (hS : 0 < r ^ 2 + a ^ 2 * c ^ 2) :
    HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + a ^ 2 * c ^ 2))
      (r / Real.sqrt (r ^ 2 + a ^ 2 * c ^ 2)) r := by
  have h := (hasDerivAt_sigma_r a c r).sqrt (ne_of_gt hS)
  convert h using 1; ring

private lemma hasDerivAt_rho_th (a r θ : ℝ) (hS : 0 < r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) :
    HasDerivAt (fun t : ℝ => Real.sqrt (r ^ 2 + a ^ 2 * (Real.cos t) ^ 2))
      (-a ^ 2 * Real.cos θ * Real.sin θ / Real.sqrt (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2)) θ := by
  have h := (hasDerivAt_sigma_th a r θ).sqrt (ne_of_gt hS)
  convert h using 1; ring

private lemma hasDerivAt_delta_r (M a r : ℝ) :
    HasDerivAt (fun t : ℝ => Delta M a t) (2 * r - 2 * M) r := by
  unfold Delta
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
  have h2 : HasDerivAt (fun t : ℝ => 2 * M * t) (2 * M * 1) r := (hasDerivAt_id r).const_mul (2 * M)
  have h3 := (h1.sub h2).add (hasDerivAt_const r (a ^ 2))
  convert h3 using 1; ring

private lemma hasDerivAt_sin_sq (θ : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.sin t) ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
  have h := (Real.hasDerivAt_sin θ).pow 2
  convert h using 1; ring

private lemma coordinateD_of_const_update (f : E4 → ℝ) (x : E4) (k : Fin 4) (C : ℝ)
    (h : ∀ t : ℝ, f (Function.update x k t) = C) : coordinateD f x k = 0 := by
  unfold coordinateD
  have hf : (fun t : ℝ => f (Function.update x k t)) = fun _ => C := funext h
  rw [hf, deriv_const]

/-! #### Exact `HasDerivAt` for `kerrCoframe` and Proof of Cartan's First Structure Equation -/

/-- Explicit radial partial derivative `∂_r θ^a_μ` of `kerrCoframe`. -/
def kerrCoframeDr (M a : ℝ) (x : E4) : Mat4
  | 1, 0 => -((2 * x 1 - 2 * M) * (2 * kerrSigmaVal a x) - Delta M a (x 1) * (4 * x 1)) /
      (2 * kerrSigmaVal a x) ^ 2
  | 1, 3 => a * (Real.sin (x 2)) ^ 2 *
      ((2 * x 1 - 2 * M) * (2 * kerrSigmaVal a x) - Delta M a (x 1) * (4 * x 1)) /
      (2 * kerrSigmaVal a x) ^ 2
  | 2, 2 => x 1 / kerrRho a x
  | 3, 0 => a * Real.sin (x 2) * x 1 / (kerrRho a x * kerrSigmaVal a x)
  | 3, 3 => (2 * x 1 * kerrRho a x - ((x 1) ^ 2 + a ^ 2) * (x 1 / kerrRho a x)) *
      Real.sin (x 2) / kerrSigmaVal a x
  | _, _ => 0

/-- Explicit polar partial derivative `∂_θ θ^a_μ` of `kerrCoframe`. -/
def kerrCoframeDth (M a : ℝ) (x : E4) : Mat4
  | 0, 3 => -2 * a * Real.sin (x 2) * Real.cos (x 2)
  | 1, 0 => Delta M a (x 1) * (-4 * a ^ 2 * Real.cos (x 2) * Real.sin (x 2)) /
      (2 * kerrSigmaVal a x) ^ 2
  | 1, 3 => (a * Delta M a (x 1) * (2 * Real.sin (x 2) * Real.cos (x 2)) * (2 * kerrSigmaVal a x) -
      a * Delta M a (x 1) * (Real.sin (x 2)) ^ 2 * (-4 * a ^ 2 * Real.cos (x 2) * Real.sin (x 2))) /
      (2 * kerrSigmaVal a x) ^ 2
  | 2, 2 => -a ^ 2 * Real.cos (x 2) * Real.sin (x 2) / kerrRho a x
  | 3, 0 => (-a * Real.cos (x 2) * kerrRho a x -
      (-a * Real.sin (x 2)) * (-a ^ 2 * Real.cos (x 2) * Real.sin (x 2) / kerrRho a x)) /
      kerrSigmaVal a x
  | 3, 3 => (((x 1) ^ 2 + a ^ 2) * Real.cos (x 2) * kerrRho a x -
      ((x 1) ^ 2 + a ^ 2) * Real.sin (x 2) * (-a ^ 2 * Real.cos (x 2) * Real.sin (x 2) / kerrRho a x)) /
      kerrSigmaVal a x
  | _, _ => 0

private lemma kerrCoframe_hasDerivAt_r (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x)
    (i μ : Fin 4) :
    HasDerivAt (fun t : ℝ => kerrCoframe s M a (Function.update x 1 t) i μ)
      (kerrCoframeDr M a x i μ) (x 1) := by
  have hS' : 0 < (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := hS
  have hSne : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 ≠ 0 := ne_of_gt hS'
  have hρne : Real.sqrt ((x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hS')
  have hρ2 : (Real.sqrt ((x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2)) ^ 2 =
      (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := Real.sq_sqrt hS'.le
  have hSig := hasDerivAt_sigma_r a (Real.cos (x 2)) (x 1)
  have hRho := hasDerivAt_rho_r a (Real.cos (x 2)) (x 1) hS'
  have hDel := hasDerivAt_delta_r M a (x 1)
  fin_cases i <;> fin_cases μ <;>
    dsimp only [kerrCoframe, kerrCoframeDr, kerrSigmaVal, kerrRho] <;>
    (try simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)])
  all_goals try exact hasDerivAt_const _ _
  · have h := hDel.fun_neg.fun_div (hSig.const_mul 2) (by positivity)
    exact h.congr_deriv (by field_simp [hSne]; ring)
  · have h := ((hDel.const_mul a).mul_const ((Real.sin (x 2)) ^ 2)).fun_div
      (hSig.const_mul 2) (by positivity)
    exact h.congr_deriv (by field_simp [hSne]; ring)
  · exact hRho
  · have h := (hasDerivAt_const (x 1) (-a * Real.sin (x 2))).fun_div hRho hρne
    exact h.congr_deriv (by field_simp [hSne, hρne]; rw [hρ2]; ring)
  · have hr2 : HasDerivAt (fun t : ℝ => (t ^ 2 + a ^ 2) * Real.sin (x 2))
        ((2 * (x 1) ^ (2 - 1) + 0) * Real.sin (x 2)) (x 1) :=
      ((hasDerivAt_pow 2 (x 1)).add (hasDerivAt_const (x 1) (a ^ 2))).mul_const (Real.sin (x 2))
    have h := hr2.fun_div hRho hρne
    exact h.congr_deriv (by field_simp [hSne, hρne]; rw [hρ2]; ring)

private lemma kerrCoframe_hasDerivAt_th (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x)
    (i μ : Fin 4) :
    HasDerivAt (fun t : ℝ => kerrCoframe s M a (Function.update x 2 t) i μ)
      (kerrCoframeDth M a x i μ) (x 2) := by
  have hS' : 0 < (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := hS
  have hSne : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 ≠ 0 := ne_of_gt hS'
  have hρne : Real.sqrt ((x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hS')
  have hρ2 : (Real.sqrt ((x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2)) ^ 2 =
      (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := Real.sq_sqrt hS'.le
  have hSig := hasDerivAt_sigma_th a (x 1) (x 2)
  have hRho := hasDerivAt_rho_th a (x 1) (x 2) hS'
  have hSn2 := hasDerivAt_sin_sq (x 2)
  have hSn := Real.hasDerivAt_sin (x 2)
  fin_cases i <;> fin_cases μ <;>
    dsimp only [kerrCoframe, kerrCoframeDth, kerrSigmaVal, kerrRho] <;>
    (try simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)])
  all_goals try exact hasDerivAt_const _ _
  · have h := hSn2.const_mul (-a)
    exact h.congr_deriv (by ring)
  · have h := (hasDerivAt_const (x 2) (-Delta M a (x 1))).fun_div (hSig.const_mul 2) (by positivity)
    exact h.congr_deriv (by field_simp [hSne]; ring)
  · have h := (hSn2.const_mul (a * Delta M a (x 1))).fun_div (hSig.const_mul 2) (by positivity)
    exact h.congr_deriv (by field_simp [hSne]; ring)
  · exact hRho
  · have h := (hSn.const_mul (-a)).fun_div hRho hρne
    exact h.congr_deriv (by field_simp [hSne, hρne]; rw [hρ2])
  · have h := (hSn.const_mul ((x 1) ^ 2 + a ^ 2)).fun_div hRho hρne
    exact h.congr_deriv (by field_simp [hSne, hρne]; rw [hρ2])

theorem coordinateD_kerrCoframe (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x)
    (i μ k : Fin 4) :
    coordinateD (fun y => kerrCoframe s M a y i μ) x k =
      match k with
      | 0 => 0
      | 1 => kerrCoframeDr M a x i μ
      | 2 => kerrCoframeDth M a x i μ
      | 3 => 0 := by
  fin_cases k
  · exact coordinateD_of_const_update _ x 0 (kerrCoframe s M a x i μ) (fun t => by
      fin_cases i <;> fin_cases μ <;> simp [kerrCoframe, kerrSigmaVal, kerrRho])
  · exact (kerrCoframe_hasDerivAt_r s M a x hS i μ).deriv
  · exact (kerrCoframe_hasDerivAt_th s M a x hS i μ).deriv
  · exact coordinateD_of_const_update _ x 3 (kerrCoframe s M a x i μ) (fun t => by
      fin_cases i <;> fin_cases μ <;> simp [kerrCoframe, kerrSigmaVal, kerrRho])

/-- Helper: Cartan torsion expression `T(i, μ, ν)` is antisymmetric in `(μ, ν)`. -/
private def cartanTorsionExpr (s M a : ℝ) (x : E4) (i μ ν : Fin 4) : ℝ :=
  (match μ with | 0 => 0 | 1 => kerrCoframeDr M a x i ν | 2 => kerrCoframeDth M a x i ν | 3 => 0) -
  (match ν with | 0 => 0 | 1 => kerrCoframeDr M a x i μ | 2 => kerrCoframeDth M a x i μ | 3 => 0) +
  ∑ j, (kerrSpinConn s M a x i j μ * kerrCoframe s M a x j ν -
        kerrSpinConn s M a x i j ν * kerrCoframe s M a x j μ)

private lemma cartanTorsionExpr_antisymm (s M a : ℝ) (x : E4) (i μ ν : Fin 4) :
    cartanTorsionExpr s M a x i ν μ = -cartanTorsionExpr s M a x i μ ν := by
  unfold cartanTorsionExpr
  have hsum : (∑ j, (kerrSpinConn s M a x i j ν * kerrCoframe s M a x j μ -
      kerrSpinConn s M a x i j μ * kerrCoframe s M a x j ν)) =
      -(∑ j, (kerrSpinConn s M a x i j μ * kerrCoframe s M a x j ν -
      kerrSpinConn s M a x i j ν * kerrCoframe s M a x j μ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hsum]; ring

private lemma cartanTorsionExpr_zero_0 (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) :
    cartanTorsionExpr s M a x 0 0 1 = 0 ∧ cartanTorsionExpr s M a x 0 0 2 = 0 ∧
    cartanTorsionExpr s M a x 0 0 3 = 0 ∧ cartanTorsionExpr s M a x 0 1 2 = 0 ∧
    cartanTorsionExpr s M a x 0 1 3 = 0 ∧ cartanTorsionExpr s M a x 0 2 3 = 0 := by
  have hSne : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 ≠ 0 := ne_of_gt hS
  have hρ2 : (kerrRho a x) ^ 2 = (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := kerrRho_sq hS
  have hρne : kerrRho a x ≠ 0 := kerrRho_ne_zero hS
  have hcs : (Real.sin (x 2)) ^ 2 = 1 - (Real.cos (x 2)) ^ 2 := Real.sin_sq (x 2)
  have hsn3 : (Real.sin (x 2)) ^ 3 = Real.sin (x 2) * (1 - (Real.cos (x 2)) ^ 2) := by
    calc (Real.sin (x 2)) ^ 3 = Real.sin (x 2) * (Real.sin (x 2)) ^ 2 := by ring
      _ = _ := by rw [hcs]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [cartanTorsionExpr, Fin.sum_univ_four, kerrSpinConn, kerrEtaSwap, kerrSpinConnLow,
      kerrCoframe, kerrCoframeDr, kerrCoframeDth, kerrSigmaVal, Delta];
     try field_simp [hSne, hρne];
     try ring_nf;
     try simp only [hρ2, hcs, hsn3];
     try ring)

private lemma cartanTorsionExpr_zero_1 (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) :
    cartanTorsionExpr s M a x 1 0 1 = 0 ∧ cartanTorsionExpr s M a x 1 0 2 = 0 ∧
    cartanTorsionExpr s M a x 1 0 3 = 0 ∧ cartanTorsionExpr s M a x 1 1 2 = 0 ∧
    cartanTorsionExpr s M a x 1 1 3 = 0 ∧ cartanTorsionExpr s M a x 1 2 3 = 0 := by
  have hSne : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 ≠ 0 := ne_of_gt hS
  have hρ2 : (kerrRho a x) ^ 2 = (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := kerrRho_sq hS
  have hρne : kerrRho a x ≠ 0 := kerrRho_ne_zero hS
  have hcs : (Real.sin (x 2)) ^ 2 = 1 - (Real.cos (x 2)) ^ 2 := Real.sin_sq (x 2)
  have hsn3 : (Real.sin (x 2)) ^ 3 = Real.sin (x 2) * (1 - (Real.cos (x 2)) ^ 2) := by
    calc (Real.sin (x 2)) ^ 3 = Real.sin (x 2) * (Real.sin (x 2)) ^ 2 := by ring
      _ = _ := by rw [hcs]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [cartanTorsionExpr, Fin.sum_univ_four, kerrSpinConn, kerrEtaSwap, kerrSpinConnLow,
      kerrCoframe, kerrCoframeDr, kerrCoframeDth, kerrSigmaVal, Delta];
     try field_simp [hSne, hρne];
     try ring_nf;
     try simp only [hρ2, hcs, hsn3];
     try ring)

private lemma cartanTorsionExpr_zero_2 (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) :
    cartanTorsionExpr s M a x 2 0 1 = 0 ∧ cartanTorsionExpr s M a x 2 0 2 = 0 ∧
    cartanTorsionExpr s M a x 2 0 3 = 0 ∧ cartanTorsionExpr s M a x 2 1 2 = 0 ∧
    cartanTorsionExpr s M a x 2 1 3 = 0 ∧ cartanTorsionExpr s M a x 2 2 3 = 0 := by
  have hSne : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 ≠ 0 := ne_of_gt hS
  have hρne : kerrRho a x ≠ 0 := kerrRho_ne_zero hS
  have hcs : (Real.sin (x 2)) ^ 2 = 1 - (Real.cos (x 2)) ^ 2 := Real.sin_sq (x 2)
  have hsn3 : (Real.sin (x 2)) ^ 3 = Real.sin (x 2) * (1 - (Real.cos (x 2)) ^ 2) := by
    calc (Real.sin (x 2)) ^ 3 = Real.sin (x 2) * (Real.sin (x 2)) ^ 2 := by ring
      _ = _ := by rw [hcs]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [cartanTorsionExpr, Fin.sum_univ_four, kerrSpinConn, kerrEtaSwap, kerrSpinConnLow,
      kerrCoframe, kerrCoframeDr, kerrCoframeDth, kerrSigmaVal, Delta];
     try field_simp [hSne, hρne];
     try ring_nf;
     try simp only [hsn3];
     try ring)

private lemma cartanTorsionExpr_zero_3 (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) :
    cartanTorsionExpr s M a x 3 0 1 = 0 ∧ cartanTorsionExpr s M a x 3 0 2 = 0 ∧
    cartanTorsionExpr s M a x 3 0 3 = 0 ∧ cartanTorsionExpr s M a x 3 1 2 = 0 ∧
    cartanTorsionExpr s M a x 3 1 3 = 0 ∧ cartanTorsionExpr s M a x 3 2 3 = 0 := by
  have hSne : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 ≠ 0 := ne_of_gt hS
  have hρ2 : (kerrRho a x) ^ 2 = (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := kerrRho_sq hS
  have hρne : kerrRho a x ≠ 0 := kerrRho_ne_zero hS
  have hcs : (Real.sin (x 2)) ^ 2 = 1 - (Real.cos (x 2)) ^ 2 := Real.sin_sq (x 2)
  have hred := kerr_pow_reduce hρ2 hcs
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [cartanTorsionExpr, Fin.sum_univ_four, kerrSpinConn, kerrEtaSwap, kerrSpinConnLow,
      kerrCoframe, kerrCoframeDr, kerrCoframeDth, kerrSigmaVal, Delta];
     try field_simp [hSne, hρne];
     try ring_nf;
     try simp only [hred.1, hred.2.2.2.2.2.2.2.1, hred.2.2.2.2.2.2.2.2.1];
     try ring)

private lemma cartanTorsionExpr_zero_pair (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (i : Fin 4) :
    cartanTorsionExpr s M a x i 0 1 = 0 ∧
    cartanTorsionExpr s M a x i 0 2 = 0 ∧
    cartanTorsionExpr s M a x i 0 3 = 0 ∧
    cartanTorsionExpr s M a x i 1 2 = 0 ∧
    cartanTorsionExpr s M a x i 1 3 = 0 ∧
    cartanTorsionExpr s M a x i 2 3 = 0 := by
  fin_cases i
  · exact cartanTorsionExpr_zero_0 s M a x hs hS
  · exact cartanTorsionExpr_zero_1 s M a x hs hS
  · exact cartanTorsionExpr_zero_2 s M a x hs hS
  · exact cartanTorsionExpr_zero_3 s M a x hs hS

/-- **Cartan's First Structure Equation (exact torsion-freeness):**
`∂_μ θ^i_ν - ∂_ν θ^i_μ + ∑ j, (ω^i_{j,μ} θ^j_ν - ω^i_{j,ν} θ^j_μ) = 0`
for ALL `i, μ, ν : Fin 4` and ALL `r, θ ∈ ℝ` with `Σ > 0` and `s² = 1`
(including horizons `Δ = 0`, negative `r`, off-ring `r = 0`, and both poles). -/
theorem kerrSpinConn_torsion_free (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (i μ ν : Fin 4) :
    coordinateD (fun y => kerrCoframe s M a y i ν) x μ -
      coordinateD (fun y => kerrCoframe s M a y i μ) x ν +
      ∑ j, (kerrSpinConn s M a x i j μ * kerrCoframe s M a x j ν -
            kerrSpinConn s M a x i j ν * kerrCoframe s M a x j μ) = 0 := by
  rw [coordinateD_kerrCoframe s M a x hS i ν μ, coordinateD_kerrCoframe s M a x hS i μ ν]
  change cartanTorsionExpr s M a x i μ ν = 0
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := cartanTorsionExpr_zero_pair s M a x hs hS i
  fin_cases μ <;> fin_cases ν
  · simp [cartanTorsionExpr]
  · exact h01
  · exact h02
  · exact h03
  · change cartanTorsionExpr s M a x i 1 0 = 0; rw [cartanTorsionExpr_antisymm, h01, neg_zero]
  · simp [cartanTorsionExpr]
  · exact h12
  · exact h13
  · change cartanTorsionExpr s M a x i 2 0 = 0; rw [cartanTorsionExpr_antisymm, h02, neg_zero]
  · change cartanTorsionExpr s M a x i 2 1 = 0; rw [cartanTorsionExpr_antisymm, h12, neg_zero]
  · simp [cartanTorsionExpr]
  · exact h23
  · change cartanTorsionExpr s M a x i 3 0 = 0; rw [cartanTorsionExpr_antisymm, h03, neg_zero]
  · change cartanTorsionExpr s M a x i 3 1 = 0; rw [cartanTorsionExpr_antisymm, h13, neg_zero]
  · change cartanTorsionExpr s M a x i 3 2 = 0; rw [cartanTorsionExpr_antisymm, h23, neg_zero]
  · simp [cartanTorsionExpr]

/-! ### Section 3: Coordinate Levi-Civita Christoffel Symbols, Koszul Uniqueness, and Cartan-to-Coordinate Riemann Equivalence -/

/-- Coordinate Christoffel symbols `Γ^λ_{μν}` induced by the Kerr spin connection via the
vielbein postulate: `Γ^λ_{μν} = ∑ i, E^λ_i (∂_μ θ^i_ν + ∑ j, ω^i_{j,μ} θ^j_ν)`. -/
def kerrChristoffel (s M a : ℝ) (x : E4) (lam μ ν : Fin 4) : ℝ :=
  ∑ i, kerrDualFrame s M a x lam i *
    (coordinateD (fun y => kerrCoframe s M a y i ν) x μ +
      ∑ j, kerrSpinConn s M a x i j μ * kerrCoframe s M a x j ν)

/-- **Vielbein postulate:** `∑ λ, θ^i_λ Γ^λ_{μν} = ∂_μ θ^i_ν + ∑ j, ω^i_{j,μ} θ^j_ν`. -/
theorem kerrCoframe_mul_christoffel (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) (i μ ν : Fin 4) :
    ∑ lam, kerrCoframe s M a x i lam * kerrChristoffel s M a x lam μ ν =
      coordinateD (fun y => kerrCoframe s M a y i ν) x μ +
        ∑ j, kerrSpinConn s M a x i j μ * kerrCoframe s M a x j ν := by
  unfold kerrChristoffel
  have hmul : ∀ d : Fin 4,
      ∑ lam, kerrCoframe s M a x i lam * kerrDualFrame s M a x lam d = if i = d then 1 else 0 := by
    intro d
    have h := congrFun (congrFun (kerrCoframe_mul_dualFrame s M a x hs hS hsn) i) d
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  calc
    ∑ lam, kerrCoframe s M a x i lam *
        ∑ d, kerrDualFrame s M a x lam d *
          (coordinateD (fun y => kerrCoframe s M a y d ν) x μ +
            ∑ j, kerrSpinConn s M a x d j μ * kerrCoframe s M a x j ν)
      = ∑ d, (∑ lam, kerrCoframe s M a x i lam * kerrDualFrame s M a x lam d) *
          (coordinateD (fun y => kerrCoframe s M a y d ν) x μ +
            ∑ j, kerrSpinConn s M a x d j μ * kerrCoframe s M a x j ν) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro d _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro lam _
        ring
    _ = ∑ d, (if i = d then (1 : ℝ) else 0) *
          (coordinateD (fun y => kerrCoframe s M a y d ν) x μ +
            ∑ j, kerrSpinConn s M a x d j μ * kerrCoframe s M a x j ν) := by
        apply Finset.sum_congr rfl; intro d _
        rw [hmul d]
    _ = _ := by simp

/-- **Coordinate torsion-freeness (symmetry):** `Γ^λ_{μν} = Γ^λ_{νμ}`. -/
theorem kerrChristoffel_symm (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (lam μ ν : Fin 4) :
    kerrChristoffel s M a x lam μ ν = kerrChristoffel s M a x lam ν μ := by
  unfold kerrChristoffel
  apply Finset.sum_congr rfl; intro i _
  congr 1
  have ht := kerrSpinConn_torsion_free s M a x hs hS i μ ν
  rw [Finset.sum_sub_distrib] at ht
  linarith

private lemma kerrCoframe_differentiableAt_update (s M a : ℝ) (x : E4)
    (hS : 0 < kerrSigmaVal a x) (i ν μ : Fin 4) :
    DifferentiableAt ℝ (fun t : ℝ => kerrCoframe s M a (Function.update x μ t) i ν) (x μ) := by
  fin_cases μ
  · change DifferentiableAt ℝ (fun t : ℝ => kerrCoframe s M a (Function.update x 0 t) i ν) (x 0)
    have hc : (fun t : ℝ => kerrCoframe s M a (Function.update x 0 t) i ν) =
        fun _ => kerrCoframe s M a x i ν :=
      funext fun t => by fin_cases i <;> fin_cases ν <;> simp [kerrCoframe, kerrSigmaVal, kerrRho]
    rw [hc]; exact differentiableAt_const _
  · exact (kerrCoframe_hasDerivAt_r s M a x hS i ν).differentiableAt
  · exact (kerrCoframe_hasDerivAt_th s M a x hS i ν).differentiableAt
  · change DifferentiableAt ℝ (fun t : ℝ => kerrCoframe s M a (Function.update x 3 t) i ν) (x 3)
    have hc : (fun t : ℝ => kerrCoframe s M a (Function.update x 3 t) i ν) =
        fun _ => kerrCoframe s M a x i ν :=
      funext fun t => by fin_cases i <;> fin_cases ν <;> simp [kerrCoframe, kerrSigmaVal, kerrRho]
    rw [hc]; exact differentiableAt_const _

private lemma kerrSigmaVal_open_nhds (a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x) :
    ∀ᶠ y in 𝓝 x, 0 < kerrSigmaVal a y := by
  have hcont : Continuous (kerrSigmaVal a) := by
    unfold kerrSigmaVal
    exact ((continuous_apply 1).pow 2).add
      (continuous_const.mul ((Real.continuous_cos.comp (continuous_apply 2)).pow 2))
  exact (isOpen_lt continuous_const hcont).mem_nhds hS

private lemma kerrSigmaVal_update_pos (a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x) (μ : Fin 4) :
    ∀ᶠ t in 𝓝 (x μ), 0 < kerrSigmaVal a (Function.update x μ t) := by
  have hup : ContinuousAt (Function.update x μ) (x μ) :=
    (hasDerivAt_update x μ (x μ)).continuousAt
  have ht : Tendsto (Function.update x μ) (𝓝 (x μ)) (𝓝 x) := by
    simpa only [Function.update_eq_self] using hup.tendsto
  exact ht.eventually (kerrSigmaVal_open_nhds a x hS)

/-- **Coordinate metric compatibility:**
`∂_μ g_{νρ} = ∑ λ, (g_{λρ} Γ^λ_{μν} + g_{νλ} Γ^λ_{μρ})`. -/
theorem kerrChristoffel_metric_compat (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) (μ ν ρ : Fin 4) :
    actualFirstJet s M a x μ ν ρ =
      ∑ lam, (fullMetric s M a x lam ρ * kerrChristoffel s M a x lam μ ν +
              fullMetric s M a x ν lam * kerrChristoffel s M a x lam μ ρ) := by
  have hev : (fun t : ℝ => fullMetric s M a (Function.update x μ t) ν ρ) =ᶠ[𝓝 (x μ)]
      (fun t : ℝ => ∑ i, ∑ j, kerrEta i j *
        kerrCoframe s M a (Function.update x μ t) i ν *
        kerrCoframe s M a (Function.update x μ t) j ρ) := by
    filter_upwards [kerrSigmaVal_update_pos a x hS μ] with t ht
    exact (kerrCoframe_metric_entry s M a (Function.update x μ t) ht ν ρ).symm
  have hderiv_jet : actualFirstJet s M a x μ ν ρ =
      ∑ i, ∑ j, kerrEta i j *
        (coordinateD (fun y => kerrCoframe s M a y i ν) x μ * kerrCoframe s M a x j ρ +
         kerrCoframe s M a x i ν * coordinateD (fun y => kerrCoframe s M a y j ρ) x μ) := by
    unfold actualFirstJet coordinateD
    rw [hev.deriv_eq]
    have hd : ∀ i j : Fin 4,
        HasDerivAt (fun t : ℝ => kerrEta i j *
            kerrCoframe s M a (Function.update x μ t) i ν *
            kerrCoframe s M a (Function.update x μ t) j ρ)
          (kerrEta i j *
            (deriv (fun t : ℝ => kerrCoframe s M a (Function.update x μ t) i ν) (x μ) *
              kerrCoframe s M a x j ρ +
             kerrCoframe s M a x i ν *
              deriv (fun t : ℝ => kerrCoframe s M a (Function.update x μ t) j ρ) (x μ))) (x μ) := by
      intro i j
      have hi := (kerrCoframe_differentiableAt_update s M a x hS i ν μ).hasDerivAt
      have hj := (kerrCoframe_differentiableAt_update s M a x hS j ρ μ).hasDerivAt
      have hmul := (hi.const_mul (kerrEta i j)).mul hj
      have hup_eq : Function.update x μ (x μ) = x := Function.update_eq_self μ x
      simp only [hup_eq] at hmul
      exact hmul.congr_deriv (by ring)
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ i, ∑ j, kerrEta i j *
          kerrCoframe s M a (Function.update x μ t) i ν *
          kerrCoframe s M a (Function.update x μ t) j ρ)
        (∑ i, ∑ j, kerrEta i j *
          (deriv (fun t : ℝ => kerrCoframe s M a (Function.update x μ t) i ν) (x μ) *
            kerrCoframe s M a x j ρ +
           kerrCoframe s M a x i ν *
            deriv (fun t : ℝ => kerrCoframe s M a (Function.update x μ t) j ρ) (x μ))) (x μ) :=
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hd i j
    exact hsum.deriv
  rw [hderiv_jet]
  have hvb : ∀ i α : Fin 4,
      coordinateD (fun y => kerrCoframe s M a y i α) x μ =
        ∑ lam, kerrCoframe s M a x i lam * kerrChristoffel s M a x lam μ α -
        ∑ d, kerrSpinConn s M a x i d μ * kerrCoframe s M a x d α := by
    intro i α
    linarith [kerrCoframe_mul_christoffel s M a x hs hS hsn i μ α]
  have h1 : ∀ i j : Fin 4,
      kerrEta i j *
        (coordinateD (fun y => kerrCoframe s M a y i ν) x μ * kerrCoframe s M a x j ρ +
         kerrCoframe s M a x i ν * coordinateD (fun y => kerrCoframe s M a y j ρ) x μ) =
      (∑ lam, kerrEta i j * kerrCoframe s M a x i lam * kerrCoframe s M a x j ρ *
          kerrChristoffel s M a x lam μ ν) +
      (∑ lam, kerrEta i j * kerrCoframe s M a x i ν * kerrCoframe s M a x j lam *
          kerrChristoffel s M a x lam μ ρ) -
      (∑ d, kerrEta i j * kerrSpinConn s M a x i d μ * kerrCoframe s M a x d ν *
          kerrCoframe s M a x j ρ) -
      (∑ d, kerrEta i j * kerrCoframe s M a x i ν * kerrSpinConn s M a x j d μ *
          kerrCoframe s M a x d ρ) := by
    intro i j
    rw [hvb i ν, hvb j ρ]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul, mul_add]
    have ha : (∑ lam, kerrEta i j * (kerrCoframe s M a x i lam * kerrChristoffel s M a x lam μ ν *
          kerrCoframe s M a x j ρ)) =
        ∑ lam, kerrEta i j * kerrCoframe s M a x i lam * kerrCoframe s M a x j ρ *
          kerrChristoffel s M a x lam μ ν :=
      Finset.sum_congr rfl fun _ _ => by ring
    have hb : (∑ lam, kerrEta i j * (kerrCoframe s M a x i ν *
          (kerrCoframe s M a x j lam * kerrChristoffel s M a x lam μ ρ))) =
        ∑ lam, kerrEta i j * kerrCoframe s M a x i ν * kerrCoframe s M a x j lam *
          kerrChristoffel s M a x lam μ ρ :=
      Finset.sum_congr rfl fun _ _ => by ring
    have hc : (∑ d, kerrEta i j * (kerrSpinConn s M a x i d μ * kerrCoframe s M a x d ν *
          kerrCoframe s M a x j ρ)) =
        ∑ d, kerrEta i j * kerrSpinConn s M a x i d μ * kerrCoframe s M a x d ν *
          kerrCoframe s M a x j ρ :=
      Finset.sum_congr rfl fun _ _ => by ring
    have hd : (∑ d, kerrEta i j * (kerrCoframe s M a x i ν *
          (kerrSpinConn s M a x j d μ * kerrCoframe s M a x d ρ))) =
        ∑ d, kerrEta i j * kerrCoframe s M a x i ν * kerrSpinConn s M a x j d μ *
          kerrCoframe s M a x d ρ :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [ha, hb, hc, hd]
    ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  -- Collapse the two Γ sums using kerrCoframe_metric_entry
  have hG1 : (∑ i, ∑ j, ∑ lam, kerrEta i j * kerrCoframe s M a x i lam * kerrCoframe s M a x j ρ *
      kerrChristoffel s M a x lam μ ν) =
      ∑ lam, fullMetric s M a x lam ρ * kerrChristoffel s M a x lam μ ν := by
    calc
      ∑ i, ∑ j, ∑ lam, kerrEta i j * kerrCoframe s M a x i lam * kerrCoframe s M a x j ρ *
          kerrChristoffel s M a x lam μ ν
        = ∑ i, ∑ lam, ∑ j, kerrEta i j * kerrCoframe s M a x i lam * kerrCoframe s M a x j ρ *
            kerrChristoffel s M a x lam μ ν :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ lam, ∑ i, ∑ j, kerrEta i j * kerrCoframe s M a x i lam * kerrCoframe s M a x j ρ *
            kerrChristoffel s M a x lam μ ν := Finset.sum_comm
      _ = ∑ lam, (∑ i, ∑ j, kerrEta i j * kerrCoframe s M a x i lam * kerrCoframe s M a x j ρ) *
            kerrChristoffel s M a x lam μ ν := by
          apply Finset.sum_congr rfl; intro lam _
          simp only [Finset.sum_mul]
      _ = _ := by
          apply Finset.sum_congr rfl; intro lam _
          rw [kerrCoframe_metric_entry s M a x hS lam ρ]
  have hG2 : (∑ i, ∑ j, ∑ lam, kerrEta i j * kerrCoframe s M a x i ν * kerrCoframe s M a x j lam *
      kerrChristoffel s M a x lam μ ρ) =
      ∑ lam, fullMetric s M a x ν lam * kerrChristoffel s M a x lam μ ρ := by
    calc
      ∑ i, ∑ j, ∑ lam, kerrEta i j * kerrCoframe s M a x i ν * kerrCoframe s M a x j lam *
          kerrChristoffel s M a x lam μ ρ
        = ∑ i, ∑ lam, ∑ j, kerrEta i j * kerrCoframe s M a x i ν * kerrCoframe s M a x j lam *
            kerrChristoffel s M a x lam μ ρ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ lam, ∑ i, ∑ j, kerrEta i j * kerrCoframe s M a x i ν * kerrCoframe s M a x j lam *
            kerrChristoffel s M a x lam μ ρ := Finset.sum_comm
      _ = ∑ lam, (∑ i, ∑ j, kerrEta i j * kerrCoframe s M a x i ν * kerrCoframe s M a x j lam) *
            kerrChristoffel s M a x lam μ ρ := by
          apply Finset.sum_congr rfl; intro lam _
          simp only [Finset.sum_mul]
      _ = _ := by
          apply Finset.sum_congr rfl; intro lam _
          rw [kerrCoframe_metric_entry s M a x hS ν lam]
  -- Cancel the two ω sums using kerrSpinConn_metric_compatible
  have hW : (∑ i, ∑ j, ∑ d, kerrEta i j * kerrSpinConn s M a x i d μ * kerrCoframe s M a x d ν *
      kerrCoframe s M a x j ρ) +
      (∑ i, ∑ j, ∑ d, kerrEta i j * kerrCoframe s M a x i ν * kerrSpinConn s M a x j d μ *
      kerrCoframe s M a x d ρ) = 0 := by
    -- Reindex first sum: (i, j, d) -> (a = d, b = j, c = i)
    have hW1 : (∑ i, ∑ j, ∑ d, kerrEta i j * kerrSpinConn s M a x i d μ * kerrCoframe s M a x d ν *
        kerrCoframe s M a x j ρ) =
        ∑ d, ∑ j, (∑ i, kerrEta j i * kerrSpinConn s M a x i d μ) *
          kerrCoframe s M a x d ν * kerrCoframe s M a x j ρ := by
      calc
        _ = ∑ i, ∑ d, ∑ j, kerrEta i j * kerrSpinConn s M a x i d μ * kerrCoframe s M a x d ν *
              kerrCoframe s M a x j ρ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ d, ∑ i, ∑ j, kerrEta i j * kerrSpinConn s M a x i d μ * kerrCoframe s M a x d ν *
              kerrCoframe s M a x j ρ := Finset.sum_comm
        _ = ∑ d, ∑ j, ∑ i, kerrEta i j * kerrSpinConn s M a x i d μ * kerrCoframe s M a x d ν *
              kerrCoframe s M a x j ρ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro d _
            apply Finset.sum_congr rfl; intro j _
            simp only [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _
            rw [kerrEta_symm j i]
    -- Reindex second sum: (i, j, d) -> (d = i, j = d, i = j)
    have hW2 : (∑ i, ∑ j, ∑ d, kerrEta i j * kerrCoframe s M a x i ν * kerrSpinConn s M a x j d μ *
        kerrCoframe s M a x d ρ) =
        ∑ d, ∑ j, (∑ i, kerrEta d i * kerrSpinConn s M a x i j μ) *
          kerrCoframe s M a x d ν * kerrCoframe s M a x j ρ := by
      calc
        _ = ∑ d, ∑ i, ∑ j, kerrEta d i * kerrCoframe s M a x d ν * kerrSpinConn s M a x i j μ *
              kerrCoframe s M a x j ρ := rfl
        _ = ∑ d, ∑ j, ∑ i, kerrEta d i * kerrCoframe s M a x d ν * kerrSpinConn s M a x i j μ *
              kerrCoframe s M a x j ρ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro d _
            apply Finset.sum_congr rfl; intro j _
            simp only [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _
            ring
    rw [hW1, hW2, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro d _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro j _
    have hmc := kerrSpinConn_metric_compatible s M a x d j μ
    rw [Finset.sum_add_distrib] at hmc
    calc
      (∑ i, kerrEta j i * kerrSpinConn s M a x i d μ) * kerrCoframe s M a x d ν *
          kerrCoframe s M a x j ρ +
        (∑ i, kerrEta d i * kerrSpinConn s M a x i j μ) * kerrCoframe s M a x d ν *
          kerrCoframe s M a x j ρ
        = ((∑ i, kerrEta d i * kerrSpinConn s M a x i j μ) +
           (∑ i, kerrEta j i * kerrSpinConn s M a x i d μ)) *
          kerrCoframe s M a x d ν * kerrCoframe s M a x j ρ := by ring
      _ = 0 := by rw [hmc]; ring
  rw [hG1, hG2]
  linarith [hW]

/-- **Koszul uniqueness theorem (Levi-Civita identification):**
`kerrChristoffel` satisfies the literal coordinate Koszul identity
`∑ λ, g_{σλ} Γ^λ_{μν} = actualFirstKind s M a x σ μ ν`, proving that the Cartan spin connection
uniquely determines the true 4D Levi-Civita connection of `fullMetric s M a`. -/
theorem kerrChristoffel_eq_actualFirstKind (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) (σ μ ν : Fin 4) :
    ∑ lam, fullMetric s M a x σ lam * kerrChristoffel s M a x lam μ ν =
      actualFirstKind s M a x σ μ ν := by
  unfold actualFirstKind
  rw [kerrChristoffel_metric_compat s M a x hs hS hsn μ σ ν,
      kerrChristoffel_metric_compat s M a x hs hS hsn ν σ μ,
      kerrChristoffel_metric_compat s M a x hs hS hsn σ μ ν]
  have h1 : ∀ lam : Fin 4,
      fullMetric s M a x lam ν * kerrChristoffel s M a x lam μ σ +
      fullMetric s M a x σ lam * kerrChristoffel s M a x lam μ ν +
      (fullMetric s M a x lam μ * kerrChristoffel s M a x lam ν σ +
       fullMetric s M a x σ lam * kerrChristoffel s M a x lam ν μ) -
      (fullMetric s M a x lam ν * kerrChristoffel s M a x lam σ μ +
       fullMetric s M a x μ lam * kerrChristoffel s M a x lam σ ν) =
      2 * (fullMetric s M a x σ lam * kerrChristoffel s M a x lam μ ν) := by
    intro lam
    rw [kerrChristoffel_symm s M a x hs hS lam ν μ,
        kerrChristoffel_symm s M a x hs hS lam σ μ,
        kerrChristoffel_symm s M a x hs hS lam σ ν,
        fullMetric_symmetric s M a x μ lam]
    ring
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp_rw [h1]
  rw [← Finset.mul_sum]
  ring

/-- Explicit raised Koszul formula `Γ^λ_{μν} = ∑ σ, g^{λσ} Γ_{σ,μν}`. -/
theorem kerrChristoffel_eq_raised_actualFirstKind (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) (lam μ ν : Fin 4) :
    kerrChristoffel s M a x lam μ ν =
      ∑ σ, kerrFullInverse s M a x lam σ * actualFirstKind s M a x σ μ ν := by
  simp_rw [← kerrChristoffel_eq_actualFirstKind s M a x hs hS hsn _ μ ν]
  have hmul : ∀ τ : Fin 4,
      ∑ σ, kerrFullInverse s M a x lam σ * fullMetric s M a x σ τ = if lam = τ then 1 else 0 := by
    intro τ
    have h := congrFun (congrFun (kerrFullInverse_mul_fullMetric s M a x hs hS hsn) lam) τ
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  calc
    kerrChristoffel s M a x lam μ ν
      = ∑ τ, (if lam = τ then (1 : ℝ) else 0) * kerrChristoffel s M a x τ μ ν := by simp
    _ = ∑ τ, (∑ σ, kerrFullInverse s M a x lam σ * fullMetric s M a x σ τ) *
          kerrChristoffel s M a x τ μ ν := by
        apply Finset.sum_congr rfl; intro τ _; rw [hmul τ]
    _ = ∑ σ, kerrFullInverse s M a x lam σ *
          ∑ τ, fullMetric s M a x σ τ * kerrChristoffel s M a x τ μ ν := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro σ _
        apply Finset.sum_congr rfl; intro τ _
        ring

/-- **Direct match with the native Levi-Civita connection on `Attached P`:**
Pushing `kerrChristoffel` forward through `attachedDerivativeEquiv P c x hx hsn` yields literally
`C2KerrNativeMusicalChristoffel.nativeChristoffel P c x hx hsn μ ν` at every regular nonpolar
point (arbitrary signed `r`, arbitrary `θ` with `sin θ ≠ 0`, arbitrary `Δ`). -/
theorem kerrChristoffel_matches_nativeChristoffel (P : C2KerrCornerAttachment.Parameters)
    (c : Chart) (x : E4) (hx : x ∈ eulerRegularSet P) (hsn : Real.sin (x 2) ≠ 0) (μ ν : Fin 4) :
    attachedDerivativeEquiv P c x hx hsn
      (fun lam => kerrChristoffel (chartSign c) P.M P.a x lam μ ν) =
      nativeChristoffel P c x hx hsn μ ν := by
  have hS : 0 < kerrSigmaVal P.a x := (eulerRegularSet_formula P x).mp hx
  apply nativeChristoffel_unique P c x hx hsn μ ν
  intro u
  change metric P (attachedEuler P c x)
    (mfderiv CoordinateModel NativeModel (attachedEuler P c) x _)
    (mfderiv CoordinateModel NativeModel (attachedEuler P c) x u) = _
  rw [attachedEuler_fullMetric_return P c x _ u hx]
  calc
    ∑ lam, ∑ σ, fullMetric (chartSign c) P.M P.a x lam σ *
        kerrChristoffel (chartSign c) P.M P.a x lam μ ν * u σ
      = ∑ σ, (∑ lam, fullMetric (chartSign c) P.M P.a x σ lam *
          kerrChristoffel (chartSign c) P.M P.a x lam μ ν) * u σ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro σ _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro lam _
        rw [fullMetric_symmetric (chartSign c) P.M P.a x lam σ]
    _ = ∑ σ, actualFirstKind (chartSign c) P.M P.a x σ μ ν * u σ := by
        apply Finset.sum_congr rfl; intro σ _
        rw [kerrChristoffel_eq_actualFirstKind (chartSign c) P.M P.a x
          (chartSign_square c) hS hsn σ μ ν]

/-! #### `C²` Regularity, Clairaut Symmetry, and Exact Cartan-to-Coordinate Riemann Equivalence -/

private lemma kerrSigmaVal_contDiffAt (a : ℝ) (x : E4) :
    ContDiffAt ℝ 2 (kerrSigmaVal a) x := by
  unfold kerrSigmaVal
  have h1 : ContDiffAt ℝ 2 (fun y : E4 => y 1) x := (contDiff_apply ℝ ℝ 1).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun y : E4 => y 2) x := (contDiff_apply ℝ ℝ 2).contDiffAt
  exact (h1.pow 2).add (contDiffAt_const.mul ((Real.contDiff_cos.contDiffAt.comp x h2).pow 2))

private lemma kerrRho_contDiffAt (a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x) :
    ContDiffAt ℝ 2 (kerrRho a) x :=
  (kerrSigmaVal_contDiffAt a x).sqrt (ne_of_gt hS)

private lemma kerrCoframe_contDiffAt (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x)
    (i μ : Fin 4) : ContDiffAt ℝ 2 (fun y : E4 => kerrCoframe s M a y i μ) x := by
  have hSne : kerrSigmaVal a x ≠ 0 := ne_of_gt hS
  have hρne : kerrRho a x ≠ 0 := kerrRho_ne_zero hS
  have h1 : ContDiffAt ℝ 2 (fun y : E4 => y 1) x := (contDiff_apply ℝ ℝ 1).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun y : E4 => y 2) x := (contDiff_apply ℝ ℝ 2).contDiffAt
  have hSig := kerrSigmaVal_contDiffAt a x
  have hRho := kerrRho_contDiffAt a x hS
  have hSin : ContDiffAt ℝ 2 (fun y : E4 => Real.sin (y 2)) x :=
    Real.contDiff_sin.contDiffAt.comp x h2
  have hDel : ContDiffAt ℝ 2 (fun y : E4 => Delta M a (y 1)) x := by
    unfold Delta
    exact ((h1.pow 2).sub ((contDiffAt_const.mul h1))).add contDiffAt_const
  fin_cases i <;> fin_cases μ <;> dsimp only [kerrCoframe]
  all_goals try exact contDiffAt_const
  · exact contDiffAt_const.mul (hSin.pow 2)
  · exact hDel.neg.div (contDiffAt_const.mul hSig) (by positivity)
  · exact ((contDiffAt_const.mul hDel).mul (hSin.pow 2)).div
      (contDiffAt_const.mul hSig) (by positivity)
  · exact hRho
  · exact (contDiffAt_const.mul hSin).div hRho hρne
  · exact (((h1.pow 2).add contDiffAt_const).mul hSin).div hRho hρne

private lemma contDiffAt_two_eventually_differentiableAt {f : E4 → ℝ} {x : E4}
    (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  obtain ⟨U, hU, hC⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
  filter_upwards [hVo.mem_nhds hxV] with y hy
  exact ((hC.mono hVU).contDiffAt (hVo.mem_nhds hy)).differentiableAt (by simp)

private lemma contDiffAt_two_fderiv_differentiableAt {f : E4 → ℝ} {x : E4}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  (hf.fderiv_right (m := 1) (by rfl)).differentiableAt (by simp)

/-- General Clairaut symmetry for `coordinateD` of any `C²` function `f : E4 → ℝ`. -/
private lemma coordinateD_comm_of_contDiffAt {f : E4 → ℝ} {x : E4} (hf : ContDiffAt ℝ 2 f x)
    (μ ν : Fin 4) :
    coordinateD (fun y => coordinateD f y ν) x μ = coordinateD (fun y => coordinateD f y μ) x ν := by
  have hdiff_ev := contDiffAt_two_eventually_differentiableAt hf
  have hev : ∀ k : Fin 4, (fun y => coordinateD f y k) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y (coordinateVector k)) := by
    intro k
    filter_upwards [hdiff_ev] with y hy
    exact C2KerrNativeFieldMetricCompatibility.coordinateD_fderiv f y hy k
  have hf' := contDiffAt_two_fderiv_differentiableAt hf
  have hstep : ∀ a b : Fin 4,
      coordinateD (fun y => coordinateD f y b) x a =
        fderiv ℝ (fderiv ℝ f) x (coordinateVector a) (coordinateVector b) := by
    intro a b
    have hup : Tendsto (Function.update x a) (𝓝 (x a)) (𝓝 x) := by
      simpa only [Function.update_eq_self] using (hasDerivAt_update x a (x a)).continuousAt.tendsto
    have h1 : coordinateD (fun y => coordinateD f y b) x a =
        coordinateD (fun y => fderiv ℝ f y (coordinateVector b)) x a := by
      unfold coordinateD
      exact Filter.EventuallyEq.deriv_eq (hup.eventually (hev b))
    rw [h1]
    have hclm : DifferentiableAt ℝ (fun y => fderiv ℝ f y (coordinateVector b)) x :=
      ((ContinuousLinearMap.apply ℝ ℝ (coordinateVector b)).hasFDerivAt.comp x hf'.hasFDerivAt).differentiableAt
    rw [C2KerrNativeFieldMetricCompatibility.coordinateD_fderiv _ x hclm a]
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (coordinateVector b)).hasFDerivAt.comp x hf'.hasFDerivAt
    change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ (coordinateVector b)) ∘ fderiv ℝ f) x
      (coordinateVector a) = _
    rw [hcomp.fderiv]
    rfl
  rw [hstep μ ν, hstep ν μ]
  exact hf.isSymmSndFDerivAt (by simp) (coordinateVector μ) (coordinateVector ν)

/-- **Cartan curvature 2-form `R^i_{j, μν}`** computed from actual `coordinateD` derivatives of
the spin connection `kerrSpinConn`. -/
def cartanCurv (s M a : ℝ) (x : E4) (i j μ ν : Fin 4) : ℝ :=
  coordinateD (fun y => kerrSpinConn s M a y i j ν) x μ -
  coordinateD (fun y => kerrSpinConn s M a y i j μ) x ν +
  ∑ d, (kerrSpinConn s M a x i d μ * kerrSpinConn s M a x d j ν -
        kerrSpinConn s M a x i d ν * kerrSpinConn s M a x d j μ)

/-- **Exact coordinate Riemann curvature tensor `R^λ_{ρ μ ν}`** computed from actual
`coordinateD` derivatives of the Levi-Civita Christoffel symbols `kerrChristoffel`. -/
def coordRiemann (s M a : ℝ) (x : E4) (lam ρ μ ν : Fin 4) : ℝ :=
  coordinateD (fun y => kerrChristoffel s M a y lam ν ρ) x μ -
  coordinateD (fun y => kerrChristoffel s M a y lam μ ρ) x ν +
  ∑ σ, (kerrChristoffel s M a x lam μ σ * kerrChristoffel s M a x σ ν ρ -
        kerrChristoffel s M a x lam ν σ * kerrChristoffel s M a x σ μ ρ)

/-- Lowered coordinate Riemann curvature tensor `R_{σ ρ μ ν} = ∑ λ, g_{σ λ} R^λ_{ρ μ ν}`. -/
def coordRiemannLow (s M a : ℝ) (x : E4) (σ ρ μ ν : Fin 4) : ℝ :=
  ∑ lam, fullMetric s M a x σ lam * coordRiemann s M a x lam ρ μ ν

private lemma kerrSpinConnLow_contDiffAt_upper (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x) :
    (∀ μ, ContDiffAt ℝ 1 (fun y => kerrSpinConnLow s M a y 0 1 μ) x) ∧
    (∀ μ, ContDiffAt ℝ 1 (fun y => kerrSpinConnLow s M a y 0 2 μ) x) ∧
    (∀ μ, ContDiffAt ℝ 1 (fun y => kerrSpinConnLow s M a y 0 3 μ) x) ∧
    (∀ μ, ContDiffAt ℝ 1 (fun y => kerrSpinConnLow s M a y 1 2 μ) x) ∧
    (∀ μ, ContDiffAt ℝ 1 (fun y => kerrSpinConnLow s M a y 1 3 μ) x) ∧
    (∀ μ, ContDiffAt ℝ 1 (fun y => kerrSpinConnLow s M a y 2 3 μ) x) := by
  have hSne : kerrSigmaVal a x ≠ 0 := ne_of_gt hS
  have hρne : kerrRho a x ≠ 0 := kerrRho_ne_zero hS
  have h2ρS : 2 * kerrRho a x * kerrSigmaVal a x ≠ 0 := by positivity
  have hρS : kerrRho a x * kerrSigmaVal a x ≠ 0 := mul_ne_zero hρne hSne
  have hS2 : (kerrSigmaVal a x) ^ 2 ≠ 0 := pow_ne_zero 2 hSne
  have h1 : ContDiffAt ℝ 1 (fun y : E4 => y 1) x := (contDiff_apply ℝ ℝ 1).contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun y : E4 => y 2) x := (contDiff_apply ℝ ℝ 2).contDiffAt
  have hSig : ContDiffAt ℝ 1 (kerrSigmaVal a) x := (kerrSigmaVal_contDiffAt a x).of_le (by simp)
  have hRho : ContDiffAt ℝ 1 (kerrRho a) x := (kerrRho_contDiffAt a x hS).of_le (by simp)
  have hCos : ContDiffAt ℝ 1 (fun y : E4 => Real.cos (y 2)) x :=
    Real.contDiff_cos.contDiffAt.comp x h2
  have hSin : ContDiffAt ℝ 1 (fun y : E4 => Real.sin (y 2)) x :=
    Real.contDiff_sin.contDiffAt.comp x h2
  have hDel : ContDiffAt ℝ 1 (fun y : E4 => Delta M a (y 1)) x := by
    unfold Delta
    exact ((h1.pow 2).sub (contDiffAt_const.mul h1)).add contDiffAt_const
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ; fin_cases μ <;> dsimp only [kerrSpinConnLow]
    · exact (contDiffAt_const.mul ((h1.pow 2).sub (contDiffAt_const.mul (hCos.pow 2)))).div
        (hSig.pow 2) hS2
    · exact contDiffAt_const
    · exact ((contDiffAt_const.mul hCos).mul hSin).div hSig hSne
    · exact ((contDiffAt_const.mul (hSin.pow 2)).mul
        ((contDiffAt_const.mul ((h1.pow 2).sub (contDiffAt_const.mul (hCos.pow 2)))).add
          (h1.mul hSig))).div (hSig.pow 2) hS2
  · intro μ; fin_cases μ <;> dsimp only [kerrSpinConnLow]
    · exact contDiffAt_const
    · exact (((contDiffAt_const.mul hCos).mul contDiffAt_const).mul hSin).div (hRho.mul hSig) hρS
    · exact ((h1.neg.mul contDiffAt_const).mul hDel).div ((contDiffAt_const.mul hRho).mul hSig) h2ρS
    · exact (((contDiffAt_const.mul hCos).mul hSin).mul hDel).div
        ((contDiffAt_const.mul hRho).mul hSig) h2ρS
  · intro μ; fin_cases μ <;> dsimp only [kerrSpinConnLow]
    · exact contDiffAt_const
    · exact ((contDiffAt_const.mul h1).mul hSin).div (hRho.mul hSig) hρS
    · exact ((contDiffAt_const.mul hCos).mul hDel).div ((contDiffAt_const.mul hRho).mul hSig) h2ρS
    · exact (((h1.neg.mul contDiffAt_const).mul hSin).mul hDel).div
        ((contDiffAt_const.mul hRho).mul hSig) h2ρS
  · intro μ; fin_cases μ <;> dsimp only [kerrSpinConnLow]
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact (h1.neg.mul contDiffAt_const).div hRho hρne
    · exact ((contDiffAt_const.mul hCos).mul hSin).div hRho hρne
  · intro μ; fin_cases μ <;> dsimp only [kerrSpinConnLow]
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact (contDiffAt_const.mul hCos).div hRho hρne
    · exact ((h1.neg.mul contDiffAt_const).mul hSin).div hRho hρne
  · intro μ; fin_cases μ <;> dsimp only [kerrSpinConnLow]
    · exact ((contDiffAt_const.mul hCos).mul h1).div (hSig.pow 2) hS2
    · exact ((contDiffAt_const.mul hCos).mul contDiffAt_const).div hSig hSne
    · exact contDiffAt_const
    · exact (hCos.neg.mul ((hSig.mul ((h1.pow 2).add contDiffAt_const)).add
        ((contDiffAt_const.mul h1).mul (hSin.pow 2)))).div (hSig.pow 2) hS2

private lemma kerrSpinConnLow_contDiffAt (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x)
    (i j μ : Fin 4) : ContDiffAt ℝ 1 (fun y : E4 => kerrSpinConnLow s M a y i j μ) x := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := kerrSpinConnLow_contDiffAt_upper s M a x hS
  have hneg : ∀ p q : Fin 4,
      ContDiffAt ℝ 1 (fun y => kerrSpinConnLow s M a y p q μ) x →
      ContDiffAt ℝ 1 (fun y => kerrSpinConnLow s M a y q p μ) x := by
    intro p q hpq
    have heq : (fun y => kerrSpinConnLow s M a y q p μ) =
        fun y => -kerrSpinConnLow s M a y p q μ :=
      funext fun y => by linarith [kerrSpinConnLow_antisymm s M a y p q μ]
    rw [heq]; exact hpq.neg
  fin_cases i <;> fin_cases j
  · exact contDiffAt_const
  · exact h01 μ
  · exact h02 μ
  · exact h03 μ
  · exact hneg 0 1 (h01 μ)
  · exact contDiffAt_const
  · exact h12 μ
  · exact h13 μ
  · exact hneg 0 2 (h02 μ)
  · exact hneg 1 2 (h12 μ)
  · exact contDiffAt_const
  · exact h23 μ
  · exact hneg 0 3 (h03 μ)
  · exact hneg 1 3 (h13 μ)
  · exact hneg 2 3 (h23 μ)
  · exact contDiffAt_const

private lemma kerrSpinConn_differentiableAt_update (s M a : ℝ) (x : E4)
    (hS : 0 < kerrSigmaVal a x) (i j ν μ : Fin 4) :
    DifferentiableAt ℝ (fun t : ℝ => kerrSpinConn s M a (Function.update x μ t) i j ν) (x μ) := by
  have hc : ContDiffAt ℝ 1 (fun y : E4 => kerrSpinConn s M a y i j ν) x :=
    kerrSpinConnLow_contDiffAt s M a x hS (kerrEtaSwap i) j ν
  have hd : DifferentiableAt ℝ (fun y : E4 => kerrSpinConn s M a y i j ν) x :=
    hc.differentiableAt (by norm_num)
  have hup := hasDerivAt_update x μ (x μ)
  have hcomp : HasDerivAt (fun t : ℝ => kerrSpinConn s M a (Function.update x μ t) i j ν)
      (fderiv ℝ (fun y : E4 => kerrSpinConn s M a y i j ν) x (Pi.single μ 1)) (x μ) := by
    have hh : HasFDerivAt (fun y : E4 => kerrSpinConn s M a y i j ν)
        (fderiv ℝ (fun y : E4 => kerrSpinConn s M a y i j ν) x) (Function.update x μ (x μ)) := by
      simpa only [Function.update_eq_self] using hd.hasFDerivAt
    exact hh.comp_hasDerivAt (x μ) hup
  exact hcomp.differentiableAt

private lemma kerrDualFrame_contDiffAt (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x)
    (hsn : Real.sin (x 2) ≠ 0) (μ i : Fin 4) :
    ContDiffAt ℝ 1 (fun y : E4 => kerrDualFrame s M a y μ i) x := by
  have hSne : kerrSigmaVal a x ≠ 0 := ne_of_gt hS
  have hρne : kerrRho a x ≠ 0 := kerrRho_ne_zero hS
  have h1 : ContDiffAt ℝ 1 (fun y : E4 => y 1) x := (contDiff_apply ℝ ℝ 1).contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun y : E4 => y 2) x := (contDiff_apply ℝ ℝ 2).contDiffAt
  have hSig : ContDiffAt ℝ 1 (kerrSigmaVal a) x := (kerrSigmaVal_contDiffAt a x).of_le (by norm_num)
  have hRho : ContDiffAt ℝ 1 (kerrRho a) x := (kerrRho_contDiffAt a x hS).of_le (by norm_num)
  have hSin : ContDiffAt ℝ 1 (fun y : E4 => Real.sin (y 2)) x :=
    Real.contDiff_sin.contDiffAt.comp x h2
  have hDel : ContDiffAt ℝ 1 (fun y : E4 => Delta M a (y 1)) x := by
    unfold Delta
    exact ((h1.pow 2).sub (contDiffAt_const.mul h1)).add contDiffAt_const
  fin_cases μ <;> fin_cases i <;> dsimp only [kerrDualFrame]
  all_goals try exact contDiffAt_const
  · exact ((h1.pow 2).add contDiffAt_const).div hSig hSne
  · exact (contDiffAt_const.mul hSin).div hRho hρne
  · exact (contDiffAt_const.mul hDel).div (contDiffAt_const.mul hSig) (by positivity)
  · exact contDiffAt_const.div hRho hρne
  · exact contDiffAt_const.div hSig hSne
  · exact contDiffAt_const.div (hRho.mul hSin) (mul_ne_zero hρne hsn)

private lemma kerrChristoffel_differentiableAt_update (s M a : ℝ) (x : E4)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) (lam ν ρ μ : Fin 4) :
    DifferentiableAt ℝ (fun t : ℝ => kerrChristoffel s M a (Function.update x μ t) lam ν ρ) (x μ) := by
  have hdiff_coordD : ∀ i : Fin 4,
      DifferentiableAt ℝ (fun y : E4 => coordinateD (fun z => kerrCoframe s M a z i ρ) y ν) x := by
    intro i
    have hC2 := kerrCoframe_contDiffAt s M a x hS i ρ
    have hdiff_ev := contDiffAt_two_eventually_differentiableAt hC2
    have hev : (fun y => coordinateD (fun z => kerrCoframe s M a z i ρ) y ν) =ᶠ[𝓝 x]
        (fun y => fderiv ℝ (fun z => kerrCoframe s M a z i ρ) y (coordinateVector ν)) := by
      filter_upwards [hdiff_ev] with y hy
      exact C2KerrNativeFieldMetricCompatibility.coordinateD_fderiv _ y hy ν
    have hf' := contDiffAt_two_fderiv_differentiableAt hC2
    have hclm : DifferentiableAt ℝ
        (fun y => fderiv ℝ (fun z => kerrCoframe s M a z i ρ) y (coordinateVector ν)) x :=
      ((ContinuousLinearMap.apply ℝ ℝ (coordinateVector ν)).hasFDerivAt.comp x hf'.hasFDerivAt).differentiableAt
    exact hclm.congr_of_eventuallyEq hev
  have hchr : DifferentiableAt ℝ (fun y : E4 => kerrChristoffel s M a y lam ν ρ) x := by
    unfold kerrChristoffel
    refine DifferentiableAt.fun_sum fun i _ => ?_
    refine ((kerrDualFrame_contDiffAt s M a x hS hsn lam i).differentiableAt (by norm_num)).mul ?_
    refine (hdiff_coordD i).add (DifferentiableAt.fun_sum fun j _ => ?_)
    exact ((kerrSpinConnLow_contDiffAt s M a x hS (kerrEtaSwap i) j ν).differentiableAt
      (by norm_num)).mul ((kerrCoframe_contDiffAt s M a x hS j ρ).differentiableAt (by norm_num))
  have hh : HasFDerivAt (fun y : E4 => kerrChristoffel s M a y lam ν ρ)
      (fderiv ℝ (fun y : E4 => kerrChristoffel s M a y lam ν ρ) x) (Function.update x μ (x μ)) := by
    simpa only [Function.update_eq_self] using hchr.hasFDerivAt
  exact (hh.comp_hasDerivAt (x μ) (hasDerivAt_update x μ (x μ))).differentiableAt

/-- **Exact Cartan-to-Coordinate Riemann Equivalence:**
For ALL regular nonpolar points (`Σ > 0`, `sin θ ≠ 0`, `s² = 1`), the coordinate Riemann tensor
`R^λ_{ρ μ ν}` computed directly from the Levi-Civita Christoffel symbols `kerrChristoffel`
equals the frame-transported Cartan curvature 2-form `∑ i j, E^λ_i θ^j_ρ R^i_{j, μν}`. -/
theorem coordRiemann_eq_cartanCurv (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) (lam ρ μ ν : Fin 4) :
    coordRiemann s M a x lam ρ μ ν =
      ∑ i, ∑ j, kerrDualFrame s M a x lam i * kerrCoframe s M a x j ρ *
        cartanCurv s M a x i j μ ν := by
  -- Step 1: Differentiate the vielbein postulate in direction μ (and symmetrically in ν)
  have hstep : ∀ i α β : Fin 4,
      (∑ σ, coordinateD (fun y => kerrChristoffel s M a y σ β ρ) x α * kerrCoframe s M a x i σ) +
      (∑ σ, kerrChristoffel s M a x σ β ρ * coordinateD (fun y => kerrCoframe s M a y i σ) x α) =
      coordinateD (fun y => coordinateD (fun z => kerrCoframe s M a z i ρ) y β) x α +
      (∑ j, coordinateD (fun y => kerrSpinConn s M a y i j β) x α * kerrCoframe s M a x j ρ) +
      (∑ j, kerrSpinConn s M a x i j β * coordinateD (fun y => kerrCoframe s M a y j ρ) x α) := by
    intro i α β
    have hsn_ev : ∀ᶠ t in 𝓝 (x α), Real.sin ((Function.update x α t) 2) ≠ 0 := by
      have hup : Tendsto (Function.update x α) (𝓝 (x α)) (𝓝 x) := by
        simpa only [Function.update_eq_self] using (hasDerivAt_update x α (x α)).continuousAt.tendsto
      have hopen : IsOpen {y : E4 | Real.sin (y 2) ≠ 0} :=
        isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply 2))
      exact hup.eventually (hopen.mem_nhds hsn)
    have hev : (fun t : ℝ => ∑ σ, kerrCoframe s M a (Function.update x α t) i σ *
          kerrChristoffel s M a (Function.update x α t) σ β ρ) =ᶠ[𝓝 (x α)]
        (fun t : ℝ => coordinateD (fun z => kerrCoframe s M a z i ρ) (Function.update x α t) β +
          ∑ j, kerrSpinConn s M a (Function.update x α t) i j β *
            kerrCoframe s M a (Function.update x α t) j ρ) := by
      filter_upwards [kerrSigmaVal_update_pos a x hS α, hsn_ev] with t ht htsn
      exact kerrCoframe_mul_christoffel s M a (Function.update x α t) hs ht htsn i β ρ
    have hup_eq : Function.update x α (x α) = x := Function.update_eq_self α x
    have hL : HasDerivAt
        (fun t : ℝ => ∑ σ, kerrCoframe s M a (Function.update x α t) i σ *
          kerrChristoffel s M a (Function.update x α t) σ β ρ)
        (∑ σ, (coordinateD (fun y => kerrCoframe s M a y i σ) x α *
            kerrChristoffel s M a x σ β ρ +
          kerrCoframe s M a x i σ *
            coordinateD (fun y => kerrChristoffel s M a y σ β ρ) x α)) (x α) := by
      refine HasDerivAt.fun_sum fun σ _ => ?_
      have h1 := (kerrCoframe_differentiableAt_update s M a x hS i σ α).hasDerivAt
      have h2 := (kerrChristoffel_differentiableAt_update s M a x hS hsn σ β ρ α).hasDerivAt
      have hm := h1.mul h2
      simp only [hup_eq] at hm
      exact hm
    have hcd_diff : DifferentiableAt ℝ
        (fun t : ℝ => coordinateD (fun z => kerrCoframe s M a z i ρ) (Function.update x α t) β) (x α) := by
      have hC2 := kerrCoframe_contDiffAt s M a x hS i ρ
      have hdiff_ev := contDiffAt_two_eventually_differentiableAt hC2
      have hev' : (fun y => coordinateD (fun z => kerrCoframe s M a z i ρ) y β) =ᶠ[𝓝 x]
          (fun y => fderiv ℝ (fun z => kerrCoframe s M a z i ρ) y (coordinateVector β)) := by
        filter_upwards [hdiff_ev] with y hy
        exact C2KerrNativeFieldMetricCompatibility.coordinateD_fderiv _ y hy β
      have hf' := contDiffAt_two_fderiv_differentiableAt hC2
      have hclm : DifferentiableAt ℝ
          (fun y => coordinateD (fun z => kerrCoframe s M a z i ρ) y β) x :=
        (((ContinuousLinearMap.apply ℝ ℝ (coordinateVector β)).hasFDerivAt.comp x
          hf'.hasFDerivAt).differentiableAt).congr_of_eventuallyEq hev'
      have hh : HasFDerivAt (fun y => coordinateD (fun z => kerrCoframe s M a z i ρ) y β)
          (fderiv ℝ (fun y => coordinateD (fun z => kerrCoframe s M a z i ρ) y β) x)
          (Function.update x α (x α)) := by
        simpa only [Function.update_eq_self] using hclm.hasFDerivAt
      exact (hh.comp_hasDerivAt (x α) (hasDerivAt_update x α (x α))).differentiableAt
    have hR : HasDerivAt
        (fun t : ℝ => coordinateD (fun z => kerrCoframe s M a z i ρ) (Function.update x α t) β +
          ∑ j, kerrSpinConn s M a (Function.update x α t) i j β *
            kerrCoframe s M a (Function.update x α t) j ρ)
        (coordinateD (fun y => coordinateD (fun z => kerrCoframe s M a z i ρ) y β) x α +
          ∑ j, (coordinateD (fun y => kerrSpinConn s M a y i j β) x α *
              kerrCoframe s M a x j ρ +
            kerrSpinConn s M a x i j β *
              coordinateD (fun y => kerrCoframe s M a y j ρ) x α)) (x α) := by
      refine hcd_diff.hasDerivAt.add (HasDerivAt.fun_sum fun j _ => ?_)
      have h1 := (kerrSpinConn_differentiableAt_update s M a x hS i j β α).hasDerivAt
      have h2 := (kerrCoframe_differentiableAt_update s M a x hS j ρ α).hasDerivAt
      have hm := h1.mul h2
      simp only [hup_eq] at hm
      exact hm
    have heq := hL.deriv.symm.trans (hev.deriv_eq.trans hR.deriv)
    simp only [Finset.sum_add_distrib] at heq
    have hcomm1 : (∑ σ, coordinateD (fun y => kerrCoframe s M a y i σ) x α *
        kerrChristoffel s M a x σ β ρ) =
        ∑ σ, kerrChristoffel s M a x σ β ρ * coordinateD (fun y => kerrCoframe s M a y i σ) x α :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hcomm2 : (∑ σ, kerrCoframe s M a x i σ *
        coordinateD (fun y => kerrChristoffel s M a y σ β ρ) x α) =
        ∑ σ, coordinateD (fun y => kerrChristoffel s M a y σ β ρ) x α *
          kerrCoframe s M a x i σ :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    linarith
  -- Step 2: Prove ∑ σ, R^σ_{ρ μ ν} θ^i_σ = ∑ j, cartanCurv i j μ ν * θ^j_ρ
  have hmain : ∀ i : Fin 4,
      ∑ σ, coordRiemann s M a x σ ρ μ ν * kerrCoframe s M a x i σ =
        ∑ j, cartanCurv s M a x i j μ ν * kerrCoframe s M a x j ρ := by
    intro i
    have h1 := hstep i μ ν
    have h2 := hstep i ν μ
    have hcl : coordinateD (fun y => coordinateD (fun z => kerrCoframe s M a z i ρ) y ν) x μ =
        coordinateD (fun y => coordinateD (fun z => kerrCoframe s M a z i ρ) y μ) x ν :=
      coordinateD_comm_of_contDiffAt (kerrCoframe_contDiffAt s M a x hS i ρ) μ ν
    have hvb : ∀ k b c : Fin 4,
        coordinateD (fun y => kerrCoframe s M a y k c) x b =
          ∑ τ, kerrCoframe s M a x k τ * kerrChristoffel s M a x τ b c -
          ∑ d, kerrSpinConn s M a x k d b * kerrCoframe s M a x d c := by
      intro k b c
      linarith [kerrCoframe_mul_christoffel s M a x hs hS hsn k b c]
    -- Substitute ∂_α θ in the two cross sums of h1 and h2
    have hsub_cross : ∀ α β : Fin 4,
        (∑ σ, kerrChristoffel s M a x σ β ρ * coordinateD (fun y => kerrCoframe s M a y i σ) x α) -
        (∑ j, kerrSpinConn s M a x i j β * coordinateD (fun y => kerrCoframe s M a y j ρ) x α) =
        (∑ τ, (∑ σ, kerrChristoffel s M a x τ α σ * kerrChristoffel s M a x σ β ρ) *
            kerrCoframe s M a x i τ) -
        (∑ d, ∑ σ, kerrSpinConn s M a x i d α * kerrChristoffel s M a x σ β ρ *
            kerrCoframe s M a x d σ) -
        (∑ j, ∑ τ, kerrSpinConn s M a x i j β * kerrChristoffel s M a x τ α ρ *
            kerrCoframe s M a x j τ) +
        (∑ d, (∑ j, kerrSpinConn s M a x i j β * kerrSpinConn s M a x j d α) *
            kerrCoframe s M a x d ρ) := by
      intro α β
      have hA : (∑ σ, kerrChristoffel s M a x σ β ρ * coordinateD (fun y => kerrCoframe s M a y i σ) x α) =
          (∑ τ, (∑ σ, kerrChristoffel s M a x τ α σ * kerrChristoffel s M a x σ β ρ) *
              kerrCoframe s M a x i τ) -
          (∑ d, ∑ σ, kerrSpinConn s M a x i d α * kerrChristoffel s M a x σ β ρ *
              kerrCoframe s M a x d σ) := by
        have hx : ∀ σ : Fin 4,
            kerrChristoffel s M a x σ β ρ * coordinateD (fun y => kerrCoframe s M a y i σ) x α =
            (∑ τ, kerrChristoffel s M a x τ α σ * kerrChristoffel s M a x σ β ρ *
              kerrCoframe s M a x i τ) -
            (∑ d, kerrSpinConn s M a x i d α * kerrChristoffel s M a x σ β ρ *
              kerrCoframe s M a x d σ) := by
          intro σ
          rw [hvb i α σ, mul_sub, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> (apply Finset.sum_congr rfl; intro _ _; ring)
        simp_rw [hx, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro τ _
          rw [Finset.sum_mul]
        · exact Finset.sum_comm
      have hB : (∑ j, kerrSpinConn s M a x i j β * coordinateD (fun y => kerrCoframe s M a y j ρ) x α) =
          (∑ j, ∑ τ, kerrSpinConn s M a x i j β * kerrChristoffel s M a x τ α ρ *
              kerrCoframe s M a x j τ) -
          (∑ d, (∑ j, kerrSpinConn s M a x i j β * kerrSpinConn s M a x j d α) *
              kerrCoframe s M a x d ρ) := by
        have hx : ∀ j : Fin 4,
            kerrSpinConn s M a x i j β * coordinateD (fun y => kerrCoframe s M a y j ρ) x α =
            (∑ τ, kerrSpinConn s M a x i j β * kerrChristoffel s M a x τ α ρ *
              kerrCoframe s M a x j τ) -
            (∑ d, kerrSpinConn s M a x i j β * kerrSpinConn s M a x j d α *
              kerrCoframe s M a x d ρ) := by
          intro j
          rw [hvb j α ρ, mul_sub, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> (apply Finset.sum_congr rfl; intro _ _; ring)
        simp_rw [hx, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro d _
        rw [Finset.sum_mul]
      rw [hA, hB]; ring
    have hc1 := hsub_cross μ ν
    have hc2 := hsub_cross ν μ
    unfold coordRiemann cartanCurv
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
    have hGG1 : (∑ σ, ∑ τ, kerrChristoffel s M a x σ μ τ * kerrChristoffel s M a x τ ν ρ *
        kerrCoframe s M a x i σ) =
        ∑ τ, (∑ σ, kerrChristoffel s M a x τ μ σ * kerrChristoffel s M a x σ ν ρ) *
          kerrCoframe s M a x i τ := by
      apply Finset.sum_congr rfl; intro τ _
      rw [Finset.sum_mul]
    have hGG2 : (∑ σ, ∑ τ, kerrChristoffel s M a x σ ν τ * kerrChristoffel s M a x τ μ ρ *
        kerrCoframe s M a x i σ) =
        ∑ τ, (∑ σ, kerrChristoffel s M a x τ ν σ * kerrChristoffel s M a x σ μ ρ) *
          kerrCoframe s M a x i τ := by
      apply Finset.sum_congr rfl; intro τ _
      rw [Finset.sum_mul]
    have hWW1 : (∑ j, ∑ d, kerrSpinConn s M a x i d μ * kerrSpinConn s M a x d j ν *
        kerrCoframe s M a x j ρ) =
        ∑ d, (∑ j, kerrSpinConn s M a x i j μ * kerrSpinConn s M a x j d ν) *
          kerrCoframe s M a x d ρ := by
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.sum_mul]
    have hWW2 : (∑ j, ∑ d, kerrSpinConn s M a x i d ν * kerrSpinConn s M a x d j μ *
        kerrCoframe s M a x j ρ) =
        ∑ d, (∑ j, kerrSpinConn s M a x i j ν * kerrSpinConn s M a x j d μ) *
          kerrCoframe s M a x d ρ := by
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.sum_mul]
    rw [hGG1, hGG2, hWW1, hWW2]
    linarith
  -- Step 3: Multiply hmain by kerrDualFrame lam i and sum over i
  have hmul : ∀ σ : Fin 4,
      ∑ i, kerrDualFrame s M a x lam i * kerrCoframe s M a x i σ = if lam = σ then 1 else 0 := by
    intro σ
    have h := congrFun (congrFun (kerrDualFrame_mul_coframe s M a x hs hS hsn) lam) σ
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  calc
    coordRiemann s M a x lam ρ μ ν
      = ∑ σ, (if lam = σ then (1 : ℝ) else 0) * coordRiemann s M a x σ ρ μ ν := by simp
    _ = ∑ σ, (∑ i, kerrDualFrame s M a x lam i * kerrCoframe s M a x i σ) *
          coordRiemann s M a x σ ρ μ ν := by
        apply Finset.sum_congr rfl; intro σ _; rw [hmul σ]
    _ = ∑ i, kerrDualFrame s M a x lam i *
          (∑ σ, coordRiemann s M a x σ ρ μ ν * kerrCoframe s M a x i σ) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro σ _
        ring
    _ = ∑ i, kerrDualFrame s M a x lam i *
          (∑ j, cartanCurv s M a x i j μ ν * kerrCoframe s M a x j ρ) := by
        apply Finset.sum_congr rfl; intro i _; rw [hmain i]
    _ = _ := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        ring

/-- **Lowered Cartan-to-Coordinate Riemann Equivalence:**
`R_{σ ρ μ ν} = ∑ i j, θ^i_σ θ^j_ρ (∑ e, η_{i e} cartanCurv e j μ ν)`. -/
theorem coordRiemannLow_eq_cartanCurv (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) (σ ρ μ ν : Fin 4) :
    coordRiemannLow s M a x σ ρ μ ν =
      ∑ i, ∑ j, (∑ e, kerrEta i e * cartanCurv s M a x e j μ ν) *
        kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ := by
  unfold coordRiemannLow
  simp_rw [coordRiemann_eq_cartanCurv s M a x hs hS hsn _ ρ μ ν,
    ← kerrCoframe_metric_entry s M a x hS σ]
  have hmul : ∀ e k : Fin 4,
      ∑ lam, kerrCoframe s M a x k lam * kerrDualFrame s M a x lam e = if k = e then 1 else 0 := by
    intro e k
    have h := congrFun (congrFun (kerrCoframe_mul_dualFrame s M a x hs hS hsn) k) e
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hinner : ∀ lam : Fin 4,
      (∑ i, ∑ k, kerrEta i k * kerrCoframe s M a x i σ * kerrCoframe s M a x k lam) *
      (∑ e, ∑ j, kerrDualFrame s M a x lam e * kerrCoframe s M a x j ρ *
        cartanCurv s M a x e j μ ν) =
      ∑ i, ∑ j, ∑ e, ∑ k, (kerrCoframe s M a x k lam * kerrDualFrame s M a x lam e) *
        (kerrEta i k * cartanCurv s M a x e j μ ν *
          kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ) := by
    intro lam
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    calc
      ∑ e, ∑ k, ∑ j, kerrEta i k * kerrCoframe s M a x i σ * kerrCoframe s M a x k lam *
          (kerrDualFrame s M a x lam e * kerrCoframe s M a x j ρ * cartanCurv s M a x e j μ ν)
        = ∑ e, ∑ j, ∑ k, kerrEta i k * kerrCoframe s M a x i σ * kerrCoframe s M a x k lam *
            (kerrDualFrame s M a x lam e * kerrCoframe s M a x j ρ * cartanCurv s M a x e j μ ν) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j, ∑ e, ∑ k, kerrEta i k * kerrCoframe s M a x i σ * kerrCoframe s M a x k lam *
            (kerrDualFrame s M a x lam e * kerrCoframe s M a x j ρ * cartanCurv s M a x e j μ ν) :=
          Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro e _
          apply Finset.sum_congr rfl; intro k _
          ring
  simp_rw [hinner]
  calc
    ∑ lam, ∑ i, ∑ j, ∑ e, ∑ k, (kerrCoframe s M a x k lam * kerrDualFrame s M a x lam e) *
        (kerrEta i k * cartanCurv s M a x e j μ ν *
          kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ)
      = ∑ i, ∑ lam, ∑ j, ∑ e, ∑ k, (kerrCoframe s M a x k lam * kerrDualFrame s M a x lam e) *
          (kerrEta i k * cartanCurv s M a x e j μ ν *
            kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ lam, ∑ e, ∑ k, (kerrCoframe s M a x k lam * kerrDualFrame s M a x lam e) *
          (kerrEta i k * cartanCurv s M a x e j μ ν *
            kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ e, ∑ lam, ∑ k, (kerrCoframe s M a x k lam * kerrDualFrame s M a x lam e) *
          (kerrEta i k * cartanCurv s M a x e j μ ν *
            kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ e, ∑ k, (∑ lam, kerrCoframe s M a x k lam * kerrDualFrame s M a x lam e) *
          (kerrEta i k * cartanCurv s M a x e j μ ν *
            kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro e _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_mul]
    _ = _ := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        simp_rw [hmul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          Finset.sum_mul]

/-! ### Section 4: Cartan's Second Structure Equation and Off-Equator 4D Curvature Contractions -/

/-! #### 1-Variable Quotient Helpers for `S`, `S²`, `ρ`, `ρ S`, `2 ρ S` -/

private lemma hasDerivAt_div_S_r {N : ℝ → ℝ} {N' a c r : ℝ}
    (hS : 0 < r ^ 2 + a ^ 2 * c ^ 2) (hN : HasDerivAt N N' r) :
    HasDerivAt (fun t => N t / (t ^ 2 + a ^ 2 * c ^ 2))
      ((N' * (r ^ 2 + a ^ 2 * c ^ 2) - N r * (2 * r)) / (r ^ 2 + a ^ 2 * c ^ 2) ^ 2) r :=
  hN.fun_div (hasDerivAt_sigma_r a c r) (ne_of_gt hS)

private lemma hasDerivAt_div_S2_r {N : ℝ → ℝ} {N' a c r : ℝ}
    (hS : 0 < r ^ 2 + a ^ 2 * c ^ 2) (hN : HasDerivAt N N' r) :
    HasDerivAt (fun t => N t / (t ^ 2 + a ^ 2 * c ^ 2) ^ 2)
      ((N' * (r ^ 2 + a ^ 2 * c ^ 2) - N r * (4 * r)) / (r ^ 2 + a ^ 2 * c ^ 2) ^ 3) r := by
  have hSne : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0 := ne_of_gt hS
  have hD := (hasDerivAt_sigma_r a c r).fun_pow 2
  have h := hN.fun_div hD (pow_ne_zero 2 hSne)
  exact h.congr_deriv (by field_simp [hSne]; ring)

private lemma hasDerivAt_div_rho_r {N : ℝ → ℝ} {N' a c r : ℝ}
    (hS : 0 < r ^ 2 + a ^ 2 * c ^ 2) (hN : HasDerivAt N N' r) :
    HasDerivAt (fun t => N t / Real.sqrt (t ^ 2 + a ^ 2 * c ^ 2))
      ((N' * (r ^ 2 + a ^ 2 * c ^ 2) - N r * r) /
        (Real.sqrt (r ^ 2 + a ^ 2 * c ^ 2) * (r ^ 2 + a ^ 2 * c ^ 2))) r := by
  have hSne : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0 := ne_of_gt hS
  have hρne : Real.sqrt (r ^ 2 + a ^ 2 * c ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hρ2 : (Real.sqrt (r ^ 2 + a ^ 2 * c ^ 2)) ^ 2 = r ^ 2 + a ^ 2 * c ^ 2 := Real.sq_sqrt hS.le
  have h := hN.fun_div (hasDerivAt_rho_r a c r hS) hρne
  exact h.congr_deriv (by field_simp [hSne, hρne]; rw [hρ2])

private lemma hasDerivAt_div_2rhoS_r {N : ℝ → ℝ} {N' a c r : ℝ}
    (hS : 0 < r ^ 2 + a ^ 2 * c ^ 2) (hN : HasDerivAt N N' r) :
    HasDerivAt (fun t => N t / (2 * Real.sqrt (t ^ 2 + a ^ 2 * c ^ 2) * (t ^ 2 + a ^ 2 * c ^ 2)))
      ((N' * (r ^ 2 + a ^ 2 * c ^ 2) - N r * (3 * r)) /
        (2 * Real.sqrt (r ^ 2 + a ^ 2 * c ^ 2) * (r ^ 2 + a ^ 2 * c ^ 2) ^ 2)) r := by
  have hSne : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0 := ne_of_gt hS
  have hρne : Real.sqrt (r ^ 2 + a ^ 2 * c ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hρ2 : (Real.sqrt (r ^ 2 + a ^ 2 * c ^ 2)) ^ 2 = r ^ 2 + a ^ 2 * c ^ 2 := Real.sq_sqrt hS.le
  have hD := ((hasDerivAt_rho_r a c r hS).const_mul 2).fun_mul (hasDerivAt_sigma_r a c r)
  have h := hN.fun_div hD (by positivity)
  exact h.congr_deriv (by field_simp [hSne, hρne]; rw [hρ2]; ring)

private lemma hasDerivAt_div_S_th {N : ℝ → ℝ} {N' a r θ : ℝ}
    (hS : 0 < r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) (hN : HasDerivAt N N' θ) :
    HasDerivAt (fun t => N t / (r ^ 2 + a ^ 2 * (Real.cos t) ^ 2))
      ((N' * (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) +
          N θ * (2 * a ^ 2 * Real.cos θ * Real.sin θ)) /
        (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) ^ 2) θ := by
  have h := hN.fun_div (hasDerivAt_sigma_th a r θ) (ne_of_gt hS)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_div_S2_th {N : ℝ → ℝ} {N' a r θ : ℝ}
    (hS : 0 < r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) (hN : HasDerivAt N N' θ) :
    HasDerivAt (fun t => N t / (r ^ 2 + a ^ 2 * (Real.cos t) ^ 2) ^ 2)
      ((N' * (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) +
          N θ * (4 * a ^ 2 * Real.cos θ * Real.sin θ)) /
        (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) ^ 3) θ := by
  have hSne : r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2 ≠ 0 := ne_of_gt hS
  have hD := (hasDerivAt_sigma_th a r θ).fun_pow 2
  have h := hN.fun_div hD (pow_ne_zero 2 hSne)
  exact h.congr_deriv (by field_simp [hSne]; ring)

private lemma hasDerivAt_div_rho_th {N : ℝ → ℝ} {N' a r θ : ℝ}
    (hS : 0 < r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) (hN : HasDerivAt N N' θ) :
    HasDerivAt (fun t => N t / Real.sqrt (r ^ 2 + a ^ 2 * (Real.cos t) ^ 2))
      ((N' * (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) +
          N θ * (a ^ 2 * Real.cos θ * Real.sin θ)) /
        (Real.sqrt (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) * (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2))) θ := by
  have hSne : r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2 ≠ 0 := ne_of_gt hS
  have hρne : Real.sqrt (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hρ2 : (Real.sqrt (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2)) ^ 2 =
      r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2 := Real.sq_sqrt hS.le
  have h := hN.fun_div (hasDerivAt_rho_th a r θ hS) hρne
  exact h.congr_deriv (by field_simp [hSne, hρne]; rw [hρ2]; ring)

private lemma hasDerivAt_div_rhoS_th {N : ℝ → ℝ} {N' a r θ : ℝ}
    (hS : 0 < r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) (hN : HasDerivAt N N' θ) :
    HasDerivAt (fun t => N t / (Real.sqrt (r ^ 2 + a ^ 2 * (Real.cos t) ^ 2) *
        (r ^ 2 + a ^ 2 * (Real.cos t) ^ 2)))
      ((N' * (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) +
          N θ * (3 * a ^ 2 * Real.cos θ * Real.sin θ)) /
        (Real.sqrt (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) *
          (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) ^ 2)) θ := by
  have hSne : r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2 ≠ 0 := ne_of_gt hS
  have hρne : Real.sqrt (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hρ2 : (Real.sqrt (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2)) ^ 2 =
      r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2 := Real.sq_sqrt hS.le
  have hD := (hasDerivAt_rho_th a r θ hS).fun_mul (hasDerivAt_sigma_th a r θ)
  have h := hN.fun_div hD (mul_ne_zero hρne hSne)
  exact h.congr_deriv (by field_simp [hSne, hρne]; rw [hρ2]; ring)

private lemma hasDerivAt_div_2rhoS_th {N : ℝ → ℝ} {N' a r θ : ℝ}
    (hS : 0 < r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) (hN : HasDerivAt N N' θ) :
    HasDerivAt (fun t => N t / (2 * Real.sqrt (r ^ 2 + a ^ 2 * (Real.cos t) ^ 2) *
        (r ^ 2 + a ^ 2 * (Real.cos t) ^ 2)))
      ((N' * (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) +
          N θ * (3 * a ^ 2 * Real.cos θ * Real.sin θ)) /
        (2 * Real.sqrt (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) *
          (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) ^ 2)) θ := by
  have hSne : r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2 ≠ 0 := ne_of_gt hS
  have hρne : Real.sqrt (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hρ2 : (Real.sqrt (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2)) ^ 2 =
      r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2 := Real.sq_sqrt hS.le
  have hD := ((hasDerivAt_rho_th a r θ hS).const_mul 2).fun_mul (hasDerivAt_sigma_th a r θ)
  have h := hN.fun_div hD (by positivity)
  exact h.congr_deriv (by field_simp [hSne, hρne]; rw [hρ2]; ring)

/-- Explicit radial derivatives `∂_r ω_{ij, μ}` for the 6 upper pairs `i < j` and `μ ∈ {0, 2, 3}`. -/
private def kerrSpinConnLowDr (s M a : ℝ) (x : E4) : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 1, 0 =>
    let r := x 1; let c := Real.cos (x 2); let S := kerrSigmaVal a x
    ((-M * s * (2 * r)) * S - (-M * s * (r ^ 2 - a ^ 2 * c ^ 2)) * (4 * r)) / S ^ 3
  | 0, 1, 2 =>
    let r := x 1; let c := Real.cos (x 2); let sn := Real.sin (x 2); let S := kerrSigmaVal a x
    (0 * S - (-a ^ 2 * c * sn) * (2 * r)) / S ^ 2
  | 0, 1, 3 =>
    let r := x 1; let c := Real.cos (x 2); let sn := Real.sin (x 2); let S := kerrSigmaVal a x
    let N := a * s * sn ^ 2 * (M * (r ^ 2 - a ^ 2 * c ^ 2) + r * S)
    let N' := a * s * sn ^ 2 * (M * (2 * r) + (S + r * (2 * r)))
    (N' * S - N * (4 * r)) / S ^ 3
  | 0, 2, 2 =>
    let r := x 1; let S := kerrSigmaVal a x; let ρ := kerrRho a x; let D := Delta M a r
    let N := -r * s * D
    let N' := -s * D + (-r * s) * (2 * r - 2 * M)
    (N' * S - N * (3 * r)) / (2 * ρ * S ^ 2)
  | 0, 2, 3 =>
    let r := x 1; let c := Real.cos (x 2); let sn := Real.sin (x 2)
    let S := kerrSigmaVal a x; let ρ := kerrRho a x; let D := Delta M a r
    let N := a * c * sn * D
    let N' := a * c * sn * (2 * r - 2 * M)
    (N' * S - N * (3 * r)) / (2 * ρ * S ^ 2)
  | 0, 3, 2 =>
    let r := x 1; let c := Real.cos (x 2); let S := kerrSigmaVal a x
    let ρ := kerrRho a x; let D := Delta M a r
    let N := -a * c * D
    let N' := -a * c * (2 * r - 2 * M)
    (N' * S - N * (3 * r)) / (2 * ρ * S ^ 2)
  | 0, 3, 3 =>
    let r := x 1; let sn := Real.sin (x 2); let S := kerrSigmaVal a x
    let ρ := kerrRho a x; let D := Delta M a r
    let N := -r * s * sn * D
    let N' := -s * sn * D + (-r * s * sn) * (2 * r - 2 * M)
    (N' * S - N * (3 * r)) / (2 * ρ * S ^ 2)
  | 1, 2, 2 =>
    let r := x 1; let S := kerrSigmaVal a x; let ρ := kerrRho a x
    ((-s) * S - (-r * s) * r) / (ρ * S)
  | 1, 2, 3 =>
    let r := x 1; let c := Real.cos (x 2); let sn := Real.sin (x 2)
    let S := kerrSigmaVal a x; let ρ := kerrRho a x
    (0 * S - (-a * c * sn) * r) / (ρ * S)
  | 1, 3, 2 =>
    let r := x 1; let c := Real.cos (x 2); let S := kerrSigmaVal a x; let ρ := kerrRho a x
    (0 * S - (a * c) * r) / (ρ * S)
  | 1, 3, 3 =>
    let r := x 1; let sn := Real.sin (x 2); let S := kerrSigmaVal a x; let ρ := kerrRho a x
    ((-s * sn) * S - (-r * s * sn) * r) / (ρ * S)
  | 2, 3, 0 =>
    let r := x 1; let c := Real.cos (x 2); let S := kerrSigmaVal a x
    ((2 * M * a * c) * S - (2 * M * a * c * r) * (4 * r)) / S ^ 3
  | 2, 3, 3 =>
    let r := x 1; let c := Real.cos (x 2); let sn := Real.sin (x 2); let S := kerrSigmaVal a x
    let N := -c * (S * (r ^ 2 + a ^ 2) + 2 * M * a ^ 2 * r * sn ^ 2)
    let N' := -c * ((2 * r) * (r ^ 2 + a ^ 2) + S * (2 * r) + 2 * M * a ^ 2 * sn ^ 2)
    (N' * S - N * (4 * r)) / S ^ 3
  | _, _, _ => 0

/-- Explicit polar derivatives `∂_θ ω_{ij, μ}` for the 6 upper pairs `i < j` and `μ ∈ {0, 1, 3}`. -/
private def kerrSpinConnLowDth (s M a : ℝ) (x : E4) : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 1, 0 =>
    let r := x 1; let c := Real.cos (x 2); let sn := Real.sin (x 2); let S := kerrSigmaVal a x
    let N := -M * s * (r ^ 2 - a ^ 2 * c ^ 2)
    let N' := -M * s * (2 * a ^ 2 * c * sn)
    (N' * S + N * (4 * a ^ 2 * c * sn)) / S ^ 3
  | 0, 1, 3 =>
    let r := x 1; let c := Real.cos (x 2); let sn := Real.sin (x 2); let S := kerrSigmaVal a x
    let B := M * (r ^ 2 - a ^ 2 * c ^ 2) + r * S
    let B' := M * (2 * a ^ 2 * c * sn) + r * (-2 * a ^ 2 * c * sn)
    let N := a * s * sn ^ 2 * B
    let N' := (a * s * (2 * sn * c)) * B + (a * s * sn ^ 2) * B'
    (N' * S + N * (4 * a ^ 2 * c * sn)) / S ^ 3
  | 0, 2, 1 =>
    let c := Real.cos (x 2); let sn := Real.sin (x 2); let S := kerrSigmaVal a x; let ρ := kerrRho a x
    let N := -a ^ 2 * c * s * sn
    let N' := -a ^ 2 * s * (c ^ 2 - sn ^ 2)
    (N' * S + N * (3 * a ^ 2 * c * sn)) / (ρ * S ^ 2)
  | 0, 2, 3 =>
    let r := x 1; let c := Real.cos (x 2); let sn := Real.sin (x 2)
    let S := kerrSigmaVal a x; let ρ := kerrRho a x; let D := Delta M a r
    let N := a * c * sn * D
    let N' := a * D * (c ^ 2 - sn ^ 2)
    (N' * S + N * (3 * a ^ 2 * c * sn)) / (2 * ρ * S ^ 2)
  | 0, 3, 1 =>
    let r := x 1; let c := Real.cos (x 2); let sn := Real.sin (x 2)
    let S := kerrSigmaVal a x; let ρ := kerrRho a x
    let N := a * r * sn
    let N' := a * r * c
    (N' * S + N * (3 * a ^ 2 * c * sn)) / (ρ * S ^ 2)
  | 0, 3, 3 =>
    let r := x 1; let c := Real.cos (x 2); let sn := Real.sin (x 2)
    let S := kerrSigmaVal a x; let ρ := kerrRho a x; let D := Delta M a r
    let N := -r * s * sn * D
    let N' := -r * s * c * D
    (N' * S + N * (3 * a ^ 2 * c * sn)) / (2 * ρ * S ^ 2)
  | 1, 2, 3 =>
    let c := Real.cos (x 2); let sn := Real.sin (x 2); let S := kerrSigmaVal a x; let ρ := kerrRho a x
    let N := -a * c * sn
    let N' := -a * (c ^ 2 - sn ^ 2)
    (N' * S + N * (a ^ 2 * c * sn)) / (ρ * S)
  | 1, 3, 3 =>
    let r := x 1; let c := Real.cos (x 2); let sn := Real.sin (x 2)
    let S := kerrSigmaVal a x; let ρ := kerrRho a x
    let N := -r * s * sn
    let N' := -r * s * c
    (N' * S + N * (a ^ 2 * c * sn)) / (ρ * S)
  | 2, 3, 0 =>
    let r := x 1; let c := Real.cos (x 2); let sn := Real.sin (x 2); let S := kerrSigmaVal a x
    let N := 2 * M * a * c * r
    let N' := -2 * M * a * sn * r
    (N' * S + N * (4 * a ^ 2 * c * sn)) / S ^ 3
  | 2, 3, 1 =>
    let c := Real.cos (x 2); let sn := Real.sin (x 2); let S := kerrSigmaVal a x
    let N := a * c * s
    let N' := -a * sn * s
    (N' * S + N * (2 * a ^ 2 * c * sn)) / S ^ 2
  | 2, 3, 3 =>
    let r := x 1; let c := Real.cos (x 2); let sn := Real.sin (x 2); let S := kerrSigmaVal a x
    let B := S * (r ^ 2 + a ^ 2) + 2 * M * a ^ 2 * r * sn ^ 2
    let B' := (-2 * a ^ 2 * c * sn) * (r ^ 2 + a ^ 2) + 2 * M * a ^ 2 * r * (2 * sn * c)
    let N := -c * B
    let N' := sn * B + (-c) * B'
    (N' * S + N * (4 * a ^ 2 * c * sn)) / S ^ 3
  | _, _, _ => 0

private lemma hasDerivAt_cos_mul_sin (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos t * Real.sin t) ((Real.cos θ) ^ 2 - (Real.sin θ) ^ 2) θ := by
  have h := (Real.hasDerivAt_cos θ).mul (Real.hasDerivAt_sin θ)
  exact h.congr_deriv (by ring)

private lemma coordinateD_kerrSpinConnLow_r_upper (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x) :
    (∀ μ ∈ ({0, 2, 3} : Finset (Fin 4)),
      coordinateD (fun y => kerrSpinConnLow s M a y 0 1 μ) x 1 = kerrSpinConnLowDr s M a x 0 1 μ ∧
      coordinateD (fun y => kerrSpinConnLow s M a y 0 2 μ) x 1 = kerrSpinConnLowDr s M a x 0 2 μ ∧
      coordinateD (fun y => kerrSpinConnLow s M a y 0 3 μ) x 1 = kerrSpinConnLowDr s M a x 0 3 μ ∧
      coordinateD (fun y => kerrSpinConnLow s M a y 1 2 μ) x 1 = kerrSpinConnLowDr s M a x 1 2 μ ∧
      coordinateD (fun y => kerrSpinConnLow s M a y 1 3 μ) x 1 = kerrSpinConnLowDr s M a x 1 3 μ ∧
      coordinateD (fun y => kerrSpinConnLow s M a y 2 3 μ) x 1 = kerrSpinConnLowDr s M a x 2 3 μ) := by
  have hS' : 0 < (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := hS
  have hSig := hasDerivAt_sigma_r a (Real.cos (x 2)) (x 1)
  have hDel := hasDerivAt_delta_r M a (x 1)
  intro μ hμ
  fin_cases μ
  · -- μ = 0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (0, 1, 0)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDr, kerrSigmaVal]
      simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
      have hN : HasDerivAt (fun t => -M * s * (t ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2))
          (-M * s * (2 * x 1)) (x 1) := by
        have h1 := ((hasDerivAt_pow 2 (x 1)).sub (hasDerivAt_const (x 1) (a ^ 2 * Real.cos (x 2) ^ 2))).const_mul (-M * s)
        exact h1.congr_deriv (by ring)
      exact (hasDerivAt_div_S2_r hS' hN).deriv
    · exact coordinateD_of_const_update _ x 1 0 (fun t => by rfl)
    · exact coordinateD_of_const_update _ x 1 0 (fun t => by rfl)
    · exact coordinateD_of_const_update _ x 1 0 (fun t => by rfl)
    · exact coordinateD_of_const_update _ x 1 0 (fun t => by rfl)
    · -- (2, 3, 0)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDr, kerrSigmaVal]
      simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
      have hN : HasDerivAt (fun t => 2 * M * a * Real.cos (x 2) * t)
          (2 * M * a * Real.cos (x 2)) (x 1) := by
        have h1 := (hasDerivAt_id (x 1)).const_mul (2 * M * a * Real.cos (x 2))
        exact h1.congr_deriv (by ring)
      exact (hasDerivAt_div_S2_r hS' hN).deriv
  · simp at hμ
  · -- μ = 2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (0, 1, 2)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDr, kerrSigmaVal]
      simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
      exact (hasDerivAt_div_S_r hS' (hasDerivAt_const (x 1) (-a ^ 2 * Real.cos (x 2) * Real.sin (x 2)))).deriv
    · -- (0, 2, 2)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDr, kerrSigmaVal, kerrRho]
      simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
      have hN : HasDerivAt (fun t => -t * s * Delta M a t)
          (-s * Delta M a (x 1) + -x 1 * s * (2 * x 1 - 2 * M)) (x 1) := by
        have h1 := ((hasDerivAt_id (x 1)).fun_neg.mul_const s).fun_mul hDel
        exact h1.congr_deriv (by dsimp only [id_eq]; ring)
      exact (hasDerivAt_div_2rhoS_r hS' hN).deriv
    · -- (0, 3, 2)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDr, kerrSigmaVal, kerrRho]
      simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
      have hN : HasDerivAt (fun t => -a * Real.cos (x 2) * Delta M a t)
          (-a * Real.cos (x 2) * (2 * x 1 - 2 * M)) (x 1) :=
        hDel.const_mul (-a * Real.cos (x 2))
      exact (hasDerivAt_div_2rhoS_r hS' hN).deriv
    · -- (1, 2, 2)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDr, kerrSigmaVal, kerrRho]
      simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
      have hN : HasDerivAt (fun t => -t * s) (-s) (x 1) := by
        have h1 := (hasDerivAt_id (x 1)).fun_neg.mul_const s
        exact h1.congr_deriv (by ring)
      exact (hasDerivAt_div_rho_r hS' hN).deriv
    · -- (1, 3, 2)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDr, kerrSigmaVal, kerrRho]
      simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
      exact (hasDerivAt_div_rho_r hS' (hasDerivAt_const (x 1) (a * Real.cos (x 2)))).deriv
    · exact coordinateD_of_const_update _ x 1 0 (fun t => by rfl)
  · -- μ = 3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (0, 1, 3)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDr, kerrSigmaVal]
      simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
      have hB : HasDerivAt (fun t => M * (t ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2) +
          t * (t ^ 2 + a ^ 2 * Real.cos (x 2) ^ 2))
          (M * (2 * x 1) + ((x 1 ^ 2 + a ^ 2 * Real.cos (x 2) ^ 2) + x 1 * (2 * x 1))) (x 1) := by
        have h1 := ((hasDerivAt_pow 2 (x 1)).fun_sub (hasDerivAt_const (x 1) (a ^ 2 * Real.cos (x 2) ^ 2))).const_mul M
        have h2 := (hasDerivAt_id (x 1)).fun_mul hSig
        exact (h1.fun_add h2).congr_deriv (by dsimp only [id_eq]; ring)
      exact (hasDerivAt_div_S2_r hS' (hB.const_mul (a * s * Real.sin (x 2) ^ 2))).deriv
    · -- (0, 2, 3)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDr, kerrSigmaVal, kerrRho]
      simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
      have hN := hDel.const_mul (a * Real.cos (x 2) * Real.sin (x 2))
      exact (hasDerivAt_div_2rhoS_r hS' hN).deriv
    · -- (0, 3, 3)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDr, kerrSigmaVal, kerrRho]
      simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
      have hN : HasDerivAt (fun t => -t * s * Real.sin (x 2) * Delta M a t)
          (-s * Real.sin (x 2) * Delta M a (x 1) + -x 1 * s * Real.sin (x 2) * (2 * x 1 - 2 * M)) (x 1) := by
        have h1 := (((hasDerivAt_id (x 1)).fun_neg.mul_const s).mul_const (Real.sin (x 2))).fun_mul hDel
        exact h1.congr_deriv (by dsimp only [id_eq]; ring)
      exact (hasDerivAt_div_2rhoS_r hS' hN).deriv
    · -- (1, 2, 3)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDr, kerrSigmaVal, kerrRho]
      simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
      exact (hasDerivAt_div_rho_r hS' (hasDerivAt_const (x 1) (-a * Real.cos (x 2) * Real.sin (x 2)))).deriv
    · -- (1, 3, 3)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDr, kerrSigmaVal, kerrRho]
      simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
      have hN : HasDerivAt (fun t => -t * s * Real.sin (x 2)) (-s * Real.sin (x 2)) (x 1) := by
        have h1 := ((hasDerivAt_id (x 1)).fun_neg.mul_const s).mul_const (Real.sin (x 2))
        exact h1.congr_deriv (by ring)
      exact (hasDerivAt_div_rho_r hS' hN).deriv
    · -- (2, 3, 3)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDr, kerrSigmaVal]
      simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
      have hB : HasDerivAt (fun t => (t ^ 2 + a ^ 2 * Real.cos (x 2) ^ 2) * (t ^ 2 + a ^ 2) +
          2 * M * a ^ 2 * t * Real.sin (x 2) ^ 2)
          ((2 * x 1) * (x 1 ^ 2 + a ^ 2) + (x 1 ^ 2 + a ^ 2 * Real.cos (x 2) ^ 2) * (2 * x 1) +
            2 * M * a ^ 2 * Real.sin (x 2) ^ 2) (x 1) := by
        have h1 := hSig.fun_mul ((hasDerivAt_pow 2 (x 1)).fun_add (hasDerivAt_const (x 1) (a ^ 2)))
        have h2 := ((hasDerivAt_id (x 1)).const_mul (2 * M * a ^ 2)).mul_const (Real.sin (x 2) ^ 2)
        exact (h1.fun_add h2).congr_deriv (by ring)
      exact (hasDerivAt_div_S2_r hS' (hB.const_mul (-Real.cos (x 2)))).deriv

private lemma coordinateD_kerrSpinConnLow_th_upper (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x) :
    (∀ μ ∈ ({0, 1, 3} : Finset (Fin 4)),
      coordinateD (fun y => kerrSpinConnLow s M a y 0 1 μ) x 2 = kerrSpinConnLowDth s M a x 0 1 μ ∧
      coordinateD (fun y => kerrSpinConnLow s M a y 0 2 μ) x 2 = kerrSpinConnLowDth s M a x 0 2 μ ∧
      coordinateD (fun y => kerrSpinConnLow s M a y 0 3 μ) x 2 = kerrSpinConnLowDth s M a x 0 3 μ ∧
      coordinateD (fun y => kerrSpinConnLow s M a y 1 2 μ) x 2 = kerrSpinConnLowDth s M a x 1 2 μ ∧
      coordinateD (fun y => kerrSpinConnLow s M a y 1 3 μ) x 2 = kerrSpinConnLowDth s M a x 1 3 μ ∧
      coordinateD (fun y => kerrSpinConnLow s M a y 2 3 μ) x 2 = kerrSpinConnLowDth s M a x 2 3 μ) := by
  have hS' : 0 < (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := hS
  have hSig := hasDerivAt_sigma_th a (x 1) (x 2)
  have hCos := Real.hasDerivAt_cos (x 2)
  have hSin := Real.hasDerivAt_sin (x 2)
  have hSn2 := hasDerivAt_sin_sq (x 2)
  have hCS := hasDerivAt_cos_mul_sin (x 2)
  intro μ hμ
  fin_cases μ
  · -- μ = 0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (0, 1, 0)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDth, kerrSigmaVal]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
      have hN : HasDerivAt (fun t => -M * s * (x 1 ^ 2 - a ^ 2 * Real.cos t ^ 2))
          (-M * s * (2 * a ^ 2 * Real.cos (x 2) * Real.sin (x 2))) (x 2) := by
        have h1 := ((hasDerivAt_const (x 2) (x 1 ^ 2)).sub ((hCos.pow 2).const_mul (a ^ 2))).const_mul (-M * s)
        exact h1.congr_deriv (by ring)
      exact (hasDerivAt_div_S2_th hS' hN).deriv
    · exact coordinateD_of_const_update _ x 2 0 (fun t => by rfl)
    · exact coordinateD_of_const_update _ x 2 0 (fun t => by rfl)
    · exact coordinateD_of_const_update _ x 2 0 (fun t => by rfl)
    · exact coordinateD_of_const_update _ x 2 0 (fun t => by rfl)
    · -- (2, 3, 0)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDth, kerrSigmaVal]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
      have hN : HasDerivAt (fun t => 2 * M * a * Real.cos t * x 1)
          (-2 * M * a * Real.sin (x 2) * x 1) (x 2) := by
        have h1 := (hCos.const_mul (2 * M * a)).mul_const (x 1)
        exact h1.congr_deriv (by ring)
      exact (hasDerivAt_div_S2_th hS' hN).deriv
  · -- μ = 1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact coordinateD_of_const_update _ x 2 0 (fun t => by rfl)
    · -- (0, 2, 1)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDth, kerrSigmaVal, kerrRho]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
      have hN : HasDerivAt (fun t => -a ^ 2 * Real.cos t * s * Real.sin t)
          (-a ^ 2 * s * (Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2)) (x 2) := by
        have h1 := hCS.const_mul (-a ^ 2 * s)
        exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
      exact (hasDerivAt_div_rhoS_th hS' hN).deriv
    · -- (0, 3, 1)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDth, kerrSigmaVal, kerrRho]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
      exact (hasDerivAt_div_rhoS_th hS' (hSin.const_mul (a * x 1))).deriv
    · exact coordinateD_of_const_update _ x 2 0 (fun t => by rfl)
    · exact coordinateD_of_const_update _ x 2 0 (fun t => by rfl)
    · -- (2, 3, 1)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDth, kerrSigmaVal]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
      have hN : HasDerivAt (fun t => a * Real.cos t * s) (-a * Real.sin (x 2) * s) (x 2) := by
        have h1 := (hCos.const_mul a).mul_const s
        exact h1.congr_deriv (by ring)
      exact (hasDerivAt_div_S_th hS' hN).deriv
  · simp at hμ
  · -- μ = 3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (0, 1, 3)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDth, kerrSigmaVal]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
      have hB : HasDerivAt (fun t => M * (x 1 ^ 2 - a ^ 2 * Real.cos t ^ 2) +
          x 1 * (x 1 ^ 2 + a ^ 2 * Real.cos t ^ 2))
          (M * (2 * a ^ 2 * Real.cos (x 2) * Real.sin (x 2)) +
            x 1 * (-2 * a ^ 2 * Real.cos (x 2) * Real.sin (x 2))) (x 2) := by
        have h1 := ((hasDerivAt_const (x 2) (x 1 ^ 2)).sub ((hCos.pow 2).const_mul (a ^ 2))).const_mul M
        have h2 := hSig.const_mul (x 1)
        exact (h1.fun_add h2).congr_deriv (by ring)
      have hN := (hSn2.const_mul (a * s)).fun_mul hB
      exact (hasDerivAt_div_S2_th hS' (hN.congr_deriv (by ring))).deriv
    · -- (0, 2, 3)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDth, kerrSigmaVal, kerrRho]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
      have hN : HasDerivAt (fun t => a * Real.cos t * Real.sin t * Delta M a (x 1))
          (a * Delta M a (x 1) * (Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2)) (x 2) := by
        have h1 := hCS.const_mul (a * Delta M a (x 1))
        exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
      exact (hasDerivAt_div_2rhoS_th hS' hN).deriv
    · -- (0, 3, 3)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDth, kerrSigmaVal, kerrRho]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
      have hN : HasDerivAt (fun t => -x 1 * s * Real.sin t * Delta M a (x 1))
          (-x 1 * s * Real.cos (x 2) * Delta M a (x 1)) (x 2) := by
        have h1 := (hSin.const_mul (-x 1 * s)).mul_const (Delta M a (x 1))
        exact h1.congr_deriv (by ring)
      exact (hasDerivAt_div_2rhoS_th hS' hN).deriv
    · -- (1, 2, 3)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDth, kerrSigmaVal, kerrRho]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
      have hN : HasDerivAt (fun t => -a * Real.cos t * Real.sin t)
          (-a * (Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2)) (x 2) := by
        have h1 := hCS.const_mul (-a)
        exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
      exact (hasDerivAt_div_rho_th hS' hN).deriv
    · -- (1, 3, 3)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDth, kerrSigmaVal, kerrRho]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
      exact (hasDerivAt_div_rho_th hS' (hSin.const_mul (-x 1 * s))).deriv
    · -- (2, 3, 3)
      unfold coordinateD
      dsimp only [kerrSpinConnLow, kerrSpinConnLowDth, kerrSigmaVal]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
      have hB : HasDerivAt (fun t => (x 1 ^ 2 + a ^ 2 * Real.cos t ^ 2) * (x 1 ^ 2 + a ^ 2) +
          2 * M * a ^ 2 * x 1 * Real.sin t ^ 2)
          ((-2 * a ^ 2 * Real.cos (x 2) * Real.sin (x 2)) * (x 1 ^ 2 + a ^ 2) +
            2 * M * a ^ 2 * x 1 * (2 * Real.sin (x 2) * Real.cos (x 2))) (x 2) := by
        have h1 := hSig.mul_const (x 1 ^ 2 + a ^ 2)
        have h2 := hSn2.const_mul (2 * M * a ^ 2 * x 1)
        exact (h1.fun_add h2).congr_deriv (by ring)
      have hN := (hCos.fun_neg).fun_mul hB
      exact (hasDerivAt_div_S2_th hS' (hN.congr_deriv (by ring))).deriv

/-! #### Exact Petrov Type D Frame Riemann Tensor `kerrFrameRiemann` -/

/-- Real part `α = Re(M / (r - i a c)³) = M r (r² - 3 a² c²) / Σ³` of the Kerr Weyl scalar `-Ψ₂`. -/
def kerrPsiRe (M a r c : ℝ) : ℝ :=
  M * r * (r ^ 2 - 3 * a ^ 2 * c ^ 2) / (kerrSigmaCoord a r c) ^ 3

/-- Imaginary part `β = Im(M / (r - i a c)³) = M a c (3 r² - a² c²) / Σ³` of `-Ψ₂`. -/
def kerrPsiIm (M a r c : ℝ) : ℝ :=
  M * a * c * (3 * r ^ 2 - a ^ 2 * c ^ 2) / (kerrSigmaCoord a r c) ^ 3

/-- Exact Petrov Type D frame Riemann components `R_{i j k l}` of the Kerr metric in the
EF principal null coframe, valid for ALL `r, c ∈ ℝ` with `Σ = r² + a² c² > 0` (including
both poles `c = ±1`, equator `c = 0`, all horizons, and negative `r`). -/
def kerrFrameRiemann (s M a r c : ℝ) (i j k l : Fin 4) : ℝ :=
  match i, j with
  | 0, 1 => match k, l with
    | 0, 1 => -2 * kerrPsiRe M a r c
    | 1, 0 => 2 * kerrPsiRe M a r c
    | 2, 3 => 2 * s * kerrPsiIm M a r c
    | 3, 2 => -2 * s * kerrPsiIm M a r c
    | _, _ => 0
  | 1, 0 => match k, l with
    | 0, 1 => 2 * kerrPsiRe M a r c
    | 1, 0 => -2 * kerrPsiRe M a r c
    | 2, 3 => -2 * s * kerrPsiIm M a r c
    | 3, 2 => 2 * s * kerrPsiIm M a r c
    | _, _ => 0
  | 2, 3 => match k, l with
    | 0, 1 => 2 * s * kerrPsiIm M a r c
    | 1, 0 => -2 * s * kerrPsiIm M a r c
    | 2, 3 => 2 * kerrPsiRe M a r c
    | 3, 2 => -2 * kerrPsiRe M a r c
    | _, _ => 0
  | 3, 2 => match k, l with
    | 0, 1 => -2 * s * kerrPsiIm M a r c
    | 1, 0 => 2 * s * kerrPsiIm M a r c
    | 2, 3 => -2 * kerrPsiRe M a r c
    | 3, 2 => 2 * kerrPsiRe M a r c
    | _, _ => 0
  | 0, 2 => match k, l with
    | 1, 2 => -kerrPsiRe M a r c
    | 2, 1 => kerrPsiRe M a r c
    | 1, 3 => s * kerrPsiIm M a r c
    | 3, 1 => -s * kerrPsiIm M a r c
    | _, _ => 0
  | 2, 0 => match k, l with
    | 1, 2 => kerrPsiRe M a r c
    | 2, 1 => -kerrPsiRe M a r c
    | 1, 3 => -s * kerrPsiIm M a r c
    | 3, 1 => s * kerrPsiIm M a r c
    | _, _ => 0
  | 1, 2 => match k, l with
    | 0, 2 => -kerrPsiRe M a r c
    | 2, 0 => kerrPsiRe M a r c
    | 0, 3 => -s * kerrPsiIm M a r c
    | 3, 0 => s * kerrPsiIm M a r c
    | _, _ => 0
  | 2, 1 => match k, l with
    | 0, 2 => kerrPsiRe M a r c
    | 2, 0 => -kerrPsiRe M a r c
    | 0, 3 => s * kerrPsiIm M a r c
    | 3, 0 => -s * kerrPsiIm M a r c
    | _, _ => 0
  | 0, 3 => match k, l with
    | 1, 2 => -s * kerrPsiIm M a r c
    | 2, 1 => s * kerrPsiIm M a r c
    | 1, 3 => -kerrPsiRe M a r c
    | 3, 1 => kerrPsiRe M a r c
    | _, _ => 0
  | 3, 0 => match k, l with
    | 1, 2 => s * kerrPsiIm M a r c
    | 2, 1 => -s * kerrPsiIm M a r c
    | 1, 3 => kerrPsiRe M a r c
    | 3, 1 => -kerrPsiRe M a r c
    | _, _ => 0
  | 1, 3 => match k, l with
    | 0, 2 => s * kerrPsiIm M a r c
    | 2, 0 => -s * kerrPsiIm M a r c
    | 0, 3 => -kerrPsiRe M a r c
    | 3, 0 => kerrPsiRe M a r c
    | _, _ => 0
  | 3, 1 => match k, l with
    | 0, 2 => -s * kerrPsiIm M a r c
    | 2, 0 => s * kerrPsiIm M a r c
    | 0, 3 => kerrPsiRe M a r c
    | 3, 0 => -kerrPsiRe M a r c
    | _, _ => 0
  | _, _ => 0

/-- Lowered Cartan curvature 2-form `Ω_{ij, μν} = ∑ e, η_{i e} cartanCurv e j μ ν`. -/
private def cartanCurvLow (s M a : ℝ) (x : E4) (i j μ ν : Fin 4) : ℝ :=
  ∑ e, kerrEta i e * cartanCurv s M a x e j μ ν

private lemma cartanCurvLow_formula (s M a : ℝ) (x : E4) (i j μ ν : Fin 4) :
    cartanCurvLow s M a x i j μ ν =
      coordinateD (fun y => kerrSpinConnLow s M a y i j ν) x μ -
      coordinateD (fun y => kerrSpinConnLow s M a y i j μ) x ν +
      ∑ d, (kerrSpinConnLow s M a x i d μ * kerrSpinConn s M a x d j ν -
            kerrSpinConnLow s M a x i d ν * kerrSpinConn s M a x d j μ) := by
  unfold cartanCurvLow cartanCurv
  have hswap : ∀ y : E4, ∀ d α : Fin 4,
      kerrSpinConn s M a y (kerrEtaSwap i) d α = kerrSpinConnLow s M a y i d α := by
    intro y d α
    unfold kerrSpinConn
    fin_cases i <;> rfl
  have h1 : ∀ f : Fin 4 → ℝ, ∑ e, kerrEta i e * f e = f (kerrEtaSwap i) := by
    intro f; fin_cases i <;> simp [kerrEta, kerrEtaSwap, Fin.sum_univ_four]
  rw [h1]
  simp only [hswap]

private lemma cartanCurvLow_antisymm_pair (s M a : ℝ) (x : E4) (i j μ ν : Fin 4) :
    cartanCurvLow s M a x i j ν μ = -cartanCurvLow s M a x i j μ ν := by
  rw [cartanCurvLow_formula, cartanCurvLow_formula]
  have hsum : (∑ d, (kerrSpinConnLow s M a x i d ν * kerrSpinConn s M a x d j μ -
      kerrSpinConnLow s M a x i d μ * kerrSpinConn s M a x d j ν)) =
      -(∑ d, (kerrSpinConnLow s M a x i d μ * kerrSpinConn s M a x d j ν -
      kerrSpinConnLow s M a x i d ν * kerrSpinConn s M a x d j μ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro d _; ring
  rw [hsum]; ring

private lemma cartanCurvLow_antisymm_frame (s M a : ℝ) (x : E4) (i j μ ν : Fin 4) :
    cartanCurvLow s M a x j i μ ν = -cartanCurvLow s M a x i j μ ν := by
  rw [cartanCurvLow_formula, cartanCurvLow_formula]
  have hneg : ∀ α : Fin 4,
      coordinateD (fun y => kerrSpinConnLow s M a y j i α) x =
        fun β => -coordinateD (fun y => kerrSpinConnLow s M a y i j α) x β := by
    intro α; funext β
    unfold coordinateD
    have hf : (fun t => kerrSpinConnLow s M a (Function.update x β t) j i α) =
        fun t => -kerrSpinConnLow s M a (Function.update x β t) i j α :=
      funext fun t => by linarith [kerrSpinConnLow_antisymm s M a (Function.update x β t) i j α]
    rw [hf, deriv.fun_neg]
  have hd1 := congrFun (hneg ν) μ
  have hd2 := congrFun (hneg μ) ν
  rw [hd1, hd2]
  have hsum : (∑ d, (kerrSpinConnLow s M a x j d μ * kerrSpinConn s M a x d i ν -
      kerrSpinConnLow s M a x j d ν * kerrSpinConn s M a x d i μ)) =
      -(∑ d, (kerrSpinConnLow s M a x i d μ * kerrSpinConn s M a x d j ν -
      kerrSpinConnLow s M a x i d ν * kerrSpinConn s M a x d j μ)) := by
    have hterm : ∀ α β : Fin 4,
        (∑ d, kerrSpinConnLow s M a x j d α * kerrSpinConn s M a x d i β) =
        ∑ d, kerrSpinConnLow s M a x i d β * kerrSpinConn s M a x d j α := by
      intro α β
      calc
        ∑ d, kerrSpinConnLow s M a x j d α * kerrSpinConn s M a x d i β
          = ∑ d, (-kerrSpinConnLow s M a x d j α) * (-kerrSpinConnLow s M a x i (kerrEtaSwap d) β) := by
            apply Finset.sum_congr rfl; intro d _
            have h1 := kerrSpinConnLow_antisymm s M a x j d α
            have h2 := kerrSpinConnLow_antisymm s M a x (kerrEtaSwap d) i β
            unfold kerrSpinConn
            have h3 : kerrSpinConnLow s M a x j d α = -kerrSpinConnLow s M a x d j α := by linarith
            have h4 : kerrSpinConnLow s M a x (kerrEtaSwap d) i β =
                -kerrSpinConnLow s M a x i (kerrEtaSwap d) β := by linarith
            rw [h3, h4]
        _ = ∑ d, kerrSpinConnLow s M a x i (kerrEtaSwap d) β * kerrSpinConnLow s M a x d j α := by
            apply Finset.sum_congr rfl; intro d _; ring
        _ = ∑ d, kerrSpinConnLow s M a x i d β * kerrSpinConn s M a x d j α := by
            simp only [Fin.sum_univ_four, kerrSpinConn, kerrEtaSwap]
            ring
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hterm μ ν, hterm ν μ]
    ring
  rw [hsum]; ring

private def framePullbackRiemann (s M a : ℝ) (x : E4) (i j μ ν : Fin 4) : ℝ :=
  ∑ c, ∑ d, kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j c d *
    kerrCoframe s M a x c μ * kerrCoframe s M a x d ν

private lemma framePullbackRiemann_antisymm_pair (s M a : ℝ) (x : E4) (i j μ ν : Fin 4) :
    framePullbackRiemann s M a x i j ν μ = -framePullbackRiemann s M a x i j μ ν := by
  unfold framePullbackRiemann
  have hanti : ∀ c d : Fin 4,
      kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j d c =
        -kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j c d := by
    intro c d; fin_cases i <;> fin_cases j <;> fin_cases c <;> fin_cases d <;>
      simp [kerrFrameRiemann]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro c _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro d _
  rw [hanti c d]; ring

private lemma framePullbackRiemann_antisymm_frame (s M a : ℝ) (x : E4) (i j μ ν : Fin 4) :
    framePullbackRiemann s M a x j i μ ν = -framePullbackRiemann s M a x i j μ ν := by
  unfold framePullbackRiemann
  have hanti : ∀ c d : Fin 4,
      kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) j i c d =
        -kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j c d := by
    intro c d; fin_cases i <;> fin_cases j <;> fin_cases c <;> fin_cases d <;>
      simp [kerrFrameRiemann]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro c _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro d _
  rw [hanti c d]; ring

private lemma cartanCurvLow_const_coord (s M a : ℝ) (x : E4) (i j ν : Fin 4) :
    coordinateD (fun y => kerrSpinConnLow s M a y i j ν) x 0 = 0 ∧
    coordinateD (fun y => kerrSpinConnLow s M a y i j ν) x 3 = 0 := by
  constructor
  · exact coordinateD_of_const_update _ x 0 (kerrSpinConnLow s M a x i j ν) (fun t => by
      fin_cases i <;> fin_cases j <;> fin_cases ν <;> simp [kerrSpinConnLow, kerrSigmaVal, kerrRho])
  · exact coordinateD_of_const_update _ x 3 (kerrSpinConnLow s M a x i j ν) (fun t => by
      fin_cases i <;> fin_cases j <;> fin_cases ν <;> simp [kerrSpinConnLow, kerrSigmaVal, kerrRho])

/-- Helper: Algebraic Cartan 2nd structure check for each of the 6 upper frame pairs `(i, j)`. -/
private def cartanCurvExpr (s M a : ℝ) (x : E4) (i j μ ν : Fin 4) : ℝ :=
  (match μ with | 0 => 0 | 1 => kerrSpinConnLowDr s M a x i j ν | 2 => kerrSpinConnLowDth s M a x i j ν | 3 => 0) -
  (match ν with | 0 => 0 | 1 => kerrSpinConnLowDr s M a x i j μ | 2 => kerrSpinConnLowDth s M a x i j μ | 3 => 0) +
  ∑ d, (kerrSpinConnLow s M a x i d μ * kerrSpinConn s M a x d j ν -
        kerrSpinConnLow s M a x i d ν * kerrSpinConn s M a x d j μ)

private lemma cartanCurvLow_eq_expr_01 (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x)
    (μ ν : Fin 4) (hμν : (μ, ν) ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4))) :
    cartanCurvLow s M a x 0 1 μ ν = cartanCurvExpr s M a x 0 1 μ ν := by
  have hr := coordinateD_kerrSpinConnLow_r_upper s M a x hS
  have hth := coordinateD_kerrSpinConnLow_th_upper s M a x hS
  rw [cartanCurvLow_formula]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hμν
  rcases hμν with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold cartanCurvExpr; rw [(cartanCurvLow_const_coord s M a x 0 1 1).1, (hr 0 (by decide)).1]
  · unfold cartanCurvExpr; rw [(cartanCurvLow_const_coord s M a x 0 1 2).1, (hth 0 (by decide)).1]
  · unfold cartanCurvExpr; rw [(cartanCurvLow_const_coord s M a x 0 1 3).1, (cartanCurvLow_const_coord s M a x 0 1 0).2]
  · unfold cartanCurvExpr; rw [(hr 2 (by decide)).1, (hth 1 (by decide)).1]
  · unfold cartanCurvExpr; rw [(hr 3 (by decide)).1, (cartanCurvLow_const_coord s M a x 0 1 1).2]
  · unfold cartanCurvExpr; rw [(hth 3 (by decide)).1, (cartanCurvLow_const_coord s M a x 0 1 2).2]

private lemma cartanCurvLow_eq_expr_02 (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x)
    (μ ν : Fin 4) (hμν : (μ, ν) ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4))) :
    cartanCurvLow s M a x 0 2 μ ν = cartanCurvExpr s M a x 0 2 μ ν := by
  have hr := coordinateD_kerrSpinConnLow_r_upper s M a x hS
  have hth := coordinateD_kerrSpinConnLow_th_upper s M a x hS
  rw [cartanCurvLow_formula]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hμν
  rcases hμν with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold cartanCurvExpr; rw [(cartanCurvLow_const_coord s M a x 0 2 1).1, (hr 0 (by decide)).2.1]
  · unfold cartanCurvExpr; rw [(cartanCurvLow_const_coord s M a x 0 2 2).1, (hth 0 (by decide)).2.1]
  · unfold cartanCurvExpr; rw [(cartanCurvLow_const_coord s M a x 0 2 3).1, (cartanCurvLow_const_coord s M a x 0 2 0).2]
  · unfold cartanCurvExpr; rw [(hr 2 (by decide)).2.1, (hth 1 (by decide)).2.1]
  · unfold cartanCurvExpr; rw [(hr 3 (by decide)).2.1, (cartanCurvLow_const_coord s M a x 0 2 1).2]
  · unfold cartanCurvExpr; rw [(hth 3 (by decide)).2.1, (cartanCurvLow_const_coord s M a x 0 2 2).2]

private lemma cartanCurvLow_eq_expr_03 (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x)
    (μ ν : Fin 4) (hμν : (μ, ν) ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4))) :
    cartanCurvLow s M a x 0 3 μ ν = cartanCurvExpr s M a x 0 3 μ ν := by
  have hr := coordinateD_kerrSpinConnLow_r_upper s M a x hS
  have hth := coordinateD_kerrSpinConnLow_th_upper s M a x hS
  rw [cartanCurvLow_formula]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hμν
  rcases hμν with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold cartanCurvExpr; rw [(cartanCurvLow_const_coord s M a x 0 3 1).1, (hr 0 (by decide)).2.2.1]
  · unfold cartanCurvExpr; rw [(cartanCurvLow_const_coord s M a x 0 3 2).1, (hth 0 (by decide)).2.2.1]
  · unfold cartanCurvExpr; rw [(cartanCurvLow_const_coord s M a x 0 3 3).1, (cartanCurvLow_const_coord s M a x 0 3 0).2]
  · unfold cartanCurvExpr; rw [(hr 2 (by decide)).2.2.1, (hth 1 (by decide)).2.2.1]
  · unfold cartanCurvExpr; rw [(hr 3 (by decide)).2.2.1, (cartanCurvLow_const_coord s M a x 0 3 1).2]
  · unfold cartanCurvExpr; rw [(hth 3 (by decide)).2.2.1, (cartanCurvLow_const_coord s M a x 0 3 2).2]

private lemma cartanCurvLow_eq_expr_12 (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x)
    (μ ν : Fin 4) (hμν : (μ, ν) ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4))) :
    cartanCurvLow s M a x 1 2 μ ν = cartanCurvExpr s M a x 1 2 μ ν := by
  have hr := coordinateD_kerrSpinConnLow_r_upper s M a x hS
  have hth := coordinateD_kerrSpinConnLow_th_upper s M a x hS
  rw [cartanCurvLow_formula]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hμν
  rcases hμν with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold cartanCurvExpr; rw [(cartanCurvLow_const_coord s M a x 1 2 1).1, (hr 0 (by decide)).2.2.2.1]
  · unfold cartanCurvExpr; rw [(cartanCurvLow_const_coord s M a x 1 2 2).1, (hth 0 (by decide)).2.2.2.1]
  · unfold cartanCurvExpr; rw [(cartanCurvLow_const_coord s M a x 1 2 3).1, (cartanCurvLow_const_coord s M a x 1 2 0).2]
  · unfold cartanCurvExpr; rw [(hr 2 (by decide)).2.2.2.1, (hth 1 (by decide)).2.2.2.1]
  · unfold cartanCurvExpr; rw [(hr 3 (by decide)).2.2.2.1, (cartanCurvLow_const_coord s M a x 1 2 1).2]
  · unfold cartanCurvExpr; rw [(hth 3 (by decide)).2.2.2.1, (cartanCurvLow_const_coord s M a x 1 2 2).2]

private lemma cartanCurvLow_eq_expr_13 (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x)
    (μ ν : Fin 4) (hμν : (μ, ν) ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4))) :
    cartanCurvLow s M a x 1 3 μ ν = cartanCurvExpr s M a x 1 3 μ ν := by
  have hr := coordinateD_kerrSpinConnLow_r_upper s M a x hS
  have hth := coordinateD_kerrSpinConnLow_th_upper s M a x hS
  rw [cartanCurvLow_formula]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hμν
  rcases hμν with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold cartanCurvExpr; rw [(cartanCurvLow_const_coord s M a x 1 3 1).1, (hr 0 (by decide)).2.2.2.2.1]
  · unfold cartanCurvExpr; rw [(cartanCurvLow_const_coord s M a x 1 3 2).1, (hth 0 (by decide)).2.2.2.2.1]
  · unfold cartanCurvExpr; rw [(cartanCurvLow_const_coord s M a x 1 3 3).1, (cartanCurvLow_const_coord s M a x 1 3 0).2]
  · unfold cartanCurvExpr; rw [(hr 2 (by decide)).2.2.2.2.1, (hth 1 (by decide)).2.2.2.2.1]
  · unfold cartanCurvExpr; rw [(hr 3 (by decide)).2.2.2.2.1, (cartanCurvLow_const_coord s M a x 1 3 1).2]
  · unfold cartanCurvExpr; rw [(hth 3 (by decide)).2.2.2.2.1, (cartanCurvLow_const_coord s M a x 1 3 2).2]

private lemma cartanCurvLow_eq_expr_23 (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x)
    (μ ν : Fin 4) (hμν : (μ, ν) ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4))) :
    cartanCurvLow s M a x 2 3 μ ν = cartanCurvExpr s M a x 2 3 μ ν := by
  have hr := coordinateD_kerrSpinConnLow_r_upper s M a x hS
  have hth := coordinateD_kerrSpinConnLow_th_upper s M a x hS
  rw [cartanCurvLow_formula]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hμν
  rcases hμν with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold cartanCurvExpr; rw [(cartanCurvLow_const_coord s M a x 2 3 1).1, (hr 0 (by decide)).2.2.2.2.2]
  · unfold cartanCurvExpr; rw [(cartanCurvLow_const_coord s M a x 2 3 2).1, (hth 0 (by decide)).2.2.2.2.2]
  · unfold cartanCurvExpr; rw [(cartanCurvLow_const_coord s M a x 2 3 3).1, (cartanCurvLow_const_coord s M a x 2 3 0).2]
  · unfold cartanCurvExpr; rw [(hr 2 (by decide)).2.2.2.2.2, (hth 1 (by decide)).2.2.2.2.2]
  · unfold cartanCurvExpr; rw [(hr 3 (by decide)).2.2.2.2.2, (cartanCurvLow_const_coord s M a x 2 3 1).2]
  · unfold cartanCurvExpr; rw [(hth 3 (by decide)).2.2.2.2.2, (cartanCurvLow_const_coord s M a x 2 3 2).2]

/-! Fast 4-term explicit expansions of `framePullbackRiemann` for the 6 upper frame pairs. -/

private lemma framePullbackRiemann_01 (s M a : ℝ) (x : E4) (μ ν : Fin 4) :
    framePullbackRiemann s M a x 0 1 μ ν =
      -2 * kerrPsiRe M a (x 1) (Real.cos (x 2)) *
        (kerrCoframe s M a x 0 μ * kerrCoframe s M a x 1 ν -
         kerrCoframe s M a x 1 μ * kerrCoframe s M a x 0 ν) +
      2 * s * kerrPsiIm M a (x 1) (Real.cos (x 2)) *
        (kerrCoframe s M a x 2 μ * kerrCoframe s M a x 3 ν -
         kerrCoframe s M a x 3 μ * kerrCoframe s M a x 2 ν) := by
  simp only [framePullbackRiemann, Fin.sum_univ_four, kerrFrameRiemann]; ring

private lemma framePullbackRiemann_02 (s M a : ℝ) (x : E4) (μ ν : Fin 4) :
    framePullbackRiemann s M a x 0 2 μ ν =
      -kerrPsiRe M a (x 1) (Real.cos (x 2)) *
        (kerrCoframe s M a x 1 μ * kerrCoframe s M a x 2 ν -
         kerrCoframe s M a x 2 μ * kerrCoframe s M a x 1 ν) +
      s * kerrPsiIm M a (x 1) (Real.cos (x 2)) *
        (kerrCoframe s M a x 1 μ * kerrCoframe s M a x 3 ν -
         kerrCoframe s M a x 3 μ * kerrCoframe s M a x 1 ν) := by
  simp only [framePullbackRiemann, Fin.sum_univ_four, kerrFrameRiemann]; ring

private lemma framePullbackRiemann_03 (s M a : ℝ) (x : E4) (μ ν : Fin 4) :
    framePullbackRiemann s M a x 0 3 μ ν =
      -s * kerrPsiIm M a (x 1) (Real.cos (x 2)) *
        (kerrCoframe s M a x 1 μ * kerrCoframe s M a x 2 ν -
         kerrCoframe s M a x 2 μ * kerrCoframe s M a x 1 ν) -
      kerrPsiRe M a (x 1) (Real.cos (x 2)) *
        (kerrCoframe s M a x 1 μ * kerrCoframe s M a x 3 ν -
         kerrCoframe s M a x 3 μ * kerrCoframe s M a x 1 ν) := by
  simp only [framePullbackRiemann, Fin.sum_univ_four, kerrFrameRiemann]; ring

private lemma framePullbackRiemann_12 (s M a : ℝ) (x : E4) (μ ν : Fin 4) :
    framePullbackRiemann s M a x 1 2 μ ν =
      -kerrPsiRe M a (x 1) (Real.cos (x 2)) *
        (kerrCoframe s M a x 0 μ * kerrCoframe s M a x 2 ν -
         kerrCoframe s M a x 2 μ * kerrCoframe s M a x 0 ν) -
      s * kerrPsiIm M a (x 1) (Real.cos (x 2)) *
        (kerrCoframe s M a x 0 μ * kerrCoframe s M a x 3 ν -
         kerrCoframe s M a x 3 μ * kerrCoframe s M a x 0 ν) := by
  simp only [framePullbackRiemann, Fin.sum_univ_four, kerrFrameRiemann]; ring

private lemma framePullbackRiemann_13 (s M a : ℝ) (x : E4) (μ ν : Fin 4) :
    framePullbackRiemann s M a x 1 3 μ ν =
      s * kerrPsiIm M a (x 1) (Real.cos (x 2)) *
        (kerrCoframe s M a x 0 μ * kerrCoframe s M a x 2 ν -
         kerrCoframe s M a x 2 μ * kerrCoframe s M a x 0 ν) -
      kerrPsiRe M a (x 1) (Real.cos (x 2)) *
        (kerrCoframe s M a x 0 μ * kerrCoframe s M a x 3 ν -
         kerrCoframe s M a x 3 μ * kerrCoframe s M a x 0 ν) := by
  simp only [framePullbackRiemann, Fin.sum_univ_four, kerrFrameRiemann]; ring

private lemma framePullbackRiemann_23 (s M a : ℝ) (x : E4) (μ ν : Fin 4) :
    framePullbackRiemann s M a x 2 3 μ ν =
      2 * s * kerrPsiIm M a (x 1) (Real.cos (x 2)) *
        (kerrCoframe s M a x 0 μ * kerrCoframe s M a x 1 ν -
         kerrCoframe s M a x 1 μ * kerrCoframe s M a x 0 ν) +
      2 * kerrPsiRe M a (x 1) (Real.cos (x 2)) *
        (kerrCoframe s M a x 2 μ * kerrCoframe s M a x 3 ν -
         kerrCoframe s M a x 3 μ * kerrCoframe s M a x 2 ν) := by
  simp only [framePullbackRiemann, Fin.sum_univ_four, kerrFrameRiemann]; ring

private lemma cartanCurvExpr_eq_frame_01 (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) :
    cartanCurvExpr s M a x 0 1 0 1 = framePullbackRiemann s M a x 0 1 0 1 ∧
    cartanCurvExpr s M a x 0 1 0 2 = framePullbackRiemann s M a x 0 1 0 2 ∧
    cartanCurvExpr s M a x 0 1 0 3 = framePullbackRiemann s M a x 0 1 0 3 ∧
    cartanCurvExpr s M a x 0 1 1 2 = framePullbackRiemann s M a x 0 1 1 2 ∧
    cartanCurvExpr s M a x 0 1 1 3 = framePullbackRiemann s M a x 0 1 1 3 ∧
    cartanCurvExpr s M a x 0 1 2 3 = framePullbackRiemann s M a x 0 1 2 3 := by
  have hSne : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 ≠ 0 := ne_of_gt hS
  have hρ2 : (kerrRho a x) ^ 2 = (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := kerrRho_sq hS
  have hρne : kerrRho a x ≠ 0 := kerrRho_ne_zero hS
  have hcs : (Real.sin (x 2)) ^ 2 = 1 - (Real.cos (x 2)) ^ 2 := Real.sin_sq (x 2)
  have hred := kerr_pow_reduce hρ2 hcs
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [framePullbackRiemann_01];
     simp only [cartanCurvExpr, Fin.sum_univ_four, kerrSpinConn, kerrEtaSwap, kerrSpinConnLow,
       kerrSpinConnLowDr, kerrSpinConnLowDth, kerrCoframe, kerrPsiRe, kerrPsiIm,
       kerrSigmaVal, kerrSigmaCoord, Delta];
     try field_simp [hSne, hρne];
     first | ring1 |
       (ring_nf
        try rw [hred.1]
        try rw [hred.2.1]
        try rw [hred.2.2.1]
        try rw [hred.2.2.2.1]
        try rw [hred.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.2.2.2.2]
        ring))

private lemma cartanCurvExpr_eq_frame_02_a (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) :
    cartanCurvExpr s M a x 0 2 0 1 = framePullbackRiemann s M a x 0 2 0 1 ∧
    cartanCurvExpr s M a x 0 2 0 2 = framePullbackRiemann s M a x 0 2 0 2 ∧
    cartanCurvExpr s M a x 0 2 0 3 = framePullbackRiemann s M a x 0 2 0 3 := by
  have hSne : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 ≠ 0 := ne_of_gt hS
  have hρ2 : (kerrRho a x) ^ 2 = (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := kerrRho_sq hS
  have hρne : kerrRho a x ≠ 0 := kerrRho_ne_zero hS
  have hcs : (Real.sin (x 2)) ^ 2 = 1 - (Real.cos (x 2)) ^ 2 := Real.sin_sq (x 2)
  have hred := kerr_pow_reduce hρ2 hcs
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
  · refine ⟨?_, ?_, ?_⟩ <;>
    (rw [framePullbackRiemann_02];
     simp only [cartanCurvExpr, Fin.sum_univ_four, kerrSpinConn, kerrEtaSwap, kerrSpinConnLow,
       kerrSpinConnLowDr, kerrSpinConnLowDth, kerrCoframe, kerrPsiRe, kerrPsiIm,
       kerrSigmaVal, kerrSigmaCoord, Delta];
     try field_simp [hSne, hρne];
     first | ring1 |
       (ring_nf
        try rw [hred.1]
        try rw [hred.2.1]
        try rw [hred.2.2.1]
        try rw [hred.2.2.2.1]
        try rw [hred.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.2.2.2.2]
        ring))

private lemma cartanCurvExpr_eq_frame_02_b (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) :
    cartanCurvExpr s M a x 0 2 1 2 = framePullbackRiemann s M a x 0 2 1 2 ∧
    cartanCurvExpr s M a x 0 2 1 3 = framePullbackRiemann s M a x 0 2 1 3 ∧
    cartanCurvExpr s M a x 0 2 2 3 = framePullbackRiemann s M a x 0 2 2 3 := by
  have hSne : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 ≠ 0 := ne_of_gt hS
  have hρ2 : (kerrRho a x) ^ 2 = (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := kerrRho_sq hS
  have hρne : kerrRho a x ≠ 0 := kerrRho_ne_zero hS
  have hcs : (Real.sin (x 2)) ^ 2 = 1 - (Real.cos (x 2)) ^ 2 := Real.sin_sq (x 2)
  have hred := kerr_pow_reduce hρ2 hcs
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
  · refine ⟨?_, ?_, ?_⟩ <;>
    (rw [framePullbackRiemann_02];
     simp only [cartanCurvExpr, Fin.sum_univ_four, kerrSpinConn, kerrEtaSwap, kerrSpinConnLow,
       kerrSpinConnLowDr, kerrSpinConnLowDth, kerrCoframe, kerrPsiRe, kerrPsiIm,
       kerrSigmaVal, kerrSigmaCoord, Delta];
     try field_simp [hSne, hρne];
     first | ring1 |
       (ring_nf
        try rw [hred.1]
        try rw [hred.2.1]
        try rw [hred.2.2.1]
        try rw [hred.2.2.2.1]
        try rw [hred.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.2.2.2.2]
        ring))

private lemma cartanCurvExpr_eq_frame_02 (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) :
    cartanCurvExpr s M a x 0 2 0 1 = framePullbackRiemann s M a x 0 2 0 1 ∧
    cartanCurvExpr s M a x 0 2 0 2 = framePullbackRiemann s M a x 0 2 0 2 ∧
    cartanCurvExpr s M a x 0 2 0 3 = framePullbackRiemann s M a x 0 2 0 3 ∧
    cartanCurvExpr s M a x 0 2 1 2 = framePullbackRiemann s M a x 0 2 1 2 ∧
    cartanCurvExpr s M a x 0 2 1 3 = framePullbackRiemann s M a x 0 2 1 3 ∧
    cartanCurvExpr s M a x 0 2 2 3 = framePullbackRiemann s M a x 0 2 2 3 := by
  obtain ⟨a1, a2, a3⟩ := cartanCurvExpr_eq_frame_02_a s M a x hs hS
  obtain ⟨a4, a5, a6⟩ := cartanCurvExpr_eq_frame_02_b s M a x hs hS
  exact ⟨a1, a2, a3, a4, a5, a6⟩

private lemma cartanCurvExpr_eq_frame_03_a (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) :
    cartanCurvExpr s M a x 0 3 0 1 = framePullbackRiemann s M a x 0 3 0 1 ∧
    cartanCurvExpr s M a x 0 3 0 2 = framePullbackRiemann s M a x 0 3 0 2 ∧
    cartanCurvExpr s M a x 0 3 0 3 = framePullbackRiemann s M a x 0 3 0 3 := by
  have hSpos : 0 < (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := hS
  have hρpos : 0 < kerrRho a x := kerrRho_pos hS
  have hρ2 : (kerrRho a x) ^ 2 = (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := kerrRho_sq hS
  have hcs : (Real.sin (x 2)) ^ 2 = 1 - (Real.cos (x 2)) ^ 2 := Real.sin_sq (x 2)
  have hred := kerr_pow_reduce hρ2 hcs
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
  · refine ⟨?_, ?_, ?_⟩ <;>
    (rw [framePullbackRiemann_03];
     simp only [cartanCurvExpr, Fin.sum_univ_four, kerrSpinConn, kerrEtaSwap, kerrSpinConnLow,
       kerrSpinConnLowDr, kerrSpinConnLowDth, kerrCoframe, kerrPsiRe, kerrPsiIm,
       kerrSigmaVal, kerrSigmaCoord, Delta];
     generalize hSg : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 = S at hSpos hρ2 hred ⊢;
     field_simp;
     try (ring_nf;
          try rw [hred.1];
          try rw [hred.2.2.2.2.2.2.2.2.1];
          try rw [← hSg];
          try ring))

private lemma cartanCurvExpr_eq_frame_03_b (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) :
    cartanCurvExpr s M a x 0 3 1 2 = framePullbackRiemann s M a x 0 3 1 2 ∧
    cartanCurvExpr s M a x 0 3 1 3 = framePullbackRiemann s M a x 0 3 1 3 ∧
    cartanCurvExpr s M a x 0 3 2 3 = framePullbackRiemann s M a x 0 3 2 3 := by
  have hSpos : 0 < (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := hS
  have hρpos : 0 < kerrRho a x := kerrRho_pos hS
  have hρ2 : (kerrRho a x) ^ 2 = (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := kerrRho_sq hS
  have hcs : (Real.sin (x 2)) ^ 2 = 1 - (Real.cos (x 2)) ^ 2 := Real.sin_sq (x 2)
  have hred := kerr_pow_reduce hρ2 hcs
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
  · refine ⟨?_, ?_, ?_⟩ <;>
    (rw [framePullbackRiemann_03];
     simp only [cartanCurvExpr, Fin.sum_univ_four, kerrSpinConn, kerrEtaSwap, kerrSpinConnLow,
       kerrSpinConnLowDr, kerrSpinConnLowDth, kerrCoframe, kerrPsiRe, kerrPsiIm,
       kerrSigmaVal, kerrSigmaCoord, Delta];
     generalize hSg : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 = S at hSpos hρ2 hred ⊢;
     field_simp;
     try (ring_nf;
          try rw [hred.1];
          try rw [hred.2.2.2.2.2.2.2.1];
          try rw [hred.2.2.2.2.2.2.2.2.1];
          try rw [← hSg];
          try ring))

private lemma cartanCurvExpr_eq_frame_03 (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) :
    cartanCurvExpr s M a x 0 3 0 1 = framePullbackRiemann s M a x 0 3 0 1 ∧
    cartanCurvExpr s M a x 0 3 0 2 = framePullbackRiemann s M a x 0 3 0 2 ∧
    cartanCurvExpr s M a x 0 3 0 3 = framePullbackRiemann s M a x 0 3 0 3 ∧
    cartanCurvExpr s M a x 0 3 1 2 = framePullbackRiemann s M a x 0 3 1 2 ∧
    cartanCurvExpr s M a x 0 3 1 3 = framePullbackRiemann s M a x 0 3 1 3 ∧
    cartanCurvExpr s M a x 0 3 2 3 = framePullbackRiemann s M a x 0 3 2 3 := by
  obtain ⟨a1, a2, a3⟩ := cartanCurvExpr_eq_frame_03_a s M a x hs hS
  obtain ⟨a4, a5, a6⟩ := cartanCurvExpr_eq_frame_03_b s M a x hs hS
  exact ⟨a1, a2, a3, a4, a5, a6⟩

private lemma cartanCurvExpr_eq_frame_12 (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) :
    cartanCurvExpr s M a x 1 2 0 1 = framePullbackRiemann s M a x 1 2 0 1 ∧
    cartanCurvExpr s M a x 1 2 0 2 = framePullbackRiemann s M a x 1 2 0 2 ∧
    cartanCurvExpr s M a x 1 2 0 3 = framePullbackRiemann s M a x 1 2 0 3 ∧
    cartanCurvExpr s M a x 1 2 1 2 = framePullbackRiemann s M a x 1 2 1 2 ∧
    cartanCurvExpr s M a x 1 2 1 3 = framePullbackRiemann s M a x 1 2 1 3 ∧
    cartanCurvExpr s M a x 1 2 2 3 = framePullbackRiemann s M a x 1 2 2 3 := by
  have hSne : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 ≠ 0 := ne_of_gt hS
  have hρ2 : (kerrRho a x) ^ 2 = (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := kerrRho_sq hS
  have hρne : kerrRho a x ≠ 0 := kerrRho_ne_zero hS
  have hcs : (Real.sin (x 2)) ^ 2 = 1 - (Real.cos (x 2)) ^ 2 := Real.sin_sq (x 2)
  have hred := kerr_pow_reduce hρ2 hcs
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [framePullbackRiemann_12];
     simp only [cartanCurvExpr, Fin.sum_univ_four, kerrSpinConn, kerrEtaSwap, kerrSpinConnLow,
       kerrSpinConnLowDr, kerrSpinConnLowDth, kerrCoframe, kerrPsiRe, kerrPsiIm,
       kerrSigmaVal, kerrSigmaCoord, Delta];
     try field_simp [hSne, hρne];
     first | ring1 |
       (ring_nf
        try rw [hred.1]
        try rw [hred.2.1]
        try rw [hred.2.2.1]
        try rw [hred.2.2.2.1]
        try rw [hred.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.2.2.2.1]
        try rw [hred.2.2.2.2.2.2.2.2.2.2.2]
        ring))

private lemma cartanCurvExpr_eq_frame_13 (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) :
    cartanCurvExpr s M a x 1 3 0 1 = framePullbackRiemann s M a x 1 3 0 1 ∧
    cartanCurvExpr s M a x 1 3 0 2 = framePullbackRiemann s M a x 1 3 0 2 ∧
    cartanCurvExpr s M a x 1 3 0 3 = framePullbackRiemann s M a x 1 3 0 3 ∧
    cartanCurvExpr s M a x 1 3 1 2 = framePullbackRiemann s M a x 1 3 1 2 ∧
    cartanCurvExpr s M a x 1 3 1 3 = framePullbackRiemann s M a x 1 3 1 3 ∧
    cartanCurvExpr s M a x 1 3 2 3 = framePullbackRiemann s M a x 1 3 2 3 := by
  have hSpos : 0 < (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := hS
  have hρpos : 0 < kerrRho a x := kerrRho_pos hS
  have hρ2 : (kerrRho a x) ^ 2 = (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := kerrRho_sq hS
  have hcs : (Real.sin (x 2)) ^ 2 = 1 - (Real.cos (x 2)) ^ 2 := Real.sin_sq (x 2)
  have hred := kerr_pow_reduce hρ2 hcs
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [framePullbackRiemann_13];
     simp only [cartanCurvExpr, Fin.sum_univ_four, kerrSpinConn, kerrEtaSwap, kerrSpinConnLow,
       kerrSpinConnLowDr, kerrSpinConnLowDth, kerrCoframe, kerrPsiRe, kerrPsiIm,
       kerrSigmaVal, kerrSigmaCoord, Delta];
     generalize hSg : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 = S at hSpos hρ2 hred ⊢;
     field_simp;
     try (ring_nf;
          try rw [hred.1];
          try rw [hred.2.2.2.2.2.2.2.1];
          try rw [hred.2.2.2.2.2.2.2.2.1];
          try rw [← hSg];
          try ring))

private lemma cartanCurvExpr_eq_frame_23_a (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) :
    cartanCurvExpr s M a x 2 3 0 1 = framePullbackRiemann s M a x 2 3 0 1 ∧
    cartanCurvExpr s M a x 2 3 0 2 = framePullbackRiemann s M a x 2 3 0 2 ∧
    cartanCurvExpr s M a x 2 3 0 3 = framePullbackRiemann s M a x 2 3 0 3 := by
  have hSne : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 ≠ 0 := ne_of_gt hS
  have hρne : kerrRho a x ≠ 0 := kerrRho_ne_zero hS
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
  · refine ⟨?_, ?_, ?_⟩ <;>
    (rw [framePullbackRiemann_23];
     simp only [cartanCurvExpr, Fin.sum_univ_four, kerrSpinConn, kerrEtaSwap, kerrSpinConnLow,
       kerrSpinConnLowDr, kerrSpinConnLowDth, kerrCoframe, kerrPsiRe, kerrPsiIm,
       kerrSigmaVal, kerrSigmaCoord, Delta];
     try field_simp [hSne, hρne];
     ring)

private lemma cartanCurvExpr_eq_frame_23_b (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) :
    cartanCurvExpr s M a x 2 3 1 2 = framePullbackRiemann s M a x 2 3 1 2 ∧
    cartanCurvExpr s M a x 2 3 1 3 = framePullbackRiemann s M a x 2 3 1 3 ∧
    cartanCurvExpr s M a x 2 3 2 3 = framePullbackRiemann s M a x 2 3 2 3 := by
  have hSpos : 0 < (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := hS
  have hρpos : 0 < kerrRho a x := kerrRho_pos hS
  have hρ2 : (kerrRho a x) ^ 2 = (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := kerrRho_sq hS
  have hcs : (Real.sin (x 2)) ^ 2 = 1 - (Real.cos (x 2)) ^ 2 := Real.sin_sq (x 2)
  have hred := kerr_pow_reduce hρ2 hcs
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
  · refine ⟨?_, ?_, ?_⟩ <;>
    (rw [framePullbackRiemann_23];
     simp only [cartanCurvExpr, Fin.sum_univ_four, kerrSpinConn, kerrEtaSwap, kerrSpinConnLow,
       kerrSpinConnLowDr, kerrSpinConnLowDth, kerrCoframe, kerrPsiRe, kerrPsiIm,
       kerrSigmaVal, kerrSigmaCoord, Delta];
     generalize hSg : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 = S at hSpos hρ2 hred ⊢;
     field_simp;
     try (ring_nf;
          try rw [hred.1];
          try rw [hred.2.2.2.2.2.2.2.1];
          try rw [hred.2.2.2.2.2.2.2.2.1];
          try rw [← hSg];
          try ring))

private lemma cartanCurvExpr_eq_frame_23 (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) :
    cartanCurvExpr s M a x 2 3 0 1 = framePullbackRiemann s M a x 2 3 0 1 ∧
    cartanCurvExpr s M a x 2 3 0 2 = framePullbackRiemann s M a x 2 3 0 2 ∧
    cartanCurvExpr s M a x 2 3 0 3 = framePullbackRiemann s M a x 2 3 0 3 ∧
    cartanCurvExpr s M a x 2 3 1 2 = framePullbackRiemann s M a x 2 3 1 2 ∧
    cartanCurvExpr s M a x 2 3 1 3 = framePullbackRiemann s M a x 2 3 1 3 ∧
    cartanCurvExpr s M a x 2 3 2 3 = framePullbackRiemann s M a x 2 3 2 3 := by
  obtain ⟨a1, a2, a3⟩ := cartanCurvExpr_eq_frame_23_a s M a x hs hS
  obtain ⟨a4, a5, a6⟩ := cartanCurvExpr_eq_frame_23_b s M a x hs hS
  exact ⟨a1, a2, a3, a4, a5, a6⟩

private lemma cartanCurvLow_eq_framePullback_of_upper (s M a : ℝ) (x : E4) (i j : Fin 4)
    (h01 : cartanCurvLow s M a x i j 0 1 = framePullbackRiemann s M a x i j 0 1)
    (h02 : cartanCurvLow s M a x i j 0 2 = framePullbackRiemann s M a x i j 0 2)
    (h03 : cartanCurvLow s M a x i j 0 3 = framePullbackRiemann s M a x i j 0 3)
    (h12 : cartanCurvLow s M a x i j 1 2 = framePullbackRiemann s M a x i j 1 2)
    (h13 : cartanCurvLow s M a x i j 1 3 = framePullbackRiemann s M a x i j 1 3)
    (h23 : cartanCurvLow s M a x i j 2 3 = framePullbackRiemann s M a x i j 2 3)
    (μ ν : Fin 4) :
    cartanCurvLow s M a x i j μ ν = framePullbackRiemann s M a x i j μ ν := by
  have hdiag : ∀ k : Fin 4, cartanCurvLow s M a x i j k k = framePullbackRiemann s M a x i j k k := by
    intro k
    have h1 : cartanCurvLow s M a x i j k k = 0 := by
      linarith [cartanCurvLow_antisymm_pair s M a x i j k k]
    have h2 : framePullbackRiemann s M a x i j k k = 0 := by
      linarith [framePullbackRiemann_antisymm_pair s M a x i j k k]
    rw [h1, h2]
  fin_cases μ <;> fin_cases ν
  · exact hdiag 0
  · exact h01
  · exact h02
  · exact h03
  · change cartanCurvLow s M a x i j 1 0 = framePullbackRiemann s M a x i j 1 0
    rw [cartanCurvLow_antisymm_pair, framePullbackRiemann_antisymm_pair, h01]
  · exact hdiag 1
  · exact h12
  · exact h13
  · change cartanCurvLow s M a x i j 2 0 = framePullbackRiemann s M a x i j 2 0
    rw [cartanCurvLow_antisymm_pair, framePullbackRiemann_antisymm_pair, h02]
  · change cartanCurvLow s M a x i j 2 1 = framePullbackRiemann s M a x i j 2 1
    rw [cartanCurvLow_antisymm_pair, framePullbackRiemann_antisymm_pair, h12]
  · exact hdiag 2
  · exact h23
  · change cartanCurvLow s M a x i j 3 0 = framePullbackRiemann s M a x i j 3 0
    rw [cartanCurvLow_antisymm_pair, framePullbackRiemann_antisymm_pair, h03]
  · change cartanCurvLow s M a x i j 3 1 = framePullbackRiemann s M a x i j 3 1
    rw [cartanCurvLow_antisymm_pair, framePullbackRiemann_antisymm_pair, h13]
  · change cartanCurvLow s M a x i j 3 2 = framePullbackRiemann s M a x i j 3 2
    rw [cartanCurvLow_antisymm_pair, framePullbackRiemann_antisymm_pair, h23]
  · exact hdiag 3

/-- **Cartan's Second Structure Equation Evaluation (all `(r, θ)` with `Σ > 0`):**
For EVERY `r, θ ∈ ℝ` with `Σ > 0` and `s² = 1` (including horizons `Δ = 0`, negative `r`,
off-ring `r = 0`, and both poles), the lowered Cartan curvature 2-form equals the Petrov Type D
frame Riemann tensor pulled back by `kerrCoframe`. -/
theorem cartanCurv_eq_frameRiemann (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (i j μ ν : Fin 4) :
    ∑ e, kerrEta i e * cartanCurv s M a x e j μ ν =
      ∑ c, ∑ d, kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j c d *
        kerrCoframe s M a x c μ * kerrCoframe s M a x d ν := by
  change cartanCurvLow s M a x i j μ ν = framePullbackRiemann s M a x i j μ ν
  have hdiag : ∀ k : Fin 4, cartanCurvLow s M a x k k μ ν = framePullbackRiemann s M a x k k μ ν := by
    intro k
    have h1 : cartanCurvLow s M a x k k μ ν = 0 := by
      linarith [cartanCurvLow_antisymm_frame s M a x k k μ ν]
    have h2 : framePullbackRiemann s M a x k k μ ν = 0 := by
      linarith [framePullbackRiemann_antisymm_frame s M a x k k μ ν]
    rw [h1, h2]
  have h01 : ∀ α β, cartanCurvLow s M a x 0 1 α β = framePullbackRiemann s M a x 0 1 α β := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := cartanCurvExpr_eq_frame_01 s M a x hs hS
    exact cartanCurvLow_eq_framePullback_of_upper s M a x 0 1
      ((cartanCurvLow_eq_expr_01 s M a x hS 0 1 (by decide)).trans a1)
      ((cartanCurvLow_eq_expr_01 s M a x hS 0 2 (by decide)).trans a2)
      ((cartanCurvLow_eq_expr_01 s M a x hS 0 3 (by decide)).trans a3)
      ((cartanCurvLow_eq_expr_01 s M a x hS 1 2 (by decide)).trans a4)
      ((cartanCurvLow_eq_expr_01 s M a x hS 1 3 (by decide)).trans a5)
      ((cartanCurvLow_eq_expr_01 s M a x hS 2 3 (by decide)).trans a6)
  have h02 : ∀ α β, cartanCurvLow s M a x 0 2 α β = framePullbackRiemann s M a x 0 2 α β := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := cartanCurvExpr_eq_frame_02 s M a x hs hS
    exact cartanCurvLow_eq_framePullback_of_upper s M a x 0 2
      ((cartanCurvLow_eq_expr_02 s M a x hS 0 1 (by decide)).trans a1)
      ((cartanCurvLow_eq_expr_02 s M a x hS 0 2 (by decide)).trans a2)
      ((cartanCurvLow_eq_expr_02 s M a x hS 0 3 (by decide)).trans a3)
      ((cartanCurvLow_eq_expr_02 s M a x hS 1 2 (by decide)).trans a4)
      ((cartanCurvLow_eq_expr_02 s M a x hS 1 3 (by decide)).trans a5)
      ((cartanCurvLow_eq_expr_02 s M a x hS 2 3 (by decide)).trans a6)
  have h03 : ∀ α β, cartanCurvLow s M a x 0 3 α β = framePullbackRiemann s M a x 0 3 α β := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := cartanCurvExpr_eq_frame_03 s M a x hs hS
    exact cartanCurvLow_eq_framePullback_of_upper s M a x 0 3
      ((cartanCurvLow_eq_expr_03 s M a x hS 0 1 (by decide)).trans a1)
      ((cartanCurvLow_eq_expr_03 s M a x hS 0 2 (by decide)).trans a2)
      ((cartanCurvLow_eq_expr_03 s M a x hS 0 3 (by decide)).trans a3)
      ((cartanCurvLow_eq_expr_03 s M a x hS 1 2 (by decide)).trans a4)
      ((cartanCurvLow_eq_expr_03 s M a x hS 1 3 (by decide)).trans a5)
      ((cartanCurvLow_eq_expr_03 s M a x hS 2 3 (by decide)).trans a6)
  have h12 : ∀ α β, cartanCurvLow s M a x 1 2 α β = framePullbackRiemann s M a x 1 2 α β := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := cartanCurvExpr_eq_frame_12 s M a x hs hS
    exact cartanCurvLow_eq_framePullback_of_upper s M a x 1 2
      ((cartanCurvLow_eq_expr_12 s M a x hS 0 1 (by decide)).trans a1)
      ((cartanCurvLow_eq_expr_12 s M a x hS 0 2 (by decide)).trans a2)
      ((cartanCurvLow_eq_expr_12 s M a x hS 0 3 (by decide)).trans a3)
      ((cartanCurvLow_eq_expr_12 s M a x hS 1 2 (by decide)).trans a4)
      ((cartanCurvLow_eq_expr_12 s M a x hS 1 3 (by decide)).trans a5)
      ((cartanCurvLow_eq_expr_12 s M a x hS 2 3 (by decide)).trans a6)
  have h13 : ∀ α β, cartanCurvLow s M a x 1 3 α β = framePullbackRiemann s M a x 1 3 α β := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := cartanCurvExpr_eq_frame_13 s M a x hs hS
    exact cartanCurvLow_eq_framePullback_of_upper s M a x 1 3
      ((cartanCurvLow_eq_expr_13 s M a x hS 0 1 (by decide)).trans a1)
      ((cartanCurvLow_eq_expr_13 s M a x hS 0 2 (by decide)).trans a2)
      ((cartanCurvLow_eq_expr_13 s M a x hS 0 3 (by decide)).trans a3)
      ((cartanCurvLow_eq_expr_13 s M a x hS 1 2 (by decide)).trans a4)
      ((cartanCurvLow_eq_expr_13 s M a x hS 1 3 (by decide)).trans a5)
      ((cartanCurvLow_eq_expr_13 s M a x hS 2 3 (by decide)).trans a6)
  have h23 : ∀ α β, cartanCurvLow s M a x 2 3 α β = framePullbackRiemann s M a x 2 3 α β := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := cartanCurvExpr_eq_frame_23 s M a x hs hS
    exact cartanCurvLow_eq_framePullback_of_upper s M a x 2 3
      ((cartanCurvLow_eq_expr_23 s M a x hS 0 1 (by decide)).trans a1)
      ((cartanCurvLow_eq_expr_23 s M a x hS 0 2 (by decide)).trans a2)
      ((cartanCurvLow_eq_expr_23 s M a x hS 0 3 (by decide)).trans a3)
      ((cartanCurvLow_eq_expr_23 s M a x hS 1 2 (by decide)).trans a4)
      ((cartanCurvLow_eq_expr_23 s M a x hS 1 3 (by decide)).trans a5)
      ((cartanCurvLow_eq_expr_23 s M a x hS 2 3 (by decide)).trans a6)
  fin_cases i <;> fin_cases j
  · exact hdiag 0
  · exact h01 μ ν
  · exact h02 μ ν
  · exact h03 μ ν
  · change cartanCurvLow s M a x 1 0 μ ν = framePullbackRiemann s M a x 1 0 μ ν
    rw [cartanCurvLow_antisymm_frame, framePullbackRiemann_antisymm_frame, h01]
  · exact hdiag 1
  · exact h12 μ ν
  · exact h13 μ ν
  · change cartanCurvLow s M a x 2 0 μ ν = framePullbackRiemann s M a x 2 0 μ ν
    rw [cartanCurvLow_antisymm_frame, framePullbackRiemann_antisymm_frame, h02]
  · change cartanCurvLow s M a x 2 1 μ ν = framePullbackRiemann s M a x 2 1 μ ν
    rw [cartanCurvLow_antisymm_frame, framePullbackRiemann_antisymm_frame, h12]
  · exact hdiag 2
  · exact h23 μ ν
  · change cartanCurvLow s M a x 3 0 μ ν = framePullbackRiemann s M a x 3 0 μ ν
    rw [cartanCurvLow_antisymm_frame, framePullbackRiemann_antisymm_frame, h03]
  · change cartanCurvLow s M a x 3 1 μ ν = framePullbackRiemann s M a x 3 1 μ ν
    rw [cartanCurvLow_antisymm_frame, framePullbackRiemann_antisymm_frame, h13]
  · change cartanCurvLow s M a x 3 2 μ ν = framePullbackRiemann s M a x 3 2 μ ν
    rw [cartanCurvLow_antisymm_frame, framePullbackRiemann_antisymm_frame, h23]
  · exact hdiag 3

/-- **Exact lowered 4D coordinate Riemann tensor of the full Kerr metric:**
`R_{σ ρ μ ν} = ∑ i j c d, R^{frame}_{i j c d}(r, cos θ) θ^i_σ θ^j_ρ θ^c_μ θ^d_ν`. -/
theorem coordRiemannLow_eq_frameRiemann (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) (σ ρ μ ν : Fin 4) :
    coordRiemannLow s M a x σ ρ μ ν =
      ∑ i, ∑ j, ∑ c, ∑ d, kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j c d *
        kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
        kerrCoframe s M a x c μ * kerrCoframe s M a x d ν := by
  rw [coordRiemannLow_eq_cartanCurv s M a x hs hS hsn σ ρ μ ν]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [cartanCurv_eq_frameRiemann s M a x hs hS i j μ ν]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro d _
  ring

/-! #### Exact Frame & Coordinate Ricci-Flatness, Kretschmann `K`, and Dual Kretschmann `*K` -/

/-- Exact 4-index antisymmetric Levi-Civita symbol `[a b c d]` (`[0, 1, 2, 3] = 1`),
defined canonically as the determinant of the index-selection matrix `δ_{i, ![a,b,c,d] j}`. -/
def leviCivita4 (a b c d : Fin 4) : ℝ :=
  (Matrix.of (fun i j : Fin 4 => if i = ![a, b, c, d] j then (1 : ℝ) else 0)).det

theorem leviCivita4_std : leviCivita4 0 1 2 3 = 1 := by
  have h1 : Matrix.of (fun i j : Fin 4 => if i = ![(0 : Fin 4), 1, 2, 3] j then (1 : ℝ) else 0) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  unfold leviCivita4
  rw [h1, Matrix.det_one]

/-- Exact multilinear determinant transformation law for `leviCivita4`:
`∑ μ ν α β, [μ ν α β] A^μ_c A^ν_d A^α_e A^β_f = det(A) * [c d e f]`. -/
theorem sum_leviCivita4_mul_matrix (A : Mat4) (c d e f : Fin 4) :
    ∑ μ, ∑ ν, ∑ α, ∑ β, leviCivita4 μ ν α β * A μ c * A ν d * A α e * A β f =
      A.det * leviCivita4 c d e f := by
  let P : Mat4 := Matrix.of (fun i j : Fin 4 => if i = ![c, d, e, f] j then (1 : ℝ) else 0)
  have hAP : (A * P).det = A.det * leviCivita4 c d e f := by
    rw [Matrix.det_mul]; rfl
  rw [← hAP]
  have hAP_entry : ∀ i j : Fin 4, (A * P) i j = A i (![c, d, e, f] j) := by
    intro i j
    simp only [Matrix.mul_apply, P, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  -- Expand (A * P).det by Matrix.det_apply'
  rw [Matrix.det_apply']
  -- Show each leviCivita4 μ ν α β equals ∑ σ : Perm (Fin 4), if σ = ![μ,ν,α,β] then sign σ else 0
  have hlc : ∀ μ ν α β : Fin 4,
      leviCivita4 μ ν α β =
        ∑ σ : Equiv.Perm (Fin 4),
          if σ 0 = μ ∧ σ 1 = ν ∧ σ 2 = α ∧ σ 3 = β then (Equiv.Perm.sign σ : ℝ) else 0 := by
    intro μ ν α β
    unfold leviCivita4
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl; intro σ _
    simp only [Matrix.of_apply, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    by_cases h0 : σ 0 = μ <;> by_cases h1 : σ 1 = ν <;>
      by_cases h2 : σ 2 = α <;> by_cases h3 : σ 3 = β <;>
      simp [h0, h1, h2, h3]
  simp_rw [hlc, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap1 : ∀ f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Equiv.Perm (Fin 4) → ℝ,
      (∑ σ, ∑ μ, ∑ ν, ∑ α, ∑ β, f μ ν α β σ) =
      ∑ μ, ∑ ν, ∑ α, ∑ β, ∑ σ, f μ ν α β σ := by
    intro F
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro μ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ν _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro α _
    exact Finset.sum_comm
  rw [← Finset.sum_comm, ← hswap1]
  apply Finset.sum_congr rfl; intro σ _
  have hcollapse : ∀ g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∑ μ, ∑ ν, ∑ α, ∑ β,
        (if σ 0 = μ ∧ σ 1 = ν ∧ σ 2 = α ∧ σ 3 = β then (Equiv.Perm.sign σ : ℝ) else 0) *
          g μ ν α β) =
      (Equiv.Perm.sign σ : ℝ) * g (σ 0) (σ 1) (σ 2) (σ 3) := by
    intro g
    have hstep : ∀ μ ν α β : Fin 4,
        (if σ 0 = μ ∧ σ 1 = ν ∧ σ 2 = α ∧ σ 3 = β then (Equiv.Perm.sign σ : ℝ) else 0) * g μ ν α β =
        if σ 0 = μ then if σ 1 = ν then if σ 2 = α then if σ 3 = β then
          (Equiv.Perm.sign σ : ℝ) * g μ ν α β else 0 else 0 else 0 else 0 := by
      intro μ ν α β
      by_cases h0 : σ 0 = μ <;> by_cases h1 : σ 1 = ν <;>
        by_cases h2 : σ 2 = α <;> by_cases h3 : σ 3 = β <;>
        simp [h0, h1, h2, h3]
    simp_rw [hstep]
    have hs1 : ∀ μ ν α : Fin 4,
        (∑ β, if σ 0 = μ then if σ 1 = ν then if σ 2 = α then if σ 3 = β then
          (Equiv.Perm.sign σ : ℝ) * g μ ν α β else 0 else 0 else 0 else 0) =
        if σ 0 = μ then if σ 1 = ν then if σ 2 = α then
          (Equiv.Perm.sign σ : ℝ) * g μ ν α (σ 3) else 0 else 0 else 0 := by
      intro μ ν α
      by_cases h0 : σ 0 = μ <;> by_cases h1 : σ 1 = ν <;> by_cases h2 : σ 2 = α <;>
        simp [h0, h1, h2]
    have hs2 : ∀ μ ν : Fin 4,
        (∑ α, if σ 0 = μ then if σ 1 = ν then if σ 2 = α then
          (Equiv.Perm.sign σ : ℝ) * g μ ν α (σ 3) else 0 else 0 else 0) =
        if σ 0 = μ then if σ 1 = ν then
          (Equiv.Perm.sign σ : ℝ) * g μ ν (σ 2) (σ 3) else 0 else 0 := by
      intro μ ν
      by_cases h0 : σ 0 = μ <;> by_cases h1 : σ 1 = ν <;> simp [h0, h1]
    have hs3 : ∀ μ : Fin 4,
        (∑ ν, if σ 0 = μ then if σ 1 = ν then
          (Equiv.Perm.sign σ : ℝ) * g μ ν (σ 2) (σ 3) else 0 else 0) =
        if σ 0 = μ then (Equiv.Perm.sign σ : ℝ) * g μ (σ 1) (σ 2) (σ 3) else 0 := by
      intro μ
      by_cases h0 : σ 0 = μ <;> simp [h0]
    simp_rw [hs1, hs2, hs3]
    simp
  have hmul : ∀ μ ν α β : Fin 4,
      (if σ 0 = μ ∧ σ 1 = ν ∧ σ 2 = α ∧ σ 3 = β then (Equiv.Perm.sign σ : ℝ) else 0) *
        A μ c * A ν d * A α e * A β f =
      (if σ 0 = μ ∧ σ 1 = ν ∧ σ 2 = α ∧ σ 3 = β then (Equiv.Perm.sign σ : ℝ) else 0) *
        (A μ c * A ν d * A α e * A β f) := by
    intro μ ν α β; ring
  simp_rw [hmul]
  rw [hcollapse (fun μ ν α β => A μ c * A ν d * A α e * A β f)]
  simp only [Fin.prod_univ_four, hAP_entry, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

/-- Frame Ricci tensor `R_{b d} = ∑ i k, η^{i k} R_{i b k d}`. -/
def frameRicci (s M a r c : ℝ) (b d : Fin 4) : ℝ :=
  ∑ i, ∑ k, kerrEta i k * kerrFrameRiemann s M a r c i b k d

/-- **Exact Vacuum Einstein Equation (Frame Ricci-Flatness):**
`R_{b d} = 0` for all `r, c ∈ ℝ` and all `b, d : Fin 4`. -/
theorem frameRicci_eq_zero (s M a r c : ℝ) (b d : Fin 4) :
    frameRicci s M a r c b d = 0 := by
  fin_cases b <;> fin_cases d <;>
    simp [frameRicci, kerrEta, kerrFrameRiemann, Fin.sum_univ_four] <;> ring

/-- Frame Kretschmann scalar `R_{i j k l} R^{i j k l}` of the Kerr Riemann tensor. -/
def frameKretschmann (s M a r c : ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l,
    kerrFrameRiemann s M a r c i j k l *
      kerrFrameRiemann s M a r c (kerrEtaSwap i) (kerrEtaSwap j) (kerrEtaSwap k) (kerrEtaSwap l)

/-- Equivalent 8-index contraction form with explicit `kerrEta` metric factors. -/
theorem frameKretschmann_eq_eta_sum (s M a r c : ℝ) :
    frameKretschmann s M a r c =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ i', ∑ j', ∑ k', ∑ l',
        kerrEta i i' * kerrEta j j' * kerrEta k k' * kerrEta l l' *
          kerrFrameRiemann s M a r c i j k l * kerrFrameRiemann s M a r c i' j' k' l' := by
  unfold frameKretschmann
  have h1 : ∀ u : Fin 4, ∀ f : Fin 4 → ℝ, ∑ v, kerrEta u v * f v = f (kerrEtaSwap u) := by
    intro u f; fin_cases u <;> simp [kerrEta, kerrEtaSwap, Fin.sum_univ_four]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  have hrew : ∀ i' j' k' l' : Fin 4,
      kerrEta i i' * kerrEta j j' * kerrEta k k' * kerrEta l l' *
        kerrFrameRiemann s M a r c i j k l * kerrFrameRiemann s M a r c i' j' k' l' =
      kerrEta i i' * (kerrEta j j' * (kerrEta k k' * (kerrEta l l' *
        (kerrFrameRiemann s M a r c i j k l * kerrFrameRiemann s M a r c i' j' k' l')))) := by
    intro _ _ _ _; ring
  simp_rw [hrew, ← Finset.mul_sum, h1]

/-- **Exact Off-Equator Frame Kretschmann Identity (ALL `r, c ∈ ℝ` with `Σ > 0`):**
`R_{abcd} R^{abcd} = GlobalCausalBridges.kerrKretschmannCoord M a r c`. -/
theorem frameKretschmann_eq_kerrKretschmannCoord (s M a r c : ℝ) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaCoord a r c) :
    frameKretschmann s M a r c = kerrKretschmannCoord M a r c := by
  have hSne : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0 := ne_of_gt hS
  have hpair : ∀ i j : Fin 4,
      (∑ k, ∑ l, kerrFrameRiemann s M a r c i j k l *
        kerrFrameRiemann s M a r c (kerrEtaSwap i) (kerrEtaSwap j) (kerrEtaSwap k) (kerrEtaSwap l)) =
      match i, j with
      | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 8 * ((kerrPsiRe M a r c) ^ 2 - s ^ 2 * (kerrPsiIm M a r c) ^ 2)
      | 0, 2 | 2, 0 | 1, 2 | 2, 1 | 0, 3 | 3, 0 | 1, 3 | 3, 1 =>
          2 * ((kerrPsiRe M a r c) ^ 2 - s ^ 2 * (kerrPsiIm M a r c) ^ 2)
      | _, _ => 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.sum_univ_four, kerrEtaSwap, kerrFrameRiemann]; ring)
  have h48 : frameKretschmann s M a r c = 48 * ((kerrPsiRe M a r c) ^ 2 - (kerrPsiIm M a r c) ^ 2) := by
    unfold frameKretschmann
    simp_rw [hpair]
    simp only [Fin.sum_univ_four]
    rw [hs]; ring
  rw [h48]
  unfold kerrPsiRe kerrPsiIm kerrKretschmannCoord kerrSigmaCoord
  dsimp only
  field_simp [hSne]
  ring

/-- Frame dual Weyl / Chern--Pontryagin contraction
`*K = (1/2) ∑ i j k l e f, (s * [k l e f]) R_{i j}^{e f} R^{i j k l}`. -/
def frameDualKretschmann (s M a r c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l, ∑ e, ∑ f,
    (s * leviCivita4 k l e f) *
      kerrFrameRiemann s M a r c i j (kerrEtaSwap e) (kerrEtaSwap f) *
      kerrFrameRiemann s M a r c (kerrEtaSwap i) (kerrEtaSwap j) (kerrEtaSwap k) (kerrEtaSwap l)

private lemma leviCivita4_eval :
    leviCivita4 0 1 2 3 = 1 ∧ leviCivita4 0 1 3 2 = -1 ∧
    leviCivita4 1 0 2 3 = -1 ∧ leviCivita4 1 0 3 2 = 1 ∧
    leviCivita4 2 3 0 1 = 1 ∧ leviCivita4 2 3 1 0 = -1 ∧
    leviCivita4 3 2 0 1 = -1 ∧ leviCivita4 3 2 1 0 = 1 ∧
    leviCivita4 0 2 1 3 = -1 ∧ leviCivita4 0 2 3 1 = 1 ∧
    leviCivita4 2 0 1 3 = 1 ∧ leviCivita4 2 0 3 1 = -1 ∧
    leviCivita4 1 3 0 2 = -1 ∧ leviCivita4 1 3 2 0 = 1 ∧
    leviCivita4 3 1 0 2 = 1 ∧ leviCivita4 3 1 2 0 = -1 ∧
    leviCivita4 0 3 1 2 = 1 ∧ leviCivita4 0 3 2 1 = -1 ∧
    leviCivita4 3 0 1 2 = -1 ∧ leviCivita4 3 0 2 1 = 1 ∧
    leviCivita4 1 2 0 3 = 1 ∧ leviCivita4 1 2 3 0 = -1 ∧
    leviCivita4 2 1 0 3 = -1 ∧ leviCivita4 2 1 3 0 = 1 := by
  have h00 : (0 : Fin 4).succAbove 0 = 1 := by decide
  have h01 : (0 : Fin 4).succAbove 1 = 2 := by decide
  have h02 : (0 : Fin 4).succAbove 2 = 3 := by decide
  have h10 : (1 : Fin 4).succAbove 0 = 0 := by decide
  have h11 : (1 : Fin 4).succAbove 1 = 2 := by decide
  have h12 : (1 : Fin 4).succAbove 2 = 3 := by decide
  have h20 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have h21 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have h22 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have h30 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have h31 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have h32 : (3 : Fin 4).succAbove 2 = 2 := by decide
  have hs2 : Fin.succ (2 : Fin 3) = 3 := by decide
  have h3v : ((3 : Fin 4) : ℕ) = 3 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold leviCivita4
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.of_apply,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, hs2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, Fin.val_two, h3v]
    norm_num

private lemma leviCivita4_rep (a b c d : Fin 4)
    (h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) :
    leviCivita4 a b c d = 0 := by
  unfold leviCivita4
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Matrix.det_zero_of_column_eq (by decide : (0 : Fin 4) ≠ 1) (fun i => by simp)
  · exact Matrix.det_zero_of_column_eq (by decide : (0 : Fin 4) ≠ 2) (fun i => by simp)
  · exact Matrix.det_zero_of_column_eq (by decide : (0 : Fin 4) ≠ 3) (fun i => by simp)
  · exact Matrix.det_zero_of_column_eq (by decide : (1 : Fin 4) ≠ 2) (fun i => by simp)
  · exact Matrix.det_zero_of_column_eq (by decide : (1 : Fin 4) ≠ 3) (fun i => by simp)
  · exact Matrix.det_zero_of_column_eq (by decide : (2 : Fin 4) ≠ 3) (fun i => by simp)

private lemma sum_leviCivita4_inner (F : Fin 4 → Fin 4 → ℝ) (k l : Fin 4) :
    ∑ e, ∑ f, leviCivita4 k l e f * F e f =
      match k, l with
      | 0, 1 => F 2 3 - F 3 2
      | 1, 0 => F 3 2 - F 2 3
      | 2, 3 => F 0 1 - F 1 0
      | 3, 2 => F 1 0 - F 0 1
      | 0, 2 => F 3 1 - F 1 3
      | 2, 0 => F 1 3 - F 3 1
      | 1, 3 => F 2 0 - F 0 2
      | 3, 1 => F 0 2 - F 2 0
      | 0, 3 => F 1 2 - F 2 1
      | 3, 0 => F 2 1 - F 1 2
      | 1, 2 => F 0 3 - F 3 0
      | 2, 1 => F 3 0 - F 0 3
      | _, _ => 0 := by
  have hlc := leviCivita4_eval
  have hr01 : ∀ u v w : Fin 4, leviCivita4 u u v w = 0 := fun _ _ _ => leviCivita4_rep _ _ _ _ (Or.inl rfl)
  have hr02 : ∀ u v w : Fin 4, leviCivita4 u v u w = 0 := fun _ _ _ => leviCivita4_rep _ _ _ _ (Or.inr (Or.inl rfl))
  have hr03 : ∀ u v w : Fin 4, leviCivita4 u v w u = 0 := fun _ _ _ => leviCivita4_rep _ _ _ _ (Or.inr (Or.inr (Or.inl rfl)))
  have hr12 : ∀ u v w : Fin 4, leviCivita4 u v v w = 0 := fun _ _ _ => leviCivita4_rep _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hr13 : ∀ u v w : Fin 4, leviCivita4 u v w v = 0 := fun _ _ _ => leviCivita4_rep _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hr23 : ∀ u v w : Fin 4, leviCivita4 u v w w = 0 := fun _ _ _ => leviCivita4_rep _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  match k, l with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => simp only [Fin.sum_univ_four, hr01]; ring
  | 0, 1 => simp only [Fin.sum_univ_four, hr02, hr03, hr12, hr13, hr23, hlc.1, hlc.2.1]; ring
  | 0, 2 => simp only [Fin.sum_univ_four, hr02, hr03, hr12, hr13, hr23,
      hlc.2.2.2.2.2.2.2.2.1, hlc.2.2.2.2.2.2.2.2.2.1]; ring
  | 0, 3 => simp only [Fin.sum_univ_four, hr02, hr03, hr12, hr13, hr23,
      hlc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hlc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring
  | 1, 0 => simp only [Fin.sum_univ_four, hr02, hr03, hr12, hr13, hr23, hlc.2.2.1, hlc.2.2.2.1]; ring
  | 1, 2 => simp only [Fin.sum_univ_four, hr02, hr03, hr12, hr13, hr23,
      hlc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hlc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring
  | 1, 3 => simp only [Fin.sum_univ_four, hr02, hr03, hr12, hr13, hr23,
      hlc.2.2.2.2.2.2.2.2.2.2.2.2.1, hlc.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring
  | 2, 0 => simp only [Fin.sum_univ_four, hr02, hr03, hr12, hr13, hr23,
      hlc.2.2.2.2.2.2.2.2.2.2.1, hlc.2.2.2.2.2.2.2.2.2.2.2.1]; ring
  | 2, 1 => simp only [Fin.sum_univ_four, hr02, hr03, hr12, hr13, hr23,
      hlc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hlc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; ring
  | 2, 3 => simp only [Fin.sum_univ_four, hr02, hr03, hr12, hr13, hr23,
      hlc.2.2.2.2.1, hlc.2.2.2.2.2.1]; ring
  | 3, 0 => simp only [Fin.sum_univ_four, hr02, hr03, hr12, hr13, hr23,
      hlc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hlc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring
  | 3, 1 => simp only [Fin.sum_univ_four, hr02, hr03, hr12, hr13, hr23,
      hlc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hlc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring
  | 3, 2 => simp only [Fin.sum_univ_four, hr02, hr03, hr12, hr13, hr23,
      hlc.2.2.2.2.2.2.1, hlc.2.2.2.2.2.2.2.1]; ring

/-- **Exact Off-Equator Frame Dual Kretschmann Identity (ALL `r, c ∈ ℝ` with `Σ > 0`):**
`R_{abcd} (*R)^{abcd} = GlobalCausalBridges.kerrDualKretschmannCoord M a r c`. -/
theorem frameDualKretschmann_eq_kerrDualKretschmannCoord (s M a r c : ℝ) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaCoord a r c) :
    frameDualKretschmann s M a r c = kerrDualKretschmannCoord M a r c := by
  have hSne : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0 := ne_of_gt hS
  have hpair : ∀ i j : Fin 4,
      (∑ k, ∑ l, ∑ e, ∑ f, (s * leviCivita4 k l e f) *
        kerrFrameRiemann s M a r c i j (kerrEtaSwap e) (kerrEtaSwap f) *
        kerrFrameRiemann s M a r c (kerrEtaSwap i) (kerrEtaSwap j) (kerrEtaSwap k) (kerrEtaSwap l)) =
      match i, j with
      | 0, 1 | 1, 0 | 2, 3 | 3, 2 => -32 * s ^ 2 * kerrPsiRe M a r c * kerrPsiIm M a r c
      | 0, 2 | 2, 0 | 1, 2 | 2, 1 | 0, 3 | 3, 0 | 1, 3 | 3, 1 =>
          -8 * s ^ 2 * kerrPsiRe M a r c * kerrPsiIm M a r c
      | _, _ => 0 := by
    intro i j
    have hfactor : ∀ k l : Fin 4,
        (∑ e, ∑ f, (s * leviCivita4 k l e f) *
          kerrFrameRiemann s M a r c i j (kerrEtaSwap e) (kerrEtaSwap f) *
          kerrFrameRiemann s M a r c (kerrEtaSwap i) (kerrEtaSwap j) (kerrEtaSwap k) (kerrEtaSwap l)) =
        s * (∑ e, ∑ f, leviCivita4 k l e f *
          kerrFrameRiemann s M a r c i j (kerrEtaSwap e) (kerrEtaSwap f)) *
        kerrFrameRiemann s M a r c (kerrEtaSwap i) (kerrEtaSwap j) (kerrEtaSwap k) (kerrEtaSwap l) := by
      intro k l
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    simp_rw [hfactor, sum_leviCivita4_inner]
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.sum_univ_four, kerrEtaSwap, kerrFrameRiemann]; ring)
  have h96 : frameDualKretschmann s M a r c = -(96 * kerrPsiRe M a r c * kerrPsiIm M a r c) := by
    unfold frameDualKretschmann
    simp_rw [hpair]
    simp only [Fin.sum_univ_four]
    rw [hs]; ring
  rw [h96]
  unfold kerrPsiRe kerrPsiIm kerrDualKretschmannCoord kerrSigmaCoord
  dsimp only
  field_simp [hSne]
  ring

/-- **Exact Off-Equator Two-Invariant Identity (ALL `r, c ∈ ℝ` with `Σ > 0`):**
`K² + (*K)² = (48 M²)² / Σ⁶`. -/
theorem frame_two_invariant_identity (s M a r c : ℝ) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaCoord a r c) :
    (frameKretschmann s M a r c) ^ 2 + (frameDualKretschmann s M a r c) ^ 2 =
      (48 * M ^ 2) ^ 2 / (kerrSigmaCoord a r c) ^ 6 := by
  rw [frameKretschmann_eq_kerrKretschmannCoord s M a r c hs hS,
      frameDualKretschmann_eq_kerrDualKretschmannCoord s M a r c hs hS]
  exact kerr_two_invariant_identity_coord M a r c hS

/-- Exact sphere-level agreement for EVERY `p : Sphere` (including BOTH poles `z = ±1` and
equator `z = 0`) and EVERY signed `r ∈ ℝ` with `kerrSigma a r p > 0`. -/
theorem frame_contractions_match_sphere_invariants (s M a r : ℝ) (p : Sphere)
    (hs : s ^ 2 = 1) (hS : 0 < kerrSigma a r p) :
    frameKretschmann s M a r ((p : E3) 2) = kerrKretschmann M a r p ∧
    frameDualKretschmann s M a r ((p : E3) 2) = kerrDualKretschmann M a r p ∧
    (frameKretschmann s M a r ((p : E3) 2)) ^ 2 +
      (frameDualKretschmann s M a r ((p : E3) 2)) ^ 2 =
      (48 * M ^ 2) ^ 2 / (kerrSigma a r p) ^ 6 :=
  ⟨frameKretschmann_eq_kerrKretschmannCoord s M a r ((p : E3) 2) hs hS,
   frameDualKretschmann_eq_kerrDualKretschmannCoord s M a r ((p : E3) 2) hs hS,
   frame_two_invariant_identity s M a r ((p : E3) 2) hs hS⟩

/-! #### Exact 4D Coordinate Contractions `coordRicci`, `coordKretschmann`, `coordDualKretschmann` -/

/-- Exact 4D coordinate Ricci tensor `R_{ρ ν} = ∑ λ, R^λ_{ρ λ ν}`. -/
def coordRicci (s M a : ℝ) (x : E4) (ρ ν : Fin 4) : ℝ :=
  ∑ lam, coordRiemann s M a x lam ρ lam ν

/-- Raised 4D coordinate Riemann tensor `R^{σ ρ μ ν}` via `kerrFullInverse`. -/
def coordRiemannUp (s M a : ℝ) (x : E4) (σ ρ μ ν : Fin 4) : ℝ :=
  ∑ σ', ∑ ρ', ∑ μ', ∑ ν',
    kerrFullInverse s M a x σ σ' * kerrFullInverse s M a x ρ ρ' *
    kerrFullInverse s M a x μ μ' * kerrFullInverse s M a x ν ν' *
    coordRiemannLow s M a x σ' ρ' μ' ν'

/-- Mixed 4D coordinate Riemann tensor `R_{σ ρ}^{α β} = ∑ α' β', g^{α α'} g^{β β'} R_{σ ρ α' β'}`. -/
def coordRiemannMix (s M a : ℝ) (x : E4) (σ ρ α β : Fin 4) : ℝ :=
  ∑ α', ∑ β', kerrFullInverse s M a x α α' * kerrFullInverse s M a x β β' *
    coordRiemannLow s M a x σ ρ α' β'

/-- **Exact 4D Coordinate Kretschmann Contraction** `R_{σ ρ μ ν} R^{σ ρ μ ν}` of `fullMetric s M a`. -/
def coordKretschmann (s M a : ℝ) (x : E4) : ℝ :=
  ∑ σ, ∑ ρ, ∑ μ, ∑ ν, coordRiemannLow s M a x σ ρ μ ν * coordRiemannUp s M a x σ ρ μ ν

/-- **Exact 4D Coordinate Dual Weyl / Chern--Pontryagin Contraction**
`(1/2) ∑ σ ρ μ ν α β, ε_{μ ν α β} R_{σ ρ}^{α β} R^{σ ρ μ ν}` with oriented volume form
`ε_{μ ν α β} = (Σ sin θ) [μ ν α β]`. -/
def coordDualKretschmann (s M a : ℝ) (x : E4) : ℝ :=
  (1 / 2 : ℝ) * ∑ σ, ∑ ρ, ∑ μ, ∑ ν, ∑ α, ∑ β,
    (kerrSigmaVal a x * Real.sin (x 2) * leviCivita4 μ ν α β) *
      coordRiemannMix s M a x σ ρ α β * coordRiemannUp s M a x σ ρ μ ν

private lemma kerrFullInverse_mul_coframe (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) (μ i : Fin 4) :
    ∑ σ, kerrFullInverse s M a x μ σ * kerrCoframe s M a x i σ =
      kerrDualFrame s M a x μ (kerrEtaSwap i) := by
  have h1 : kerrFullInverse s M a x * (kerrCoframe s M a x)ᵀ =
      kerrDualFrame s M a x * kerrEta := by
    unfold kerrFullInverse
    have ht : (kerrDualFrame s M a x)ᵀ * (kerrCoframe s M a x)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, kerrCoframe_mul_dualFrame s M a x hs hS hsn, Matrix.transpose_one]
    calc
      kerrDualFrame s M a x * kerrEta * (kerrDualFrame s M a x)ᵀ * (kerrCoframe s M a x)ᵀ
        = kerrDualFrame s M a x * kerrEta * ((kerrDualFrame s M a x)ᵀ * (kerrCoframe s M a x)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = kerrDualFrame s M a x * kerrEta := by rw [ht, Matrix.mul_one]
  have h := congrFun (congrFun h1 μ) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
  rw [h]
  fin_cases i <;> simp [kerrEta, kerrEtaSwap, Fin.sum_univ_four]

private lemma coordRiemannUp_eq_frame (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) (σ ρ μ ν : Fin 4) :
    coordRiemannUp s M a x σ ρ μ ν =
      ∑ i, ∑ j, ∑ c, ∑ d,
        kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) (kerrEtaSwap i) (kerrEtaSwap j)
          (kerrEtaSwap c) (kerrEtaSwap d) *
        kerrDualFrame s M a x σ i * kerrDualFrame s M a x ρ j *
        kerrDualFrame s M a x μ c * kerrDualFrame s M a x ν d := by
  unfold coordRiemannUp
  simp_rw [coordRiemannLow_eq_frameRiemann s M a x hs hS hsn]
  have hcol : ∀ α k : Fin 4,
      ∑ α', kerrFullInverse s M a x α α' * kerrCoframe s M a x k α' =
        kerrDualFrame s M a x α (kerrEtaSwap k) :=
    fun α k => kerrFullInverse_mul_coframe s M a x hs hS hsn α k
  -- Pull the 4 frame sums outside the 4 coordinate sums
  have hfactor : ∀ i j c d : Fin 4,
      (∑ σ', ∑ ρ', ∑ μ', ∑ ν',
        kerrFullInverse s M a x σ σ' * kerrFullInverse s M a x ρ ρ' *
        kerrFullInverse s M a x μ μ' * kerrFullInverse s M a x ν ν' *
        (kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j c d *
          kerrCoframe s M a x i σ' * kerrCoframe s M a x j ρ' *
          kerrCoframe s M a x c μ' * kerrCoframe s M a x d ν')) =
      kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j c d *
        kerrDualFrame s M a x σ (kerrEtaSwap i) * kerrDualFrame s M a x ρ (kerrEtaSwap j) *
        kerrDualFrame s M a x μ (kerrEtaSwap c) * kerrDualFrame s M a x ν (kerrEtaSwap d) := by
    intro i j c d
    rw [← hcol σ i, ← hcol ρ j, ← hcol μ c, ← hcol ν d]
    have h4 : ∀ (R : ℝ) (f1 f2 f3 f4 : Fin 4 → ℝ),
        (∑ σ', ∑ ρ', ∑ μ', ∑ ν', R * f1 σ' * f2 ρ' * f3 μ' * f4 ν') =
        R * (∑ σ', f1 σ') * (∑ ρ', f2 ρ') * (∑ μ', f3 μ') * (∑ ν', f4 ν') := by
      intro R f1 f2 f3 f4
      simp_rw [← Finset.mul_sum]
      simp_rw [← Finset.sum_mul]
      simp_rw [← Finset.mul_sum]
      simp_rw [← Finset.sum_mul]
      simp_rw [← Finset.mul_sum]
      simp_rw [← Finset.sum_mul]
      rw [← Finset.mul_sum]
    rw [← h4]
    apply Finset.sum_congr rfl; intro σ' _
    apply Finset.sum_congr rfl; intro ρ' _
    apply Finset.sum_congr rfl; intro μ' _
    apply Finset.sum_congr rfl; intro ν' _
    ring
  have hswap4 : ∀ F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∑ σ', ∑ ρ', ∑ μ', ∑ ν', ∑ i, ∑ j, ∑ c, ∑ d, F σ' ρ' μ' ν' i j c d) =
      ∑ i, ∑ j, ∑ c, ∑ d, ∑ σ', ∑ ρ', ∑ μ', ∑ ν', F σ' ρ' μ' ν' i j c d := by
    intro F
    -- Swap each outer coordinate index past the 4 frame indices
    have h1 : ∀ G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
        (∑ u, ∑ i, ∑ j, ∑ c, ∑ d, G u i j c d) = ∑ i, ∑ j, ∑ c, ∑ d, ∑ u, G u i j c d := by
      intro G
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      exact Finset.sum_comm
    calc
      ∑ σ', ∑ ρ', ∑ μ', ∑ ν', ∑ i, ∑ j, ∑ c, ∑ d, F σ' ρ' μ' ν' i j c d
        = ∑ σ', ∑ ρ', ∑ μ', ∑ i, ∑ j, ∑ c, ∑ d, ∑ ν', F σ' ρ' μ' ν' i j c d :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => h1 _
      _ = ∑ σ', ∑ ρ', ∑ i, ∑ j, ∑ c, ∑ d, ∑ μ', ∑ ν', F σ' ρ' μ' ν' i j c d :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => h1 _
      _ = ∑ σ', ∑ i, ∑ j, ∑ c, ∑ d, ∑ ρ', ∑ μ', ∑ ν', F σ' ρ' μ' ν' i j c d :=
          Finset.sum_congr rfl fun _ _ => h1 _
      _ = ∑ i, ∑ j, ∑ c, ∑ d, ∑ σ', ∑ ρ', ∑ μ', ∑ ν', F σ' ρ' μ' ν' i j c d := h1 _
  have hdist : ∀ σ' ρ' μ' ν' : Fin 4,
      kerrFullInverse s M a x σ σ' * kerrFullInverse s M a x ρ ρ' *
      kerrFullInverse s M a x μ μ' * kerrFullInverse s M a x ν ν' *
      (∑ i, ∑ j, ∑ c, ∑ d, kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j c d *
        kerrCoframe s M a x i σ' * kerrCoframe s M a x j ρ' *
        kerrCoframe s M a x c μ' * kerrCoframe s M a x d ν') =
      ∑ i, ∑ j, ∑ c, ∑ d,
        kerrFullInverse s M a x σ σ' * kerrFullInverse s M a x ρ ρ' *
        kerrFullInverse s M a x μ μ' * kerrFullInverse s M a x ν ν' *
        (kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j c d *
          kerrCoframe s M a x i σ' * kerrCoframe s M a x j ρ' *
          kerrCoframe s M a x c μ' * kerrCoframe s M a x d ν') := by
    intro _ _ _ _; simp only [Finset.mul_sum]
  simp_rw [hdist]
  rw [hswap4]
  simp_rw [hfactor]
  -- Reindex each of i, j, c, d by involution kerrEtaSwap
  have hinv : ∀ f : Fin 4 → ℝ, ∑ u, f (kerrEtaSwap u) = ∑ u, f u := by
    intro f; simp only [Fin.sum_univ_four, kerrEtaSwap]; ring
  have hinv2 : ∀ u : Fin 4, kerrEtaSwap (kerrEtaSwap u) = u := by
    intro u; fin_cases u <;> rfl
  calc
    ∑ i, ∑ j, ∑ c, ∑ d,
        kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j c d *
        kerrDualFrame s M a x σ (kerrEtaSwap i) * kerrDualFrame s M a x ρ (kerrEtaSwap j) *
        kerrDualFrame s M a x μ (kerrEtaSwap c) * kerrDualFrame s M a x ν (kerrEtaSwap d)
      = ∑ i, ∑ j, ∑ c, ∑ d,
          kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) (kerrEtaSwap (kerrEtaSwap i))
            (kerrEtaSwap (kerrEtaSwap j)) (kerrEtaSwap (kerrEtaSwap c))
            (kerrEtaSwap (kerrEtaSwap d)) *
          kerrDualFrame s M a x σ (kerrEtaSwap i) * kerrDualFrame s M a x ρ (kerrEtaSwap j) *
          kerrDualFrame s M a x μ (kerrEtaSwap c) * kerrDualFrame s M a x ν (kerrEtaSwap d) := by
        simp_rw [hinv2]
    _ = _ := by
        rw [hinv (fun i => ∑ j, ∑ c, ∑ d,
          kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) (kerrEtaSwap i) (kerrEtaSwap (kerrEtaSwap j))
            (kerrEtaSwap (kerrEtaSwap c)) (kerrEtaSwap (kerrEtaSwap d)) *
          kerrDualFrame s M a x σ i * kerrDualFrame s M a x ρ (kerrEtaSwap j) *
          kerrDualFrame s M a x μ (kerrEtaSwap c) * kerrDualFrame s M a x ν (kerrEtaSwap d))]
        apply Finset.sum_congr rfl; intro i _
        rw [hinv (fun j => ∑ c, ∑ d,
          kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) (kerrEtaSwap i) (kerrEtaSwap j)
            (kerrEtaSwap (kerrEtaSwap c)) (kerrEtaSwap (kerrEtaSwap d)) *
          kerrDualFrame s M a x σ i * kerrDualFrame s M a x ρ j *
          kerrDualFrame s M a x μ (kerrEtaSwap c) * kerrDualFrame s M a x ν (kerrEtaSwap d))]
        apply Finset.sum_congr rfl; intro j _
        rw [hinv (fun c => ∑ d,
          kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) (kerrEtaSwap i) (kerrEtaSwap j)
            (kerrEtaSwap c) (kerrEtaSwap (kerrEtaSwap d)) *
          kerrDualFrame s M a x σ i * kerrDualFrame s M a x ρ j *
          kerrDualFrame s M a x μ c * kerrDualFrame s M a x ν (kerrEtaSwap d))]
        apply Finset.sum_congr rfl; intro c _
        exact hinv (fun d =>
          kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) (kerrEtaSwap i) (kerrEtaSwap j)
            (kerrEtaSwap c) (kerrEtaSwap d) *
          kerrDualFrame s M a x σ i * kerrDualFrame s M a x ρ j *
          kerrDualFrame s M a x μ c * kerrDualFrame s M a x ν d)

private lemma coordRiemannMix_eq_frame (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) (σ ρ α β : Fin 4) :
    coordRiemannMix s M a x σ ρ α β =
      ∑ i, ∑ j, ∑ c, ∑ d,
        kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j (kerrEtaSwap c) (kerrEtaSwap d) *
        kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
        kerrDualFrame s M a x α c * kerrDualFrame s M a x β d := by
  unfold coordRiemannMix
  simp_rw [coordRiemannLow_eq_frameRiemann s M a x hs hS hsn]
  have hcol := fun u k => kerrFullInverse_mul_coframe s M a x hs hS hsn u k
  have hdist : ∀ α' β' : Fin 4,
      kerrFullInverse s M a x α α' * kerrFullInverse s M a x β β' *
      (∑ i, ∑ j, ∑ c, ∑ d, kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j c d *
        kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
        kerrCoframe s M a x c α' * kerrCoframe s M a x d β') =
      ∑ i, ∑ j, ∑ c, ∑ d,
        kerrFullInverse s M a x α α' * kerrFullInverse s M a x β β' *
        (kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j c d *
          kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
          kerrCoframe s M a x c α' * kerrCoframe s M a x d β') := by
    intro _ _; simp only [Finset.mul_sum]
  simp_rw [hdist]
  have h1 : ∀ G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∑ u, ∑ i, ∑ j, ∑ c, ∑ d, G u i j c d) = ∑ i, ∑ j, ∑ c, ∑ d, ∑ u, G u i j c d := by
    intro G
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    exact Finset.sum_comm
  calc
    ∑ α', ∑ β', ∑ i, ∑ j, ∑ c, ∑ d,
        kerrFullInverse s M a x α α' * kerrFullInverse s M a x β β' *
        (kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j c d *
          kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
          kerrCoframe s M a x c α' * kerrCoframe s M a x d β')
      = ∑ α', ∑ i, ∑ j, ∑ c, ∑ d, ∑ β',
          kerrFullInverse s M a x α α' * kerrFullInverse s M a x β β' *
          (kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j c d *
            kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
            kerrCoframe s M a x c α' * kerrCoframe s M a x d β') :=
        Finset.sum_congr rfl fun _ _ => h1 _
    _ = ∑ i, ∑ j, ∑ c, ∑ d, ∑ α', ∑ β',
          kerrFullInverse s M a x α α' * kerrFullInverse s M a x β β' *
          (kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j c d *
            kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
            kerrCoframe s M a x c α' * kerrCoframe s M a x d β') := h1 _
    _ = ∑ i, ∑ j, ∑ c, ∑ d,
          kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j c d *
          kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
          kerrDualFrame s M a x α (kerrEtaSwap c) * kerrDualFrame s M a x β (kerrEtaSwap d) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro d _
        rw [← hcol α c, ← hcol β d]
        have h2 : ∀ (R : ℝ) (f1 f2 : Fin 4 → ℝ),
            (∑ α', ∑ β', R * f1 α' * f2 β') = R * (∑ α', f1 α') * (∑ β', f2 β') := by
          intro R f1 f2
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [← h2]
        apply Finset.sum_congr rfl; intro α' _
        apply Finset.sum_congr rfl; intro β' _
        ring
    _ = _ := by
        have hinv : ∀ f : Fin 4 → ℝ, ∑ u, f (kerrEtaSwap u) = ∑ u, f u := by
          intro f; simp only [Fin.sum_univ_four, kerrEtaSwap]; ring
        have hinv2 : ∀ u : Fin 4, kerrEtaSwap (kerrEtaSwap u) = u := by
          intro u; fin_cases u <;> rfl
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        calc
          ∑ c, ∑ d, kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j c d *
              kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
              kerrDualFrame s M a x α (kerrEtaSwap c) * kerrDualFrame s M a x β (kerrEtaSwap d)
            = ∑ c, ∑ d, kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j
                (kerrEtaSwap (kerrEtaSwap c)) (kerrEtaSwap (kerrEtaSwap d)) *
                kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
                kerrDualFrame s M a x α (kerrEtaSwap c) * kerrDualFrame s M a x β (kerrEtaSwap d) := by
              simp_rw [hinv2]
          _ = _ := by
              rw [hinv (fun c => ∑ d,
                kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j
                  (kerrEtaSwap c) (kerrEtaSwap (kerrEtaSwap d)) *
                  kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
                  kerrDualFrame s M a x α c * kerrDualFrame s M a x β (kerrEtaSwap d))]
              apply Finset.sum_congr rfl; intro c _
              exact hinv (fun d =>
                kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j
                  (kerrEtaSwap c) (kerrEtaSwap d) *
                  kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
                  kerrDualFrame s M a x α c * kerrDualFrame s M a x β d)

/-- **Exact 4D Coordinate Vacuum Einstein Equation (Ricci-Flatness):**
`R_{ρ ν} = ∑ λ, R^λ_{ρ λ ν} = 0` for ALL regular nonpolar Kerr points (`Σ > 0, sin θ ≠ 0, s² = 1`). -/
theorem coordRicci_eq_zero (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) (ρ ν : Fin 4) :
    coordRicci s M a x ρ ν = 0 := by
  unfold coordRicci
  simp_rw [coordRiemann_eq_cartanCurv s M a x hs hS hsn _ ρ _ ν]
  have hcurv : ∀ i j μ : Fin 4,
      cartanCurv s M a x i j μ ν =
        ∑ c, ∑ d, kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) (kerrEtaSwap i) j c d *
          kerrCoframe s M a x c μ * kerrCoframe s M a x d ν := by
    intro i j μ
    have h := cartanCurv_eq_frameRiemann s M a x hs hS (kerrEtaSwap i) j μ ν
    have hl : ∑ e, kerrEta (kerrEtaSwap i) e * cartanCurv s M a x e j μ ν =
        cartanCurv s M a x i j μ ν := by
      fin_cases i <;> simp [kerrEta, kerrEtaSwap, Fin.sum_univ_four]
    rwa [hl] at h
  simp_rw [hcurv]
  have hdelta : ∀ c i : Fin 4,
      ∑ lam, kerrCoframe s M a x c lam * kerrDualFrame s M a x lam i = if c = i then 1 else 0 := by
    intro c i
    have h := congrFun (congrFun (kerrCoframe_mul_dualFrame s M a x hs hS hsn) c) i
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hdist : ∀ lam : Fin 4,
      (∑ i, ∑ j, kerrDualFrame s M a x lam i * kerrCoframe s M a x j ρ *
        ∑ c, ∑ d, kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) (kerrEtaSwap i) j c d *
          kerrCoframe s M a x c lam * kerrCoframe s M a x d ν) =
      ∑ i, ∑ j, ∑ c, ∑ d, (kerrCoframe s M a x c lam * kerrDualFrame s M a x lam i) *
        (kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) (kerrEtaSwap i) j c d *
          kerrCoframe s M a x j ρ * kerrCoframe s M a x d ν) := by
    intro lam
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    ring
  simp_rw [hdist]
  have hswap : ∀ G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∑ lam, ∑ i, ∑ j, ∑ c, ∑ d, G lam i j c d) =
      ∑ i, ∑ j, ∑ c, ∑ d, ∑ lam, G lam i j c d := by
    intro G
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    exact Finset.sum_comm
  rw [hswap]
  have hcoll : ∀ i j c d : Fin 4,
      (∑ lam, (kerrCoframe s M a x c lam * kerrDualFrame s M a x lam i) *
        (kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) (kerrEtaSwap i) j c d *
          kerrCoframe s M a x j ρ * kerrCoframe s M a x d ν)) =
      (if c = i then 1 else 0) *
        (kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) (kerrEtaSwap i) j c d *
          kerrCoframe s M a x j ρ * kerrCoframe s M a x d ν) := by
    intro i j c d
    rw [← Finset.sum_mul, hdelta c i]
  simp_rw [hcoll, ite_mul, one_mul, zero_mul]
  have hcolc : ∀ i j : Fin 4,
      (∑ c, ∑ d, if c = i then
          kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) (kerrEtaSwap i) j c d *
            kerrCoframe s M a x j ρ * kerrCoframe s M a x d ν
        else 0) =
      ∑ d, kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) (kerrEtaSwap i) j i d *
        kerrCoframe s M a x j ρ * kerrCoframe s M a x d ν := by
    intro i j
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp_rw [hcolc]
  -- Swap sums to isolate ∑ i, R_{(η i) j i d} = frameRicci j d = 0
  calc
    ∑ i, ∑ j, ∑ d, kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) (kerrEtaSwap i) j i d *
        kerrCoframe s M a x j ρ * kerrCoframe s M a x d ν
      = ∑ j, ∑ d, (∑ i, kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) (kerrEtaSwap i) j i d) *
          kerrCoframe s M a x j ρ * kerrCoframe s M a x d ν := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro d _
        simp_rw [Finset.sum_mul]
    _ = 0 := by
        apply Finset.sum_eq_zero; intro j _
        apply Finset.sum_eq_zero; intro d _
        have hric : ∑ i, kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) (kerrEtaSwap i) j i d =
            frameRicci s M a (x 1) (Real.cos (x 2)) j d := by
          unfold frameRicci
          have h2 : ∀ k : Fin 4,
              ∑ i, kerrEta i k * kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j k d =
              kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) (kerrEtaSwap k) j k d := by
            intro k; fin_cases k <;> simp [kerrEta, kerrEtaSwap, Fin.sum_univ_four]
          rw [Finset.sum_comm]
          simp_rw [h2]
        rw [hric, frameRicci_eq_zero]
        ring

/-- **Exact Off-Equator 4D Coordinate Kretschmann Contraction = `GlobalCausalBridges.kerrKretschmannCoord`:**
For ALL regular nonpolar points `x = (v, r, θ, φ)` with `Σ(x) > 0`, `sin θ ≠ 0`, `s² = 1`
(covering arbitrary signed `r ∈ ℝ`, arbitrary `Δ ∈ ℝ` across horizons/interior/exterior, and all
nonpolar latitudes `cos θ ∈ (-1, 1)`), the exact 4D coordinate contraction `R_{σρμν} R^{σρμν}` of
`fullMetric s M a` equals `kerrKretschmannCoord M a (x 1) (Real.cos (x 2))`. -/
theorem coordKretschmann_eq_kerrKretschmannCoord (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) :
    coordKretschmann s M a x = kerrKretschmannCoord M a (x 1) (Real.cos (x 2)) := by
  rw [← frameKretschmann_eq_kerrKretschmannCoord s M a (x 1) (Real.cos (x 2)) hs hS]
  unfold coordKretschmann frameKretschmann
  simp_rw [coordRiemannLow_eq_frameRiemann s M a x hs hS hsn,
    coordRiemannUp_eq_frame s M a x hs hS hsn]
  have hdelta : ∀ i i' : Fin 4,
      ∑ σ, kerrCoframe s M a x i σ * kerrDualFrame s M a x σ i' = if i = i' then 1 else 0 := by
    intro i i'
    have h := congrFun (congrFun (kerrCoframe_mul_dualFrame s M a x hs hS hsn) i) i'
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  -- Collapse one coordinate index at a time using bilinearity
  have hstep : ∀ (A B : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∑ σ, ∑ ρ, ∑ μ, ∑ ν,
        (∑ i, ∑ j, ∑ c, ∑ d, A i j c d * kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
          kerrCoframe s M a x c μ * kerrCoframe s M a x d ν) *
        (∑ i', ∑ j', ∑ c', ∑ d', B i' j' c' d' * kerrDualFrame s M a x σ i' *
          kerrDualFrame s M a x ρ j' * kerrDualFrame s M a x μ c' * kerrDualFrame s M a x ν d')) =
      ∑ i, ∑ j, ∑ c, ∑ d, A i j c d * B i j c d := by
    intro A B
    -- 1D contraction lemma: ∑ σ, (∑ i, f i * θ i σ) * (∑ i', g i' * E σ i') = ∑ i, f i * g i
    have h1d : ∀ (f g : Fin 4 → ℝ),
        (∑ σ, (∑ i, f i * kerrCoframe s M a x i σ) * (∑ i', g i' * kerrDualFrame s M a x σ i')) =
        ∑ i, f i * g i := by
      intro f g
      have hsub : ∀ σ : Fin 4,
          (∑ i, f i * kerrCoframe s M a x i σ) * (∑ i', g i' * kerrDualFrame s M a x σ i') =
          ∑ i, ∑ i', (kerrCoframe s M a x i σ * kerrDualFrame s M a x σ i') * (f i * g i') := by
        intro σ
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro i' _
        ring
      simp_rw [hsub]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      have h2 : ∀ i' : Fin 4,
          (∑ σ, (kerrCoframe s M a x i σ * kerrDualFrame s M a x σ i') * (f i * g i')) =
          (if i = i' then 1 else 0) * (f i * g i') := by
        intro i'; rw [← Finset.sum_mul, hdelta i i']
      simp_rw [h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    -- Rewrite inner sums so each coordinate sum factors out cleanly
    have hA : ∀ σ ρ μ ν : Fin 4,
        (∑ i, ∑ j, ∑ c, ∑ d, A i j c d * kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
          kerrCoframe s M a x c μ * kerrCoframe s M a x d ν) =
        ∑ i, (∑ j, (∑ c, (∑ d, A i j c d * kerrCoframe s M a x d ν) *
          kerrCoframe s M a x c μ) * kerrCoframe s M a x j ρ) * kerrCoframe s M a x i σ := by
      intro σ ρ μ ν
      apply Finset.sum_congr rfl; intro i _
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _
      ring
    have hB : ∀ σ ρ μ ν : Fin 4,
        (∑ i', ∑ j', ∑ c', ∑ d', B i' j' c' d' * kerrDualFrame s M a x σ i' *
          kerrDualFrame s M a x ρ j' * kerrDualFrame s M a x μ c' * kerrDualFrame s M a x ν d') =
        ∑ i', (∑ j', (∑ c', (∑ d', B i' j' c' d' * kerrDualFrame s M a x ν d') *
          kerrDualFrame s M a x μ c') * kerrDualFrame s M a x ρ j') * kerrDualFrame s M a x σ i' := by
      intro σ ρ μ ν
      apply Finset.sum_congr rfl; intro i' _
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j' _
      apply Finset.sum_congr rfl; intro c' _
      apply Finset.sum_congr rfl; intro d' _
      ring
    simp_rw [hA, hB]
    -- Contract σ first (keeping outer order σ, ρ, μ, ν clean by contracting ν, μ, ρ, σ or moving innermost)
    -- Wait: notice hA/hB have i outermost and d innermost; apply h1d to σ, then ρ, then μ, then ν!
    have hpull : ∀ (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ b, ∑ c, ∑ d, ∑ a, F a b c d := by
      intro F
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      exact Finset.sum_comm
    have hpull3 : ∀ (F : Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ a, ∑ b, ∑ c, F a b c) = ∑ b, ∑ c, ∑ a, F a b c := by
      intro F
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      exact Finset.sum_comm
    calc
      ∑ σ, ∑ ρ, ∑ μ, ∑ ν,
          (∑ i, (∑ j, (∑ c, (∑ d, A i j c d * kerrCoframe s M a x d ν) *
            kerrCoframe s M a x c μ) * kerrCoframe s M a x j ρ) * kerrCoframe s M a x i σ) *
          (∑ i', (∑ j', (∑ c', (∑ d', B i' j' c' d' * kerrDualFrame s M a x ν d') *
            kerrDualFrame s M a x μ c') * kerrDualFrame s M a x ρ j') * kerrDualFrame s M a x σ i')
        = ∑ ρ, ∑ μ, ∑ ν, ∑ σ,
            (∑ i, (∑ j, (∑ c, (∑ d, A i j c d * kerrCoframe s M a x d ν) *
              kerrCoframe s M a x c μ) * kerrCoframe s M a x j ρ) * kerrCoframe s M a x i σ) *
            (∑ i', (∑ j', (∑ c', (∑ d', B i' j' c' d' * kerrDualFrame s M a x ν d') *
              kerrDualFrame s M a x μ c') * kerrDualFrame s M a x ρ j') * kerrDualFrame s M a x σ i') :=
          hpull _
      _ = ∑ ρ, ∑ μ, ∑ ν, ∑ i,
            (∑ j, (∑ c, (∑ d, A i j c d * kerrCoframe s M a x d ν) *
              kerrCoframe s M a x c μ) * kerrCoframe s M a x j ρ) *
            (∑ j', (∑ c', (∑ d', B i j' c' d' * kerrDualFrame s M a x ν d') *
              kerrDualFrame s M a x μ c') * kerrDualFrame s M a x ρ j') := by
          apply Finset.sum_congr rfl; intro ρ _
          apply Finset.sum_congr rfl; intro μ _
          apply Finset.sum_congr rfl; intro ν _
          exact h1d _ _
      _ = ∑ μ, ∑ ν, ∑ i, ∑ ρ,
            (∑ j, (∑ c, (∑ d, A i j c d * kerrCoframe s M a x d ν) *
              kerrCoframe s M a x c μ) * kerrCoframe s M a x j ρ) *
            (∑ j', (∑ c', (∑ d', B i j' c' d' * kerrDualFrame s M a x ν d') *
              kerrDualFrame s M a x μ c') * kerrDualFrame s M a x ρ j') := hpull _
      _ = ∑ μ, ∑ ν, ∑ i, ∑ j,
            (∑ c, (∑ d, A i j c d * kerrCoframe s M a x d ν) * kerrCoframe s M a x c μ) *
            (∑ c', (∑ d', B i j c' d' * kerrDualFrame s M a x ν d') * kerrDualFrame s M a x μ c') := by
          apply Finset.sum_congr rfl; intro μ _
          apply Finset.sum_congr rfl; intro ν _
          apply Finset.sum_congr rfl; intro i _
          exact h1d _ _
      _ = ∑ ν, ∑ i, ∑ j, ∑ μ,
            (∑ c, (∑ d, A i j c d * kerrCoframe s M a x d ν) * kerrCoframe s M a x c μ) *
            (∑ c', (∑ d', B i j c' d' * kerrDualFrame s M a x ν d') * kerrDualFrame s M a x μ c') := hpull _
      _ = ∑ ν, ∑ i, ∑ j, ∑ c,
            (∑ d, A i j c d * kerrCoframe s M a x d ν) *
            (∑ d', B i j c d' * kerrDualFrame s M a x ν d') := by
          apply Finset.sum_congr rfl; intro ν _
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          exact h1d _ _
      _ = ∑ i, ∑ j, ∑ c, ∑ ν,
            (∑ d, A i j c d * kerrCoframe s M a x d ν) *
            (∑ d', B i j c d' * kerrDualFrame s M a x ν d') := hpull _
      _ = ∑ i, ∑ j, ∑ c, ∑ d, A i j c d * B i j c d := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro c _
          exact h1d _ _
  exact hstep
    (fun i j c d => kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j c d)
    (fun i j c d => kerrFrameRiemann s M a (x 1) (Real.cos (x 2))
      (kerrEtaSwap i) (kerrEtaSwap j) (kerrEtaSwap c) (kerrEtaSwap d))

/-- **Exact Off-Equator 4D Coordinate Dual Kretschmann Contraction = `GlobalCausalBridges.kerrDualKretschmannCoord`:**
For ALL regular nonpolar points `x = (v, r, θ, φ)` with `Σ(x) > 0`, `sin θ ≠ 0`, `s² = 1`,
the exact 4D coordinate dual contraction `(1/2) ε_{μναβ} R_{σρ}^{αβ} R^{σρμν}` of `fullMetric s M a`
equals `GlobalCausalBridges.kerrDualKretschmannCoord M a (x 1) (Real.cos (x 2))`. -/
theorem coordDualKretschmann_eq_kerrDualKretschmannCoord (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) :
    coordDualKretschmann s M a x = kerrDualKretschmannCoord M a (x 1) (Real.cos (x 2)) := by
  rw [← frameDualKretschmann_eq_kerrDualKretschmannCoord s M a (x 1) (Real.cos (x 2)) hs hS]
  unfold coordDualKretschmann frameDualKretschmann
  congr 1
  simp_rw [coordRiemannMix_eq_frame s M a x hs hS hsn, coordRiemannUp_eq_frame s M a x hs hS hsn]
  have hdelta : ∀ i i' : Fin 4,
      ∑ σ, kerrCoframe s M a x i σ * kerrDualFrame s M a x σ i' = if i = i' then 1 else 0 := by
    intro i i'
    have h := congrFun (congrFun (kerrCoframe_mul_dualFrame s M a x hs hS hsn) i) i'
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have h1d : ∀ (f g : Fin 4 → ℝ),
      (∑ σ, (∑ i, f i * kerrCoframe s M a x i σ) * (∑ i', g i' * kerrDualFrame s M a x σ i')) =
      ∑ i, f i * g i := by
    intro f g
    have hsub : ∀ σ : Fin 4,
        (∑ i, f i * kerrCoframe s M a x i σ) * (∑ i', g i' * kerrDualFrame s M a x σ i') =
        ∑ i, ∑ i', (kerrCoframe s M a x i σ * kerrDualFrame s M a x σ i') * (f i * g i') := by
      intro σ
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro i' _
      ring
    simp_rw [hsub]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    have h2 : ∀ i' : Fin 4,
        (∑ σ, (kerrCoframe s M a x i σ * kerrDualFrame s M a x σ i') * (f i * g i')) =
        (if i = i' then 1 else 0) * (f i * g i') := by
      intro i'; rw [← Finset.sum_mul, hdelta i i']
    simp_rw [h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let A : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun i j e f =>
    kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) i j (kerrEtaSwap e) (kerrEtaSwap f)
  let B : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun i j k l =>
    kerrFrameRiemann s M a (x 1) (Real.cos (x 2)) (kerrEtaSwap i) (kerrEtaSwap j)
      (kerrEtaSwap k) (kerrEtaSwap l)
  -- First contract σ and ρ for fixed (μ, ν, α, β)
  have hσρ : ∀ μ ν α β : Fin 4,
      (∑ σ, ∑ ρ,
        (∑ i, ∑ j, ∑ e, ∑ f, A i j e f * kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
          kerrDualFrame s M a x α e * kerrDualFrame s M a x β f) *
        (∑ i', ∑ j', ∑ k, ∑ l, B i' j' k l * kerrDualFrame s M a x σ i' *
          kerrDualFrame s M a x ρ j' * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l)) =
      ∑ i, ∑ j,
        (∑ e, ∑ f, A i j e f * kerrDualFrame s M a x α e * kerrDualFrame s M a x β f) *
        (∑ k, ∑ l, B i j k l * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l) := by
    intro μ ν α β
    have hL : ∀ σ ρ : Fin 4,
        (∑ i, ∑ j, ∑ e, ∑ f, A i j e f * kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
          kerrDualFrame s M a x α e * kerrDualFrame s M a x β f) =
        ∑ i, (∑ j, (∑ e, ∑ f, A i j e f * kerrDualFrame s M a x α e * kerrDualFrame s M a x β f) *
          kerrCoframe s M a x j ρ) * kerrCoframe s M a x i σ := by
      intro σ ρ
      apply Finset.sum_congr rfl; intro i _
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro e _
      apply Finset.sum_congr rfl; intro f _
      ring
    have hR : ∀ σ ρ : Fin 4,
        (∑ i', ∑ j', ∑ k, ∑ l, B i' j' k l * kerrDualFrame s M a x σ i' *
          kerrDualFrame s M a x ρ j' * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l) =
        ∑ i', (∑ j', (∑ k, ∑ l, B i' j' k l * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l) *
          kerrDualFrame s M a x ρ j') * kerrDualFrame s M a x σ i' := by
      intro σ ρ
      apply Finset.sum_congr rfl; intro i' _
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j' _
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro l _
      ring
    simp_rw [hL, hR]
    calc
      ∑ σ, ∑ ρ,
          (∑ i, (∑ j, (∑ e, ∑ f, A i j e f * kerrDualFrame s M a x α e * kerrDualFrame s M a x β f) *
            kerrCoframe s M a x j ρ) * kerrCoframe s M a x i σ) *
          (∑ i', (∑ j', (∑ k, ∑ l, B i' j' k l * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l) *
            kerrDualFrame s M a x ρ j') * kerrDualFrame s M a x σ i')
        = ∑ ρ, ∑ σ,
            (∑ i, (∑ j, (∑ e, ∑ f, A i j e f * kerrDualFrame s M a x α e * kerrDualFrame s M a x β f) *
              kerrCoframe s M a x j ρ) * kerrCoframe s M a x i σ) *
            (∑ i', (∑ j', (∑ k, ∑ l, B i' j' k l * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l) *
              kerrDualFrame s M a x ρ j') * kerrDualFrame s M a x σ i') := Finset.sum_comm
      _ = ∑ ρ, ∑ i,
            (∑ j, (∑ e, ∑ f, A i j e f * kerrDualFrame s M a x α e * kerrDualFrame s M a x β f) *
              kerrCoframe s M a x j ρ) *
            (∑ j', (∑ k, ∑ l, B i j' k l * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l) *
              kerrDualFrame s M a x ρ j') := by
          apply Finset.sum_congr rfl; intro ρ _; exact h1d _ _
      _ = ∑ i, ∑ ρ,
            (∑ j, (∑ e, ∑ f, A i j e f * kerrDualFrame s M a x α e * kerrDualFrame s M a x β f) *
              kerrCoframe s M a x j ρ) *
            (∑ j', (∑ k, ∑ l, B i j' k l * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l) *
              kerrDualFrame s M a x ρ j') := Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro i _; exact h1d _ _
  -- Move σ, ρ inside μ, ν, α, β and apply hσρ, then sum μ, ν, α, β via sum_leviCivita4_mul_matrix!
  have hmove2 : ∀ (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∑ σ, ∑ ρ, ∑ μ, ∑ ν, ∑ α, ∑ β, F σ ρ μ ν α β) =
      ∑ μ, ∑ ν, ∑ α, ∑ β, ∑ σ, ∑ ρ, F σ ρ μ ν α β := by
    intro F
    have h1 : ∀ (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ u, ∑ μ, ∑ ν, ∑ α, ∑ β, G u μ ν α β) = ∑ μ, ∑ ν, ∑ α, ∑ β, ∑ u, G u μ ν α β := by
      intro G
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro μ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ν _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro α _
      exact Finset.sum_comm
    calc
      ∑ σ, ∑ ρ, ∑ μ, ∑ ν, ∑ α, ∑ β, F σ ρ μ ν α β
        = ∑ σ, ∑ μ, ∑ ν, ∑ α, ∑ β, ∑ ρ, F σ ρ μ ν α β :=
          Finset.sum_congr rfl fun _ _ => h1 _
      _ = ∑ μ, ∑ ν, ∑ α, ∑ β, ∑ σ, ∑ ρ, F σ ρ μ ν α β := h1 _
  rw [hmove2]
  have hfac' : ∀ μ ν α β : Fin 4,
      (∑ σ, ∑ ρ, (kerrSigmaVal a x * Real.sin (x 2) * leviCivita4 μ ν α β) *
        (∑ i, ∑ j, ∑ e, ∑ f, A i j e f * kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
          kerrDualFrame s M a x α e * kerrDualFrame s M a x β f) *
        (∑ i', ∑ j', ∑ k, ∑ l, B i' j' k l * kerrDualFrame s M a x σ i' *
          kerrDualFrame s M a x ρ j' * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l)) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ e, ∑ f,
        ((kerrSigmaVal a x * Real.sin (x 2)) *
          (leviCivita4 μ ν α β * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l *
            kerrDualFrame s M a x α e * kerrDualFrame s M a x β f)) *
        (A i j e f * B i j k l) := by
    intro μ ν α β
    have hpullc : (∑ σ, ∑ ρ, (kerrSigmaVal a x * Real.sin (x 2) * leviCivita4 μ ν α β) *
        (∑ i, ∑ j, ∑ e, ∑ f, A i j e f * kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
          kerrDualFrame s M a x α e * kerrDualFrame s M a x β f) *
        (∑ i', ∑ j', ∑ k, ∑ l, B i' j' k l * kerrDualFrame s M a x σ i' *
          kerrDualFrame s M a x ρ j' * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l)) =
        (kerrSigmaVal a x * Real.sin (x 2) * leviCivita4 μ ν α β) *
        (∑ σ, ∑ ρ,
          (∑ i, ∑ j, ∑ e, ∑ f, A i j e f * kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
            kerrDualFrame s M a x α e * kerrDualFrame s M a x β f) *
          (∑ i', ∑ j', ∑ k, ∑ l, B i' j' k l * kerrDualFrame s M a x σ i' *
            kerrDualFrame s M a x ρ j' * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro σ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ρ _
      ring
    rw [hpullc, hσρ μ ν α β, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    calc
      kerrSigmaVal a x * Real.sin (x 2) * leviCivita4 μ ν α β *
          ((∑ e, ∑ f, A i j e f * kerrDualFrame s M a x α e * kerrDualFrame s M a x β f) *
           (∑ k, ∑ l, B i j k l * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l))
        = (∑ k, ∑ l, B i j k l * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l) *
          (∑ e, ∑ f, (kerrSigmaVal a x * Real.sin (x 2) * leviCivita4 μ ν α β) *
            (A i j e f * kerrDualFrame s M a x α e * kerrDualFrame s M a x β f)) := by
          simp_rw [← Finset.mul_sum]; ring
      _ = ∑ k, ∑ l, ∑ e, ∑ f,
          ((kerrSigmaVal a x * Real.sin (x 2)) *
            (leviCivita4 μ ν α β * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l *
              kerrDualFrame s M a x α e * kerrDualFrame s M a x β f)) *
          (A i j e f * B i j k l) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _
          apply Finset.sum_congr rfl; intro l _
          apply Finset.sum_congr rfl; intro e _
          apply Finset.sum_congr rfl; intro f _
          ring
  have hfac_all :
      (∑ μ, ∑ ν, ∑ α, ∑ β, ∑ σ, ∑ ρ,
        (kerrSigmaVal a x * Real.sin (x 2) * leviCivita4 μ ν α β) *
        (∑ i, ∑ j, ∑ e, ∑ f, A i j e f * kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
          kerrDualFrame s M a x α e * kerrDualFrame s M a x β f) *
        (∑ i', ∑ j', ∑ k, ∑ l, B i' j' k l * kerrDualFrame s M a x σ i' *
          kerrDualFrame s M a x ρ j' * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l)) =
      ∑ μ, ∑ ν, ∑ α, ∑ β, ∑ i, ∑ j, ∑ k, ∑ l, ∑ e, ∑ f,
        ((kerrSigmaVal a x * Real.sin (x 2)) *
          (leviCivita4 μ ν α β * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l *
            kerrDualFrame s M a x α e * kerrDualFrame s M a x β f)) *
        (A i j e f * B i j k l) :=
    Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => hfac' μ ν α β
  change (∑ μ, ∑ ν, ∑ α, ∑ β, ∑ σ, ∑ ρ,
        (kerrSigmaVal a x * Real.sin (x 2) * leviCivita4 μ ν α β) *
        (∑ i, ∑ j, ∑ e, ∑ f, A i j e f * kerrCoframe s M a x i σ * kerrCoframe s M a x j ρ *
          kerrDualFrame s M a x α e * kerrDualFrame s M a x β f) *
        (∑ i', ∑ j', ∑ k, ∑ l, B i' j' k l * kerrDualFrame s M a x σ i' *
          kerrDualFrame s M a x ρ j' * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l)) = _
  rw [hfac_all]
  -- Swap the 4 coordinate sums (μ, ν, α, β) inside the 6 frame sums (i, j, k, l, e, f)
  have h1 : ∀ (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∑ u, ∑ i, ∑ j, ∑ k, ∑ l, ∑ e, ∑ f, G u i j k l e f) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ e, ∑ f, ∑ u, G u i j k l e f := by
    intro G
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro l _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _
    exact Finset.sum_comm
  have hswap46 : ∀ (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∑ μ, ∑ ν, ∑ α, ∑ β, ∑ i, ∑ j, ∑ k, ∑ l, ∑ e, ∑ f, G μ ν α β i j k l e f) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ e, ∑ f, ∑ μ, ∑ ν, ∑ α, ∑ β, G μ ν α β i j k l e f := by
    intro G
    calc
      ∑ μ, ∑ ν, ∑ α, ∑ β, ∑ i, ∑ j, ∑ k, ∑ l, ∑ e, ∑ f, G μ ν α β i j k l e f
        = ∑ μ, ∑ ν, ∑ α, ∑ i, ∑ j, ∑ k, ∑ l, ∑ e, ∑ f, ∑ β, G μ ν α β i j k l e f :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => h1 _
      _ = ∑ μ, ∑ ν, ∑ i, ∑ j, ∑ k, ∑ l, ∑ e, ∑ f, ∑ α, ∑ β, G μ ν α β i j k l e f :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => h1 _
      _ = ∑ μ, ∑ i, ∑ j, ∑ k, ∑ l, ∑ e, ∑ f, ∑ ν, ∑ α, ∑ β, G μ ν α β i j k l e f :=
          Finset.sum_congr rfl fun _ _ => h1 _
      _ = ∑ i, ∑ j, ∑ k, ∑ l, ∑ e, ∑ f, ∑ μ, ∑ ν, ∑ α, ∑ β, G μ ν α β i j k l e f := h1 _
  rw [hswap46]
  have hdet_eq : kerrSigmaVal a x * Real.sin (x 2) * (kerrDualFrame s M a x).det = s := by
    rw [kerrDualFrame_det s M a x hs hS hsn]
    have hSne : kerrSigmaVal a x ≠ 0 := ne_of_gt hS
    field_simp [hSne, hsn]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro e _
  apply Finset.sum_congr rfl; intro f _
  calc
    ∑ μ, ∑ ν, ∑ α, ∑ β,
        (kerrSigmaVal a x * Real.sin (x 2) *
          (leviCivita4 μ ν α β * kerrDualFrame s M a x μ k * kerrDualFrame s M a x ν l *
            kerrDualFrame s M a x α e * kerrDualFrame s M a x β f)) *
        (A i j e f * B i j k l)
      = (kerrSigmaVal a x * Real.sin (x 2)) *
          (∑ μ, ∑ ν, ∑ α, ∑ β, leviCivita4 μ ν α β * kerrDualFrame s M a x μ k *
            kerrDualFrame s M a x ν l * kerrDualFrame s M a x α e * kerrDualFrame s M a x β f) *
          (A i j e f * B i j k l) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = (kerrSigmaVal a x * Real.sin (x 2) * (kerrDualFrame s M a x).det) *
          leviCivita4 k l e f * (A i j e f * B i j k l) := by
        rw [sum_leviCivita4_mul_matrix (kerrDualFrame s M a x) k l e f]; ring
    _ = (s * leviCivita4 k l e f) * A i j e f * B i j k l := by
        rw [hdet_eq]; ring

/-- **Exact Off-Equator 4D Curvature Contractions on Nonpolar EF Charts of `Attached P`:**
At every regular nonpolar EF point `z = attachedEuler P c x` of `Attached P` (`sin (x 2) ≠ 0`,
arbitrary signed `r ∈ ℝ`, arbitrary `Δ ∈ ℝ` across horizons/interior/exterior, `Σ(x) > 0`),
the exact 4D EF-coordinate Riemann contractions equal `attachedKretschmann P z` and
`attachedDualKretschmann P z` (with oriented volume form `leviCivita4`), satisfying
`K² + (*K)² = (48 M²)² / Σ⁶`. See Section 6.3 (`allCoordKretschmann_eq_attached`,
`allCoordDualKretschmann_sq_eq_attached`, `allCoord_two_invariant_identity`) for the full
all-chart intrinsic extension across both poles and all outer/inner corner bifurcation spheres. -/
theorem attachedEuler_curvature_contractions_match_global (P : C2KerrCornerAttachment.Parameters)
    (c : Chart) (x : E4) (hx : x ∈ eulerRegularSet P) (hsn : Real.sin (x 2) ≠ 0) :
    coordKretschmann (chartSign c) P.M P.a x = attachedKretschmann P (attachedEuler P c x) ∧
    coordDualKretschmann (chartSign c) P.M P.a x = attachedDualKretschmann P (attachedEuler P c x) ∧
    (coordKretschmann (chartSign c) P.M P.a x) ^ 2 +
      (coordDualKretschmann (chartSign c) P.M P.a x) ^ 2 =
      (48 * P.M ^ 2) ^ 2 / (attachedSigma P (attachedEuler P c x)) ^ 6 := by
  have hS : 0 < kerrSigmaVal P.a x := (eulerRegularSet_formula P x).mp hx
  have hrad : attachedRadius P (attachedEuler P c x) = x 1 := by
    have hp : EulerPoint x ∈ (parameter P (.ef c)).source := by rw [parameter_source]; exact hx
    exact (radius_parameter_return P (.ef c) (EulerPoint x) hp).trans rfl
  have hcos : attachedCosTheta P (attachedEuler P c x) = Real.cos (x 2) := by
    have hp : EulerPoint x ∈ (parameter P (.ef c)).source := by rw [parameter_source]; exact hx
    change attachedCosTheta P (parameter P (.ef c) (EulerPoint x)) = Real.cos (x 2)
    rw [parameter_apply P (.ef c) ⟨EulerPoint x, hx⟩]
    change oldCosTheta P (chartInto _ c ⟨EulerPoint x, hx⟩) = Real.cos (x 2)
    rw [oldCosTheta_chart]
    simp [EulerPoint, eulerMap, eulerAmbient, vec3, angles]
  have hK := coordKretschmann_eq_kerrKretschmannCoord (chartSign c) P.M P.a x
    (chartSign_square c) hS hsn
  have hD := coordDualKretschmann_eq_kerrDualKretschmannCoord (chartSign c) P.M P.a x
    (chartSign_square c) hS hsn
  refine ⟨?_, ?_, ?_⟩
  · rw [hK]; unfold attachedKretschmann; rw [hrad, hcos]
  · rw [hD]; unfold attachedDualKretschmann; rw [hrad, hcos]
  · rw [hK, hD]
    have hSig : attachedSigma P (attachedEuler P c x) = kerrSigmaCoord P.a (x 1) (Real.cos (x 2)) := by
      unfold attachedSigma; rw [hrad, hcos]
    rw [hSig]
    exact kerr_two_invariant_identity_coord P.M P.a (x 1) (Real.cos (x 2)) hS

/-- **Rational-Scalar Pole Continuity Along Fixed `(v, r, φ)` Slices (`θ → 0, π`):**
Varying `θ` at fixed `(v, r, φ)` with `r² + a² cos²θ₀ > 0` through nonpolar angles (`sin θ ≠ 0`),
`coordKretschmann` and `coordDualKretschmann` converge continuously to the rational scalars
`kerrKretschmannCoord M a r (cos θ₀)` and `kerrDualKretschmannCoord M a r (cos θ₀)`. For the
intrinsic all-chart 4D curvature identification at poles and corner spheres themselves, see
Section 6.3 (`allCoordRicci_eq_zero`, `allCoordKretschmann_eq_attached`,
`allCoordDualKretschmann_sq_eq_attached`, `allCoord_two_invariant_identity`). -/
theorem coord_curvature_contractions_tendsto_pole (s M a v r θ₀ φ : ℝ)
    (hs : s ^ 2 = 1) (hS₀ : 0 < kerrSigmaCoord a r (Real.cos θ₀)) :
    Tendsto (fun θ => coordKretschmann s M a ![v, r, θ, φ])
      (𝓝[{θ : ℝ | Real.sin θ ≠ 0}] θ₀)
      (𝓝 (kerrKretschmannCoord M a r (Real.cos θ₀))) ∧
    Tendsto (fun θ => coordDualKretschmann s M a ![v, r, θ, φ])
      (𝓝[{θ : ℝ | Real.sin θ ≠ 0}] θ₀)
      (𝓝 (kerrDualKretschmannCoord M a r (Real.cos θ₀))) := by
  have hcontS : Continuous (fun θ : ℝ => kerrSigmaCoord a r (Real.cos θ)) := by
    unfold kerrSigmaCoord
    exact continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2))
  have hpos_ev : ∀ᶠ θ in 𝓝 θ₀, 0 < kerrSigmaCoord a r (Real.cos θ) :=
    (isOpen_lt continuous_const hcontS).mem_nhds hS₀
  have hK_cont : ContinuousAt (fun θ : ℝ => kerrKretschmannCoord M a r (Real.cos θ)) θ₀ := by
    unfold kerrKretschmannCoord
    have hden : (kerrSigmaCoord a r (Real.cos θ₀)) ^ 6 ≠ 0 := pow_ne_zero 6 (ne_of_gt hS₀)
    refine ContinuousAt.div ?_ ((hcontS.continuousAt).pow 6) hden
    fun_prop
  have hD_cont : ContinuousAt (fun θ : ℝ => kerrDualKretschmannCoord M a r (Real.cos θ)) θ₀ := by
    unfold kerrDualKretschmannCoord
    have hden : (kerrSigmaCoord a r (Real.cos θ₀)) ^ 6 ≠ 0 := pow_ne_zero 6 (ne_of_gt hS₀)
    refine ContinuousAt.neg (ContinuousAt.div ?_ ((hcontS.continuousAt).pow 6) hden)
    fun_prop
  constructor
  · apply (hK_cont.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [nhdsWithin_le_nhds hpos_ev, self_mem_nhdsWithin] with θ hS hsn
    exact (coordKretschmann_eq_kerrKretschmannCoord s M a ![v, r, θ, φ] hs hS hsn).symm
  · apply (hD_cont.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [nhdsWithin_le_nhds hpos_ev, self_mem_nhdsWithin] with θ hS hsn
    exact (coordDualKretschmann_eq_kerrDualKretschmannCoord s M a ![v, r, θ, φ] hs hS hsn).symm

/-! ### Section 5: Part B — Carter Killing Tensor, 4D Kerr Geodesic Conservation Laws, Exact Radial Equation, and Global Confinement Composition -/

/-! #### Section 5.1: Carter Killing Tensor (`K_{ab}`), Pole-Free Global Fiber Form, Transition Invariance, and Exact Killing Equations -/

/-- Frame components `K^{frame}_{i j}` of the symmetric Walker--Penrose / Carter Killing tensor
in the EF principal null coframe: `K_{01} = K_{10} = -a² cos²θ`, `K_{22} = K_{33} = r²`, else `0`.
Equivalently `K_{i j} = r² η_{i j} - Σ (δ^0_i δ^1_j + δ^1_i δ^0_j)`. -/
def carterFrameTensor (a : ℝ) (x : E4) : Mat4
  | 0, 1 => -(a ^ 2 * (Real.cos (x 2)) ^ 2)
  | 1, 0 => -(a ^ 2 * (Real.cos (x 2)) ^ 2)
  | 2, 2 => (x 1) ^ 2
  | 3, 3 => (x 1) ^ 2
  | _, _ => 0

theorem carterFrameTensor_symm (a : ℝ) (x : E4) (i j : Fin 4) :
    carterFrameTensor a x i j = carterFrameTensor a x j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Coordinate components `K_{μ ν} = ∑ i j, K^{frame}_{i j} θ^i_μ θ^j_ν` of the Kerr Carter
Killing tensor in Eddington--Finkelstein coordinates `x = (v, r, θ, φ)`. -/
def carterCoordTensor (s M a : ℝ) (x : E4) (μ ν : Fin 4) : ℝ :=
  ∑ i, ∑ j, carterFrameTensor a x i j * kerrCoframe s M a x i μ * kerrCoframe s M a x j ν

theorem carterCoordTensor_symm (s M a : ℝ) (x : E4) (μ ν : Fin 4) :
    carterCoordTensor s M a x μ ν = carterCoordTensor s M a x ν μ := by
  unfold carterCoordTensor
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [carterFrameTensor_symm a x j i]; ring

/-- Pole-free global principal null 1-form `θ^0(u) = dv - a * axial(u)` on `Space = E2 × S²`. -/
def kerrTheta0Fiber (a : ℝ) (x : Space) (u : Fiber x) : ℝ :=
  u.1 0 - a * axial x.2 u.2

/-- Pole-free global principal null 1-form `θ^1(u) = s dr - (Δ / (2 Σ)) θ^0(u)` on `Space`. -/
def kerrTheta1Fiber (s M a : ℝ) (x : Space) (u : Fiber x) : ℝ :=
  s * u.1 1 - (Delta M a (x.1 1) / (2 * rhoSq a x)) * kerrTheta0Fiber a x u

/-- Pole-free global bilinear Walker--Penrose / Carter Killing tensor on `Space = E2 × S²`:
`K(u, v) = r² g(u, v) - Σ (θ^0(u) θ^1(v) + θ^1(u) θ^0(v))`, valid across both poles, both
horizons `Δ = 0`, negative `r`, and off-ring `r = 0`. -/
def carterFiberTensor (s M a : ℝ) (x : Space) (u v : Fiber x) : ℝ :=
  (x.1 1) ^ 2 * signedKerr s M a x u v -
    rhoSq a x * (kerrTheta0Fiber a x u * kerrTheta1Fiber s M a x v +
                 kerrTheta1Fiber s M a x u * kerrTheta0Fiber a x v)

/-- Pole-free global Killing energy `E = -g(∂_v, u)` on `Space = E2 × S²`. -/
def kerrEnergyFiber (s M a : ℝ) (x : Space) (u : Fiber x) : ℝ :=
  -signedKerr s M a x (angles 1 0, 0) u

/-- Pole-free global axial angular momentum `L_z = g(∂_φ, u)` on `Space = E2 × S²`. -/
def kerrAngularMomentumFiber (s M a : ℝ) (x : Space) (u : Fiber x) : ℝ :=
  signedKerr s M a x (0, axialVector x.2) u

/-- Pole-free global mass-shell `μ = -g(u, u)` (`+1` timelike, `0` null, `-1` spacelike). -/
def kerrMassShellFiber (s M a : ℝ) (x : Space) (u : Fiber x) : ℝ :=
  -signedKerr s M a x u u

private lemma kerrTheta0Fiber_euler (s M a : ℝ) (x u : E4) :
    ∑ μ, kerrCoframe s M a x 0 μ * u μ = kerrTheta0Fiber a (EulerPoint x) (EulerTangent x u) := by
  have hax : axial (EulerPoint x).2 (EulerTangent x u).2 = (Real.sin (x 2)) ^ 2 * u 3 :=
    C2KerrVaidya.axial_Euler_return (angles (x 2) (x 3)) (angles (u 2) (u 3))
  unfold kerrTheta0Fiber
  rw [hax]
  simp only [Fin.sum_univ_four, kerrCoframe, EulerTangent, angles, Matrix.cons_val_zero]
  ring

private lemma kerrTheta1Fiber_euler (s M a : ℝ) (x u : E4) :
    ∑ μ, kerrCoframe s M a x 1 μ * u μ = kerrTheta1Fiber s M a (EulerPoint x) (EulerTangent x u) := by
  have hax : axial (EulerPoint x).2 (EulerTangent x u).2 = (Real.sin (x 2)) ^ 2 * u 3 :=
    C2KerrVaidya.axial_Euler_return (angles (x 2) (x 3)) (angles (u 2) (u 3))
  have hS : rhoSq a (EulerPoint x) = kerrSigmaVal a x := by
    simp [rhoSq, kerrSigmaVal, EulerPoint, eulerMap, eulerAmbient, vec3, angles]
  unfold kerrTheta1Fiber kerrTheta0Fiber
  rw [hax, hS]
  simp only [Fin.sum_univ_four, kerrCoframe, EulerPoint, EulerTangent, angles,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Exact Coordinate-to-Fiber Match for the Carter Killing Tensor (All `Σ > 0`, Including Poles):**
`∑ μ ν, carterCoordTensor s M a x μ ν u^μ v^ν = carterFiberTensor s M a (EulerPoint x) (EulerTangent x u) (EulerTangent x v)`. -/
theorem carterCoordTensor_eq_fiber (s M a : ℝ) (x u v : E4) (hS : 0 < kerrSigmaVal a x) :
    ∑ μ, ∑ ν, carterCoordTensor s M a x μ ν * u μ * v ν =
      carterFiberTensor s M a (EulerPoint x) (EulerTangent x u) (EulerTangent x v) := by
  have hS_eq : rhoSq a (EulerPoint x) = kerrSigmaVal a x := by
    simp [rhoSq, kerrSigmaVal, EulerPoint, eulerMap, eulerAmbient, vec3, angles]
  have hframe_decomp : ∀ i j : Fin 4,
      carterFrameTensor a x i j =
        (x 1) ^ 2 * kerrEta i j -
          kerrSigmaVal a x * (if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [carterFrameTensor, kerrEta, kerrSigmaVal]
  have hcoord_decomp : ∀ μ ν : Fin 4,
      carterCoordTensor s M a x μ ν =
        (x 1) ^ 2 * fullMetric s M a x μ ν -
          kerrSigmaVal a x * (kerrCoframe s M a x 0 μ * kerrCoframe s M a x 1 ν +
                              kerrCoframe s M a x 1 μ * kerrCoframe s M a x 0 ν) := by
    intro μ ν
    unfold carterCoordTensor
    simp_rw [hframe_decomp, sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ i, ∑ j, (x 1) ^ 2 * kerrEta i j * kerrCoframe s M a x i μ *
        kerrCoframe s M a x j ν) = (x 1) ^ 2 * fullMetric s M a x μ ν := by
      rw [← kerrCoframe_metric_entry s M a x hS μ ν, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      ring
    have h2 : (∑ i, ∑ j, kerrSigmaVal a x * (if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 : ℝ) else 0) *
        kerrCoframe s M a x i μ * kerrCoframe s M a x j ν) =
        kerrSigmaVal a x * (kerrCoframe s M a x 0 μ * kerrCoframe s M a x 1 ν +
                            kerrCoframe s M a x 1 μ * kerrCoframe s M a x 0 ν) := by
      simp only [Fin.sum_univ_four, Fin.reduceEq, and_false, false_and, or_false, or_true,
        and_self, ite_true, ite_false]
      ring
    rw [h1, h2]
  simp_rw [hcoord_decomp, sub_mul, Finset.sum_sub_distrib]
  have hm : (∑ μ, ∑ ν, (x 1) ^ 2 * fullMetric s M a x μ ν * u μ * v ν) =
      (x 1) ^ 2 * signedKerr s M a (EulerPoint x) (EulerTangent x u) (EulerTangent x v) := by
    rw [C2KerrRingCurvature.actual_Euler_metric_return, ← C2KerrRingCurvature.fullMetric_pairing,
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro μ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ν _
    ring
  have hp : (∑ μ, ∑ ν, kerrSigmaVal a x *
      (kerrCoframe s M a x 0 μ * kerrCoframe s M a x 1 ν +
       kerrCoframe s M a x 1 μ * kerrCoframe s M a x 0 ν) * u μ * v ν) =
      kerrSigmaVal a x * (kerrTheta0Fiber a (EulerPoint x) (EulerTangent x u) *
                          kerrTheta1Fiber s M a (EulerPoint x) (EulerTangent x v) +
                          kerrTheta1Fiber s M a (EulerPoint x) (EulerTangent x u) *
                          kerrTheta0Fiber a (EulerPoint x) (EulerTangent x v)) := by
    rw [← kerrTheta0Fiber_euler s M a x u, ← kerrTheta1Fiber_euler s M a x v,
        ← kerrTheta1Fiber_euler s M a x u, ← kerrTheta0Fiber_euler s M a x v]
    have hprod : ∀ f g : Fin 4 → ℝ,
        (∑ μ, f μ) * (∑ ν, g ν) = ∑ μ, ∑ ν, f μ * g ν := by
      intro f g; simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [hprod, hprod, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro μ _
    apply Finset.sum_congr rfl; intro ν _
    ring
  unfold carterFiberTensor
  rw [hm, hp, hS_eq]
  rfl

/-- **Exact Whole-`S²` Overlap Transition Invariance of Carter Tensor, Energy, and Axial Angular Momentum:**
Under the ingoing/outgoing Eddington--Finkelstein transition `transition 1 M a` (with differential
`transitionTangent 1 M a`, valid on the entire sphere including both poles), `carterFiberTensor`,
`kerrEnergyFiber`, and `kerrAngularMomentumFiber` are strictly invariant. -/
theorem kerr_invariants_transition_invariant (M a : ℝ) (x : Space) (hx : x ∈ overlap M a)
    (u v : Fiber x) :
    carterFiberTensor 1 M a (transition 1 M a x) (transitionTangent 1 M a x u)
      (transitionTangent 1 M a x v) = carterFiberTensor (-1) M a x u v ∧
    kerrEnergyFiber 1 M a (transition 1 M a x) (transitionTangent 1 M a x u) =
      kerrEnergyFiber (-1) M a x u ∧
    kerrAngularMomentumFiber 1 M a (transition 1 M a x) (transitionTangent 1 M a x u) =
      kerrAngularMomentumFiber (-1) M a x u := by
  have hS : rhoSq a x ≠ 0 := ne_of_gt (rhoSq_positive a x hx.1)
  have hD : Delta M a (x.1 1) ≠ 0 := hx.2
  have hSig : rhoSq a (transition 1 M a x) = rhoSq a x := rfl
  have hH : kerrH M a (transition 1 M a x) = kerrH M a x := rfl
  have hq := q_eq x.2
  refine ⟨?_, ?_, ?_⟩
  · -- Carter bilinear tensor transition invariance
    have hg : signedKerr 1 M a (transition 1 M a x) (transitionTangent 1 M a x u)
        (transitionTangent 1 M a x v) = signedKerr (-1) M a x u v := by
      rw [signedKerr_ing]
      exact actual_full_sphere_metric_transition M a x hx u v
    unfold carterFiberTensor
    rw [transition_r, hg, hSig]
    congr 1; congr 1
    unfold kerrTheta1Fiber kerrTheta0Fiber
    rw [transition_r, hSig, transition_axial, transition_axial]
    simp only [transitionTangent, angles, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [hq]
    unfold rhoSq at hS ⊢
    unfold Delta at hD ⊢
    unfold timeSlope angleSlope Delta
    generalize hSg : (x.1 1) ^ 2 + a ^ 2 * ((x.2 : E3) 2) ^ 2 = S at hS ⊢
    generalize hDg : (x.1 1) ^ 2 - 2 * M * x.1 1 + a ^ 2 = D at hD ⊢
    field_simp [hS, hD]
    rw [← hSg, ← hDg]
    ring
  · -- Killing energy transition invariance
    unfold kerrEnergyFiber signedKerr
    rw [hSig, hH, transition_axial]
    simp only [transitionTangent, angles, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      map_zero, zero_mul, mul_zero, add_zero, sub_zero, C2GlobalSphere.round,
      Submodule.coe_zero, inner_zero_left]
    rw [hq]
    unfold rhoSq at hS
    unfold Delta at hD
    unfold kerrH timeSlope angleSlope Delta rhoSq
    generalize hSg : (x.1 1) ^ 2 + a ^ 2 * ((x.2 : E3) 2) ^ 2 = S at hS ⊢
    generalize hDg : (x.1 1) ^ 2 - 2 * M * x.1 1 + a ^ 2 = D at hD ⊢
    field_simp [hS, hD]
    rw [← hSg, ← hDg]
    ring
  · -- Axial angular momentum transition invariance
    unfold kerrAngularMomentumFiber signedKerr
    rw [hSig, hH, round_axialVector, round_axialVector, axial_axialVector, axial_axialVector,
      transition_axial]
    have hq' : q (transition 1 M a x).2 = q x.2 := by
      rw [q_eq, q_eq, transition_z]
    rw [hq', hq]
    simp only [transitionTangent, angles, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    have hz0 : ((0 : E2) 0) = 0 := rfl
    have hz1 : ((0 : E2) 1) = 0 := rfl
    rw [hz0, hz1]
    unfold rhoSq at hS
    unfold Delta at hD
    unfold kerrH timeSlope angleSlope Delta rhoSq
    generalize hSg : (x.1 1) ^ 2 + a ^ 2 * ((x.2 : E3) 2) ^ 2 = S at hS ⊢
    generalize hDg : (x.1 1) ^ 2 - 2 * M * x.1 1 + a ^ 2 = D at hD ⊢
    field_simp [hS, hD]
    rw [← hSg, ← hDg]
    ring

/-- **Global Pole-Free Carter Radial Identity on `Space = E2 × S²`:**
For EVERY point `x : Space` with `Σ = rhoSq a x > 0` (arbitrary signed `r ∈ ℝ`, arbitrary `Δ ∈ ℝ`
including horizons, and arbitrary `p ∈ S²` including BOTH poles!), `s² = 1`, and EVERY tangent
vector `u : Fiber x`:
`Σ² (u^r)² = ((r² + a²) E - a L_z)² - Δ (μ r² + K_c) = carterRadialPotential M a E L_z μ K_c r`.
Note that the round-sphere norm `round x.2 u.2 u.2` cancels identically. -/
theorem kerr_carter_radial_identity_fiber (s M a : ℝ) (hs : s ^ 2 = 1) (x : Space)
    (hS : 0 < rhoSq a x) (u : Fiber x) :
    (rhoSq a x) ^ 2 * (u.1 1) ^ 2 =
      carterRadialPotential M a
        (kerrEnergyFiber s M a x u)
        (kerrAngularMomentumFiber s M a x u)
        (kerrMassShellFiber s M a x u)
        (carterFiberTensor s M a x u u)
        (x.1 1) := by
  have hSne : rhoSq a x ≠ 0 := ne_of_gt hS
  have hq := q_eq x.2
  unfold carterRadialPotential kerrEnergyFiber kerrAngularMomentumFiber kerrMassShellFiber
    carterFiberTensor kerrTheta1Fiber kerrTheta0Fiber signedKerr
  rw [round_axialVector, axial_axialVector, hq]
  simp only [angles, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_zero, zero_mul, mul_zero, C2GlobalSphere.round, Submodule.coe_zero, inner_zero_left]
  have hz0 : ((0 : E2) 0) = 0 := rfl
  have hz1 : ((0 : E2) 1) = 0 := rfl
  rw [hz0, hz1]
  unfold rhoSq at hSne ⊢
  unfold kerrH Delta rhoSq
  generalize hSg : (x.1 1) ^ 2 + a ^ 2 * ((x.2 : E3) 2) ^ 2 = S at hSne ⊢
  field_simp [hSne]
  rw [← hSg]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring

/-! #### Exact Frame & Coordinate Covariant Derivative of `carterCoordTensor` and Killing Tensor Equation -/

/-- Exact frame covariant derivative `D_{i j, k} = ∇_{E_k} K_{i j}` of the Carter Killing tensor
in the EF principal null frame (symmetric in `i, j`, smooth on all of `Σ > 0` with zero `sin θ`
or `Δ` denominators). -/
def carterFrameCovDeriv (s M a : ℝ) (x : E4) (i j k : Fin 4) : ℝ :=
  let r := x 1; let c := Real.cos (x 2); let sn := Real.sin (x 2)
  let S := kerrSigmaVal a x; let ρ := kerrRho a x; let D := Delta M a r
  match i, j with
  | 0, 1 | 1, 0 =>
      match k with | 2 => 2 * a ^ 2 * sn * c / ρ | _ => 0
  | 0, 2 | 2, 0 =>
      match k with
      | 1 => -a ^ 2 * sn * c / ρ
      | 2 => -r * s * D / (2 * S)
      | 3 => a * D * c / (2 * S)
      | _ => 0
  | 0, 3 | 3, 0 =>
      match k with
      | 1 => a * r * s * sn / ρ
      | 2 => -a * D * c / (2 * S)
      | 3 => -r * s * D / (2 * S)
      | _ => 0
  | 1, 2 | 2, 1 =>
      match k with
      | 0 => -a ^ 2 * sn * c / ρ
      | 2 => -r * s
      | 3 => -a * c
      | _ => 0
  | 1, 3 | 3, 1 =>
      match k with
      | 0 => -a * r * s * sn / ρ
      | 2 => a * c
      | 3 => -r * s
      | _ => 0
  | 2, 2 | 3, 3 =>
      match k with
      | 0 => r * s * D / S
      | 1 => 2 * r * s
      | _ => 0
  | _, _ => 0

/-- Exact cyclic Killing tensor identity in frame components: `D_{i j, k} + D_{j k, i} + D_{k i, j} = 0`. -/
theorem carterFrameCovDeriv_cyclic (s M a : ℝ) (x : E4) (i j k : Fin 4) :
    carterFrameCovDeriv s M a x i j k +
    carterFrameCovDeriv s M a x j k i +
    carterFrameCovDeriv s M a x k i j = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    (simp only [carterFrameCovDeriv]; ring)

private lemma carterFrameCovDeriv_symm (s M a : ℝ) (x : E4) (i j k : Fin 4) :
    carterFrameCovDeriv s M a x i j k = carterFrameCovDeriv s M a x j i k := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma coordinateD_carterFrameTensor (a : ℝ) (x : E4) (i j μ : Fin 4) :
    coordinateD (fun y => carterFrameTensor a y i j) x μ =
      match i, j, μ with
      | 0, 1, 2 | 1, 0, 2 => 2 * a ^ 2 * Real.cos (x 2) * Real.sin (x 2)
      | 2, 2, 1 | 3, 3, 1 => 2 * x 1
      | _, _, _ => 0 := by
  match i, j, μ with
  | 0, 1, 2 | 1, 0, 2 =>
    unfold coordinateD
    simp only [carterFrameTensor, Function.update_self]
    have h : HasDerivAt (fun t : ℝ => -(a ^ 2 * (Real.cos t) ^ 2))
        (2 * a ^ 2 * Real.cos (x 2) * Real.sin (x 2)) (x 2) := by
      have h1 := (((Real.hasDerivAt_cos (x 2)).pow 2).const_mul (a ^ 2)).neg
      exact h1.congr_deriv (by ring)
    exact h.deriv
  | 2, 2, 1 | 3, 3, 1 =>
    unfold coordinateD
    simp only [carterFrameTensor, Function.update_self]
    have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x 1) (x 1) := by
      simpa using hasDerivAt_pow 2 (x 1)
    exact h.deriv
  | 0, 1, 0 | 0, 1, 1 | 0, 1, 3 | 1, 0, 0 | 1, 0, 1 | 1, 0, 3 =>
    exact coordinateD_of_const_update _ x _ (-(a ^ 2 * (Real.cos (x 2)) ^ 2)) (fun t => by
      simp [carterFrameTensor, Function.update_of_ne, Fin.reduceEq])
  | 2, 2, 0 | 2, 2, 2 | 2, 2, 3 | 3, 3, 0 | 3, 3, 2 | 3, 3, 3 =>
    exact coordinateD_of_const_update _ x _ ((x 1) ^ 2) (fun t => by
      simp [carterFrameTensor, Function.update_of_ne, Fin.reduceEq])
  | 0, 0, _ | 0, 2, _ | 0, 3, _ | 1, 1, _ | 1, 2, _ | 1, 3, _
  | 2, 0, _ | 2, 1, _ | 2, 3, _ | 3, 0, _ | 3, 1, _ | 3, 2, _ =>
    exact coordinateD_of_const_update _ x _ 0 (fun t => by simp [carterFrameTensor])

private lemma carterFrameCovDeriv_pullback_0 (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (j μ : Fin 4) :
    coordinateD (fun y => carterFrameTensor a y 0 j) x μ -
      ∑ d, (kerrSpinConn s M a x d 0 μ * carterFrameTensor a x d j +
            kerrSpinConn s M a x d j μ * carterFrameTensor a x 0 d) =
      ∑ k, carterFrameCovDeriv s M a x 0 j k * kerrCoframe s M a x k μ := by
  rw [coordinateD_carterFrameTensor]
  have hSpos : 0 < (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := hS
  have hρpos : 0 < kerrRho a x := kerrRho_pos hS
  have hρ2 : (kerrRho a x) ^ 2 = (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := kerrRho_sq hS
  have hcs3 : (Real.sin (x 2)) ^ 3 = (1 - (Real.cos (x 2)) ^ 2) * Real.sin (x 2) := by
    rw [pow_succ, Real.sin_sq]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
  · match j, μ with
    | 0, _ =>
      simp only [Fin.sum_univ_four, carterFrameTensor, carterFrameCovDeriv, kerrSpinConn,
        kerrEtaSwap, mul_zero, zero_mul, add_zero, zero_add]
      simp only [kerrSpinConnLow]; ring
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 =>
      simp only [Fin.sum_univ_four, carterFrameTensor, carterFrameCovDeriv, kerrSpinConn,
        kerrEtaSwap, mul_zero, zero_mul, add_zero, zero_add]
      simp only [kerrSpinConnLow, kerrCoframe, kerrSigmaVal]
      try field_simp
      ring
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 =>
      simp only [Fin.sum_univ_four, carterFrameTensor, carterFrameCovDeriv, kerrSpinConn,
        kerrEtaSwap, mul_zero, zero_mul, add_zero, zero_add]
      simp only [kerrSpinConnLow, kerrCoframe, kerrSigmaVal, Delta]
      generalize hSg : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 = S at hSpos hρ2 ⊢
      try field_simp
      simp only [hρ2, hcs3, ← hSg]
      ring
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      simp only [Fin.sum_univ_four, carterFrameTensor, carterFrameCovDeriv, kerrSpinConn,
        kerrEtaSwap, mul_zero, zero_mul, add_zero, zero_add]
      simp only [kerrSpinConnLow, kerrCoframe, kerrSigmaVal, Delta]
      generalize hSg : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 = S at hSpos hρ2 ⊢
      try field_simp
      simp only [hρ2, hcs3, ← hSg]
      ring

private lemma carterFrameCovDeriv_pullback_1 (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (j μ : Fin 4) (hj : (1 : Fin 4) ≤ j) :
    coordinateD (fun y => carterFrameTensor a y 1 j) x μ -
      ∑ d, (kerrSpinConn s M a x d 1 μ * carterFrameTensor a x d j +
            kerrSpinConn s M a x d j μ * carterFrameTensor a x 1 d) =
      ∑ k, carterFrameCovDeriv s M a x 1 j k * kerrCoframe s M a x k μ := by
  rw [coordinateD_carterFrameTensor]
  have hSpos : 0 < (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := hS
  have hρpos : 0 < kerrRho a x := kerrRho_pos hS
  have hρ2 : (kerrRho a x) ^ 2 = (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := kerrRho_sq hS
  have hcs3 : (Real.sin (x 2)) ^ 3 = (1 - (Real.cos (x 2)) ^ 2) * Real.sin (x 2) := by
    rw [pow_succ, Real.sin_sq]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
  · match j, μ with
    | 0, _ => exact absurd hj (by decide)
    | 1, _ =>
      simp only [Fin.sum_univ_four, carterFrameTensor, carterFrameCovDeriv, kerrSpinConn,
        kerrEtaSwap, mul_zero, zero_mul, add_zero]
      simp only [kerrSpinConnLow]; ring
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 =>
      simp only [Fin.sum_univ_four, carterFrameTensor, carterFrameCovDeriv, kerrSpinConn,
        kerrEtaSwap, mul_zero, zero_mul, add_zero, zero_add]
      simp only [kerrSpinConnLow, kerrCoframe]
      generalize hSg : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 = S at hSpos hρ2 ⊢
      try field_simp
      try simp only [hρ2, hcs3, ← hSg]
      ring
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      simp only [Fin.sum_univ_four, carterFrameTensor, carterFrameCovDeriv, kerrSpinConn,
        kerrEtaSwap, mul_zero, zero_mul, add_zero, zero_add]
      simp only [kerrSpinConnLow, kerrCoframe]
      generalize hSg : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 = S at hSpos hρ2 ⊢
      try field_simp
      try simp only [hρ2, hcs3, ← hSg]
      ring

private lemma carterFrameCovDeriv_pullback_23 (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (i j μ : Fin 4) (hi : (2 : Fin 4) ≤ i) (hij : i ≤ j) :
    coordinateD (fun y => carterFrameTensor a y i j) x μ -
      ∑ d, (kerrSpinConn s M a x d i μ * carterFrameTensor a x d j +
            kerrSpinConn s M a x d j μ * carterFrameTensor a x i d) =
      ∑ k, carterFrameCovDeriv s M a x i j k * kerrCoframe s M a x k μ := by
  rw [coordinateD_carterFrameTensor]
  have hSpos : 0 < (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := hS
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
  · match i, j, μ with
    | 2, 3, 0 | 2, 3, 1 | 2, 3, 2 | 2, 3, 3 =>
      simp only [Fin.sum_univ_four, carterFrameTensor, carterFrameCovDeriv, kerrSpinConn,
        kerrEtaSwap, mul_zero, zero_mul, add_zero, zero_add]
      simp only [kerrSpinConnLow, kerrSigmaVal]; ring
    | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 | 2, 2, 3 | 3, 3, 0 | 3, 3, 1 | 3, 3, 2 | 3, 3, 3 =>
      simp only [Fin.sum_univ_four, carterFrameTensor, carterFrameCovDeriv, kerrSpinConn,
        kerrEtaSwap, mul_zero, zero_mul, add_zero, zero_add]
      simp only [kerrSpinConnLow, kerrCoframe, kerrSigmaVal, Delta]
      generalize hSg : (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 = S at hSpos ⊢
      try field_simp
      simp only [← hSg]
      ring
    | 0, _, _ | 1, _, _ => exact absurd hi (by decide)
    | 3, 0, _ | 3, 1, _ | 3, 2, _ | 2, 0, _ | 2, 1, _ => exact absurd hij (by decide)

private lemma carterFrameCovDeriv_pullback_upper (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (i j μ : Fin 4) (hij : i ≤ j) :
    coordinateD (fun y => carterFrameTensor a y i j) x μ -
      ∑ d, (kerrSpinConn s M a x d i μ * carterFrameTensor a x d j +
            kerrSpinConn s M a x d j μ * carterFrameTensor a x i d) =
      ∑ k, carterFrameCovDeriv s M a x i j k * kerrCoframe s M a x k μ := by
  match i with
  | 0 => exact carterFrameCovDeriv_pullback_0 s M a x hs hS j μ
  | 1 => exact carterFrameCovDeriv_pullback_1 s M a x hs hS j μ hij
  | 2 => exact carterFrameCovDeriv_pullback_23 s M a x hs hS 2 j μ (by decide) hij
  | 3 => exact carterFrameCovDeriv_pullback_23 s M a x hs hS 3 j μ (by decide) hij

/-- **Exact Frame-to-Coordinate Spin-Covariant Derivative Pullback of `carterFrameTensor`:**
`∂_μ K^{frame}_{i j} - ∑ d (ω^d_{i,μ} K^{frame}_{d j} + ω^d_{j,μ} K^{frame}_{i d}) = ∑ k, D_{i j, k} θ^k_μ`,
holding identically for ALL `r, θ ∈ ℝ` with `Σ > 0` and `s² = 1` (including poles and horizons). -/
theorem carterFrameCovDeriv_pullback (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (i j μ : Fin 4) :
    coordinateD (fun y => carterFrameTensor a y i j) x μ -
      ∑ d, (kerrSpinConn s M a x d i μ * carterFrameTensor a x d j +
            kerrSpinConn s M a x d j μ * carterFrameTensor a x i d) =
      ∑ k, carterFrameCovDeriv s M a x i j k * kerrCoframe s M a x k μ := by
  rcases le_total i j with hij | hji
  · exact carterFrameCovDeriv_pullback_upper s M a x hs hS i j μ hij
  · have h := carterFrameCovDeriv_pullback_upper s M a x hs hS j i μ hji
    have hf : (fun y => carterFrameTensor a y i j) = (fun y => carterFrameTensor a y j i) :=
      funext fun y => carterFrameTensor_symm a y i j
    rw [hf]
    have hsum :
        (∑ d, (kerrSpinConn s M a x d i μ * carterFrameTensor a x d j +
               kerrSpinConn s M a x d j μ * carterFrameTensor a x i d)) =
        ∑ d, (kerrSpinConn s M a x d j μ * carterFrameTensor a x d i +
              kerrSpinConn s M a x d i μ * carterFrameTensor a x j d) := by
      apply Finset.sum_congr rfl; intro d _
      rw [carterFrameTensor_symm a x d j, carterFrameTensor_symm a x i d]; ring
    rw [hsum, h]
    apply Finset.sum_congr rfl; intro k _
    rw [carterFrameCovDeriv_symm s M a x j i k]

/-- Coordinate Levi-Civita covariant derivative `∇_μ K_{ν ρ}` of `carterCoordTensor` computed
directly from `coordinateD` and `kerrChristoffel`. -/
def covDerivCarter (s M a : ℝ) (x : E4) (μ ν ρ : Fin 4) : ℝ :=
  coordinateD (fun y => carterCoordTensor s M a y ν ρ) x μ -
    ∑ lam, kerrChristoffel s M a x lam μ ν * carterCoordTensor s M a x lam ρ -
    ∑ lam, kerrChristoffel s M a x lam μ ρ * carterCoordTensor s M a x ν lam

private lemma carterFrameTensor_differentiableAt_update (a : ℝ) (x : E4) (i j μ : Fin 4) :
    DifferentiableAt ℝ (fun t : ℝ => carterFrameTensor a (Function.update x μ t) i j) (x μ) := by
  have hcoord : ∀ k : Fin 4, DifferentiableAt ℝ (fun t : ℝ => Function.update x μ t k) (x μ) := by
    intro k
    by_cases hk : k = μ
    · subst hk; simp only [Function.update_self]; exact differentiableAt_id
    · simp only [Function.update_of_ne hk]; exact differentiableAt_const _
  fin_cases i <;> fin_cases j <;> dsimp only [carterFrameTensor]
  all_goals try exact differentiableAt_const _
  · exact (((Real.differentiableAt_cos.comp _ (hcoord 2)).pow 2).const_mul _).neg
  · exact (((Real.differentiableAt_cos.comp _ (hcoord 2)).pow 2).const_mul _).neg
  · exact (hcoord 1).pow 2
  · exact (hcoord 1).pow 2

/-- Pullback identity `∇_μ K_{ν ρ} = ∑ i j k, D_{i j, k} θ^i_ν θ^j_ρ θ^k_μ`. -/
theorem covDerivCarter_eq_frame (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) (μ ν ρ : Fin 4) :
    covDerivCarter s M a x μ ν ρ =
      ∑ i, ∑ j, ∑ k, carterFrameCovDeriv s M a x i j k *
        kerrCoframe s M a x i ν * kerrCoframe s M a x j ρ * kerrCoframe s M a x k μ := by
  unfold covDerivCarter
  have hderiv : coordinateD (fun y => carterCoordTensor s M a y ν ρ) x μ =
      ∑ i, ∑ j,
        (coordinateD (fun y => carterFrameTensor a y i j) x μ *
            kerrCoframe s M a x i ν * kerrCoframe s M a x j ρ +
         carterFrameTensor a x i j *
            coordinateD (fun y => kerrCoframe s M a y i ν) x μ * kerrCoframe s M a x j ρ +
         carterFrameTensor a x i j *
            kerrCoframe s M a x i ν * coordinateD (fun y => kerrCoframe s M a y j ρ) x μ) := by
    unfold carterCoordTensor coordinateD
    have hd : ∀ i j : Fin 4,
        HasDerivAt (fun t : ℝ => carterFrameTensor a (Function.update x μ t) i j *
            kerrCoframe s M a (Function.update x μ t) i ν *
            kerrCoframe s M a (Function.update x μ t) j ρ)
          (deriv (fun t : ℝ => carterFrameTensor a (Function.update x μ t) i j) (x μ) *
              kerrCoframe s M a x i ν * kerrCoframe s M a x j ρ +
           carterFrameTensor a x i j *
              deriv (fun t : ℝ => kerrCoframe s M a (Function.update x μ t) i ν) (x μ) *
              kerrCoframe s M a x j ρ +
           carterFrameTensor a x i j * kerrCoframe s M a x i ν *
              deriv (fun t : ℝ => kerrCoframe s M a (Function.update x μ t) j ρ) (x μ)) (x μ) := by
      intro i j
      have hK := (carterFrameTensor_differentiableAt_update a x i j μ).hasDerivAt
      have h1 := (kerrCoframe_differentiableAt_update s M a x hS i ν μ).hasDerivAt
      have h2 := (kerrCoframe_differentiableAt_update s M a x hS j ρ μ).hasDerivAt
      have hmul := (hK.fun_mul h1).fun_mul h2
      have hup : Function.update x μ (x μ) = x := Function.update_eq_self μ x
      simp only [hup] at hmul
      exact hmul.congr_deriv (by ring)
    exact (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hd i j).deriv
  rw [hderiv]
  have hG1 : (∑ lam, kerrChristoffel s M a x lam μ ν * carterCoordTensor s M a x lam ρ) =
      ∑ i, ∑ j, carterFrameTensor a x i j *
        (coordinateD (fun y => kerrCoframe s M a y i ν) x μ +
          ∑ d, kerrSpinConn s M a x i d μ * kerrCoframe s M a x d ν) *
        kerrCoframe s M a x j ρ := by
    unfold carterCoordTensor
    simp_rw [Finset.mul_sum]
    have hswap : ∀ F : Fin 4 → Fin 4 → Fin 4 → ℝ,
        (∑ lam, ∑ i, ∑ j, F lam i j) = ∑ i, ∑ j, ∑ lam, F lam i j := by
      intro F; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
    rw [hswap]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    calc
      ∑ lam, kerrChristoffel s M a x lam μ ν *
          (carterFrameTensor a x i j * kerrCoframe s M a x i lam * kerrCoframe s M a x j ρ)
        = carterFrameTensor a x i j *
            (∑ lam, kerrCoframe s M a x i lam * kerrChristoffel s M a x lam μ ν) *
            kerrCoframe s M a x j ρ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro lam _; ring
      _ = _ := by rw [kerrCoframe_mul_christoffel s M a x hs hS hsn i μ ν]
  have hG2 : (∑ lam, kerrChristoffel s M a x lam μ ρ * carterCoordTensor s M a x ν lam) =
      ∑ i, ∑ j, carterFrameTensor a x i j * kerrCoframe s M a x i ν *
        (coordinateD (fun y => kerrCoframe s M a y j ρ) x μ +
          ∑ d, kerrSpinConn s M a x j d μ * kerrCoframe s M a x d ρ) := by
    unfold carterCoordTensor
    simp_rw [Finset.mul_sum]
    have hswap : ∀ F : Fin 4 → Fin 4 → Fin 4 → ℝ,
        (∑ lam, ∑ i, ∑ j, F lam i j) = ∑ i, ∑ j, ∑ lam, F lam i j := by
      intro F; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
    rw [hswap]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    calc
      ∑ lam, kerrChristoffel s M a x lam μ ρ *
          (carterFrameTensor a x i j * kerrCoframe s M a x i ν * kerrCoframe s M a x j lam)
        = carterFrameTensor a x i j * kerrCoframe s M a x i ν *
            (∑ lam, kerrCoframe s M a x j lam * kerrChristoffel s M a x lam μ ρ) := by
          simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro lam _; ring
      _ = _ := by rw [kerrCoframe_mul_christoffel s M a x hs hS hsn j μ ρ]
  rw [hG1, hG2]
  -- Cancel ∂_μ θ terms and relabel spin-connection sums to match carterFrameCovDeriv_pullback
  have hpb : (∑ i, ∑ j, ∑ k, carterFrameCovDeriv s M a x i j k *
      kerrCoframe s M a x i ν * kerrCoframe s M a x j ρ * kerrCoframe s M a x k μ) =
      ∑ i, ∑ j,
        (coordinateD (fun y => carterFrameTensor a y i j) x μ -
          ∑ d, (kerrSpinConn s M a x d i μ * carterFrameTensor a x d j +
                kerrSpinConn s M a x d j μ * carterFrameTensor a x i d)) *
        kerrCoframe s M a x i ν * kerrCoframe s M a x j ρ := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [carterFrameCovDeriv_pullback s M a x hs hS i j μ]
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hpb]
  -- Relabel (i, d) in the two spin sums so both sides match term by term
  have hspin1 : (∑ i, ∑ j, carterFrameTensor a x i j *
      (∑ d, kerrSpinConn s M a x i d μ * kerrCoframe s M a x d ν) * kerrCoframe s M a x j ρ) =
      ∑ i, ∑ j, (∑ d, kerrSpinConn s M a x d i μ * carterFrameTensor a x d j) *
        kerrCoframe s M a x i ν * kerrCoframe s M a x j ρ := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    calc
      ∑ i, ∑ j, ∑ d, carterFrameTensor a x i j * (kerrSpinConn s M a x i d μ * kerrCoframe s M a x d ν) *
          kerrCoframe s M a x j ρ
        = ∑ i, ∑ d, ∑ j, carterFrameTensor a x i j * (kerrSpinConn s M a x i d μ * kerrCoframe s M a x d ν) *
            kerrCoframe s M a x j ρ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ d, ∑ i, ∑ j, carterFrameTensor a x i j * (kerrSpinConn s M a x i d μ * kerrCoframe s M a x d ν) *
            kerrCoframe s M a x j ρ := Finset.sum_comm
      _ = ∑ d, ∑ j, ∑ i, carterFrameTensor a x i j * (kerrSpinConn s M a x i d μ * kerrCoframe s M a x d ν) *
            kerrCoframe s M a x j ρ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro d _
          ring
  have hspin2 : (∑ i, ∑ j, carterFrameTensor a x i j * kerrCoframe s M a x i ν *
      (∑ d, kerrSpinConn s M a x j d μ * kerrCoframe s M a x d ρ)) =
      ∑ i, ∑ j, (∑ d, kerrSpinConn s M a x d j μ * carterFrameTensor a x i d) *
        kerrCoframe s M a x i ν * kerrCoframe s M a x j ρ := by
    apply Finset.sum_congr rfl; intro i _
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro d _
    ring
  simp only [sub_mul, add_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← hspin1, ← hspin2]
  ring

/-- **Exact Walker--Penrose / Carter Killing Tensor Equation (`∇_{(μ} K_{ν ρ)} = 0`):**
Directly verified from the actual 4D Kerr Levi-Civita connection `kerrChristoffel` for ALL
regular nonpolar Kerr points `x` (`Σ > 0, sin θ ≠ 0, s² = 1`, arbitrary signed `r`, arbitrary `Δ`). -/
theorem carter_killing_tensor_equation (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) (μ ν ρ : Fin 4) :
    covDerivCarter s M a x μ ν ρ + covDerivCarter s M a x ν ρ μ +
      covDerivCarter s M a x ρ μ ν = 0 := by
  rw [covDerivCarter_eq_frame s M a x hs hS hsn μ ν ρ,
      covDerivCarter_eq_frame s M a x hs hS hsn ν ρ μ,
      covDerivCarter_eq_frame s M a x hs hS hsn ρ μ ν]
  have h2 : (∑ i, ∑ j, ∑ k, carterFrameCovDeriv s M a x i j k *
      kerrCoframe s M a x i ρ * kerrCoframe s M a x j μ * kerrCoframe s M a x k ν) =
      ∑ i, ∑ j, ∑ k, carterFrameCovDeriv s M a x j k i *
        kerrCoframe s M a x i ν * kerrCoframe s M a x j ρ * kerrCoframe s M a x k μ := by
    calc
      ∑ i, ∑ j, ∑ k, carterFrameCovDeriv s M a x i j k *
          kerrCoframe s M a x i ρ * kerrCoframe s M a x j μ * kerrCoframe s M a x k ν
        = ∑ i, ∑ k, ∑ j, carterFrameCovDeriv s M a x i j k *
            kerrCoframe s M a x i ρ * kerrCoframe s M a x j μ * kerrCoframe s M a x k ν :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, carterFrameCovDeriv s M a x i j k *
            kerrCoframe s M a x i ρ * kerrCoframe s M a x j μ * kerrCoframe s M a x k ν :=
          Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro k _
          ring
  have h3 : (∑ i, ∑ j, ∑ k, carterFrameCovDeriv s M a x i j k *
      kerrCoframe s M a x i μ * kerrCoframe s M a x j ν * kerrCoframe s M a x k ρ) =
      ∑ i, ∑ j, ∑ k, carterFrameCovDeriv s M a x k i j *
        kerrCoframe s M a x i ν * kerrCoframe s M a x j ρ * kerrCoframe s M a x k μ := by
    calc
      ∑ i, ∑ j, ∑ k, carterFrameCovDeriv s M a x i j k *
          kerrCoframe s M a x i μ * kerrCoframe s M a x j ν * kerrCoframe s M a x k ρ
        = ∑ j, ∑ i, ∑ k, carterFrameCovDeriv s M a x i j k *
            kerrCoframe s M a x i μ * kerrCoframe s M a x j ν * kerrCoframe s M a x k ρ :=
          Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, carterFrameCovDeriv s M a x i j k *
            kerrCoframe s M a x i μ * kerrCoframe s M a x j ν * kerrCoframe s M a x k ρ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro k _
          ring
  rw [h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro i _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro j _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro k _
  have hcyc := carterFrameCovDeriv_cyclic s M a x i j k
  calc
    carterFrameCovDeriv s M a x i j k * kerrCoframe s M a x i ν * kerrCoframe s M a x j ρ *
        kerrCoframe s M a x k μ +
      carterFrameCovDeriv s M a x j k i * kerrCoframe s M a x i ν * kerrCoframe s M a x j ρ *
        kerrCoframe s M a x k μ +
      carterFrameCovDeriv s M a x k i j * kerrCoframe s M a x i ν * kerrCoframe s M a x j ρ *
        kerrCoframe s M a x k μ
      = (carterFrameCovDeriv s M a x i j k + carterFrameCovDeriv s M a x j k i +
          carterFrameCovDeriv s M a x k i j) *
        kerrCoframe s M a x i ν * kerrCoframe s M a x j ρ * kerrCoframe s M a x k μ := by ring
    _ = 0 := by rw [hcyc]; ring

/-- Covariant derivative `∇_μ ξ^{(k)}_ν = ∂_μ g_{k ν} - ∑ λ, Γ^λ_{μ ν} g_{k λ}` of the
coordinate covector `ξ^{(k)}_ν = g(∂_k, ∂_ν)`. -/
def covDerivCoordCovector (s M a : ℝ) (x : E4) (k μ ν : Fin 4) : ℝ :=
  actualFirstJet s M a x μ k ν -
    ∑ lam, kerrChristoffel s M a x lam μ ν * fullMetric s M a x k lam

private lemma actualFirstJet_zero_of_killing_coord (s M a : ℝ) (x : E4)
    (k : Fin 4) (hk : k = 0 ∨ k = 3) (μ ν : Fin 4) :
    actualFirstJet s M a x k μ ν = 0 := by
  unfold actualFirstJet coordinateD
  have hc : (fun t : ℝ => fullMetric s M a (Function.update x k t) μ ν) =
      fun _ => fullMetric s M a x μ ν := by
    funext t
    rcases hk with rfl | rfl <;>
      (fin_cases μ <;> fin_cases ν <;> simp [fullMetric, Function.update_of_ne, Fin.reduceEq])
  rw [hc, deriv_const]

/-- **Exact Killing Vector Equations for `∂_v` (`k = 0`) and `∂_φ` (`k = 3`):**
`∇_μ ξ_ν + ∇_ν ξ_μ = 0` directly from the 4D Kerr Levi-Civita connection `kerrChristoffel`. -/
theorem kerr_killing_vector_equations (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0)
    (k : Fin 4) (hk : k = 0 ∨ k = 3) (μ ν : Fin 4) :
    covDerivCoordCovector s M a x k μ ν + covDerivCoordCovector s M a x k ν μ = 0 := by
  unfold covDerivCoordCovector
  have h1 : (∑ lam, kerrChristoffel s M a x lam μ ν * fullMetric s M a x k lam) =
      actualFirstKind s M a x k μ ν := by
    rw [← kerrChristoffel_eq_actualFirstKind s M a x hs hS hsn k μ ν]
    apply Finset.sum_congr rfl; intro lam _; ring
  have h2 : (∑ lam, kerrChristoffel s M a x lam ν μ * fullMetric s M a x k lam) =
      actualFirstKind s M a x k ν μ := by
    rw [← kerrChristoffel_eq_actualFirstKind s M a x hs hS hsn k ν μ]
    apply Finset.sum_congr rfl; intro lam _; ring
  rw [h1, h2, actualFirstKind_symmetric s M a x k ν μ]
  unfold actualFirstKind
  rw [actualFirstJet_zero_of_killing_coord s M a x k hk μ ν]
  ring

/-! #### Section 5.2: 4D Kerr Geodesic ODE Bridge from `IsKerrGeodesic` & Exact Conservation Laws -/

/-- Exact 4D Kerr Levi-Civita geodesic ODE in Eddington--Finkelstein coordinates (first-kind form,
well-defined everywhere on `Σ > 0` including both poles and both horizons):
`∑ λ, g_{σ λ} x''^λ + ∑ μ ν, Γ_{σ, μ ν} x'^μ x'^ν = 0`. -/
def IsKerrEFGeodesicAt (s M a : ℝ) (x : ℝ → E4) (τ : ℝ) : Prop :=
  ∀ σ : Fin 4,
    ∑ lam, fullMetric s M a (x τ) σ lam * deriv (deriv x) τ lam +
      ∑ μ, ∑ ν, actualFirstKind s M a (x τ) σ μ ν * deriv x τ μ * deriv x τ ν = 0

/-- Equivalence between first-kind `IsKerrEFGeodesicAt` and standard Christoffel geodesic ODE
`x''^λ + ∑ μ ν, Γ^λ_{μ ν} x'^μ x'^ν = 0` at every regular nonpolar point. -/
theorem isKerrEFGeodesicAt_iff_christoffel (s M a : ℝ) (x : ℝ → E4) (τ : ℝ) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a (x τ)) (hsn : Real.sin (x τ 2) ≠ 0) :
    IsKerrEFGeodesicAt s M a x τ ↔
      ∀ lam : Fin 4,
        deriv (deriv x) τ lam +
          ∑ μ, ∑ ν, kerrChristoffel s M a (x τ) lam μ ν * deriv x τ μ * deriv x τ ν = 0 := by
  constructor
  · intro hgeo lam
    have hmul : ∀ u : Fin 4,
        ∑ σ, kerrFullInverse s M a (x τ) lam σ * fullMetric s M a (x τ) σ u =
          if lam = u then 1 else 0 := by
      intro u
      have h := congrFun (congrFun (kerrFullInverse_mul_fullMetric s M a (x τ) hs hS hsn) lam) u
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hsum0 : ∑ σ, kerrFullInverse s M a (x τ) lam σ *
        (∑ u, fullMetric s M a (x τ) σ u * deriv (deriv x) τ u +
         ∑ μ, ∑ ν, actualFirstKind s M a (x τ) σ μ ν * deriv x τ μ * deriv x τ ν) = 0 :=
      Finset.sum_eq_zero fun σ _ => by rw [hgeo σ, mul_zero]
    have h1 : (∑ σ, kerrFullInverse s M a (x τ) lam σ *
        ∑ u, fullMetric s M a (x τ) σ u * deriv (deriv x) τ u) = deriv (deriv x) τ lam := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hc : ∀ u : Fin 4,
          (∑ σ, kerrFullInverse s M a (x τ) lam σ *
            (fullMetric s M a (x τ) σ u * deriv (deriv x) τ u)) =
          (if lam = u then 1 else 0) * deriv (deriv x) τ u := by
        intro u
        rw [← hmul u, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro σ _; ring
      simp_rw [hc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h2 : (∑ σ, kerrFullInverse s M a (x τ) lam σ *
        ∑ μ, ∑ ν, actualFirstKind s M a (x τ) σ μ ν * deriv x τ μ * deriv x τ ν) =
        ∑ μ, ∑ ν, kerrChristoffel s M a (x τ) lam μ ν * deriv x τ μ * deriv x τ ν := by
      simp_rw [Finset.mul_sum]
      have hswap : ∀ F : Fin 4 → Fin 4 → Fin 4 → ℝ,
          (∑ σ, ∑ μ, ∑ ν, F σ μ ν) = ∑ μ, ∑ ν, ∑ σ, F σ μ ν := by
        intro F; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro μ _; exact Finset.sum_comm
      rw [hswap]
      apply Finset.sum_congr rfl; intro μ _
      apply Finset.sum_congr rfl; intro ν _
      rw [kerrChristoffel_eq_raised_actualFirstKind s M a (x τ) hs hS hsn lam μ ν]
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro σ _; ring
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum0
    rw [h1, h2] at hsum0
    exact hsum0
  · intro hchr σ
    have hsum0 : ∑ lam, fullMetric s M a (x τ) σ lam *
        (deriv (deriv x) τ lam +
         ∑ μ, ∑ ν, kerrChristoffel s M a (x τ) lam μ ν * deriv x τ μ * deriv x τ ν) = 0 :=
      Finset.sum_eq_zero fun lam _ => by rw [hchr lam, mul_zero]
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum0
    rw [← hsum0]
    congr 1
    simp_rw [Finset.mul_sum]
    have hswap : ∀ F : Fin 4 → Fin 4 → Fin 4 → ℝ,
        (∑ lam, ∑ μ, ∑ ν, F lam μ ν) = ∑ μ, ∑ ν, ∑ lam, F lam μ ν := by
      intro F; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro μ _; exact Finset.sum_comm
    rw [hswap]
    apply Finset.sum_congr rfl; intro μ _
    apply Finset.sum_congr rfl; intro ν _
    rw [← kerrChristoffel_eq_actualFirstKind s M a (x τ) hs hS hsn σ μ ν]
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro lam _; ring

private def proj4 (i : Fin 4) : E4 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i

private lemma hasDerivAt_coord {x : ℝ → E4} {v : E4} {τ : ℝ}
    (hx : HasDerivAt x v τ) (i : Fin 4) :
    HasDerivAt (fun t => x t i) (v i) τ :=
  (proj4 i).hasFDerivAt.comp_hasDerivAt τ hx

private lemma contDiffAt_two_deriv_differentiableAt {x : ℝ → E4} {τ : ℝ}
    (hx : ContDiffAt ℝ 2 x τ) : DifferentiableAt ℝ (deriv x) τ := by
  have h1 : DifferentiableAt ℝ (fun t => fderiv ℝ x t (1 : ℝ)) τ :=
    ((hx.fderiv_right (m := 1) (by rfl)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const (1 : ℝ))
  have heq : (fun t => fderiv ℝ x t (1 : ℝ)) = deriv x :=
    funext fun _ => fderiv_apply_one_eq_deriv
  rwa [heq] at h1

private lemma metric_congr_point (P : C2KerrCornerAttachment.Parameters)
    {z₁ z₂ : Attached P} (hz : z₁ = z₂) (V W : E2 × E2) :
    metric P z₁ V W = metric P z₂ V W := by
  subst hz; rfl

private lemma fderiv_apply_eq_sum_coords {f : E4 → ℝ} {x : E4} (v : E4) :
    fderiv ℝ f x v = ∑ c : Fin 4, fderiv ℝ f x (coordinateVector c) * v c := by
  have hv : v = ∑ c : Fin 4, v c • coordinateVector c := by
    ext i
    simp [coordinateVector, Finset.sum_apply, mul_ite]
  calc
    fderiv ℝ f x v
      = fderiv ℝ f x (∑ c : Fin 4, v c • coordinateVector c) := congrArg (fderiv ℝ f x) hv
    _ = ∑ c : Fin 4, fderiv ℝ f x (coordinateVector c) * v c := by
        rw [map_sum]
        apply Finset.sum_congr rfl; intro c _
        rw [map_smul, smul_eq_mul, mul_comm]

private lemma fullMetric_contDiffAt (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x)
    (i j : Fin 4) : ContDiffAt ℝ 2 (fun y : E4 => fullMetric s M a y i j) x := by
  have hev : (fun y : E4 => fullMetric s M a y i j) =ᶠ[𝓝 x]
      (fun y : E4 => ∑ p, ∑ q, kerrEta p q * kerrCoframe s M a y p i * kerrCoframe s M a y q j) := by
    filter_upwards [((kerrSigmaVal_contDiffAt a x).continuousAt).eventually (isOpen_Ioi.mem_nhds hS)]
      with y hy
    exact (kerrCoframe_metric_entry s M a y hy i j).symm
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
    (contDiffAt_const.mul (kerrCoframe_contDiffAt s M a x hS p i)).mul
      (kerrCoframe_contDiffAt s M a x hS q j)

private lemma carterCoordTensor_contDiffAt (s M a : ℝ) (x : E4) (hS : 0 < kerrSigmaVal a x)
    (μ ν : Fin 4) : ContDiffAt ℝ 2 (fun y : E4 => carterCoordTensor s M a y μ ν) x := by
  unfold carterCoordTensor
  have hF : ∀ i j : Fin 4, ContDiffAt ℝ 2 (fun y : E4 => carterFrameTensor a y i j) x := by
    intro i j
    have h1 : ContDiffAt ℝ 2 (fun y : E4 => y 1) x := (contDiff_apply ℝ ℝ 1).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun y : E4 => y 2) x := (contDiff_apply ℝ ℝ 2).contDiffAt
    fin_cases i <;> fin_cases j <;> dsimp only [carterFrameTensor]
    all_goals try exact contDiffAt_const
    · exact (contDiffAt_const.mul ((Real.contDiff_cos.contDiffAt.comp x h2).pow 2)).neg
    · exact (contDiffAt_const.mul ((Real.contDiff_cos.contDiffAt.comp x h2).pow 2)).neg
    · exact h1.pow 2
    · exact h1.pow 2
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((hF i j).mul (kerrCoframe_contDiffAt s M a x hS i μ)).mul
      (kerrCoframe_contDiffAt s M a x hS j ν)

/-- **General `C²` Euler--Lagrange Geodesic Pullback Theorem:**
Whenever a `C²` map `φ : E4 → E4` pulls back a `C¹` symmetric metric `g₂` to `g₁` near `x τ`,
and `u := φ ∘ x` satisfies the first-kind geodesic ODE of `g₂` at `τ`, the curve `x` satisfies
the first-kind geodesic ODE of `g₁` at `τ` (requiring NO invertibility of `Dφ`, hence valid even
at coordinate poles!). -/
private theorem euler_lagrange_geodesic_pullback
    (g₁ g₂ : E4 → Fin 4 → Fin 4 → ℝ) (φ : E4 → E4) (x : ℝ → E4) (τ : ℝ)
    (hsym₂ : ∀ z a b, g₂ z a b = g₂ z b a)
    (hφ : ContDiffAt ℝ 2 φ (x τ))
    (hx : ContDiffAt ℝ 2 x τ)
    (hg₁ : ∀ i j, ContDiffAt ℝ 1 (fun y => g₁ y i j) (x τ))
    (hg₂ : ∀ a b, ContDiffAt ℝ 1 (fun z => g₂ z a b) (φ (x τ)))
    (hmatch : ∀ᶠ y in 𝓝 (x τ), ∀ v w : E4,
      ∑ i, ∑ j, g₁ y i j * v i * w j =
        ∑ a, ∑ b, g₂ (φ y) a b * (fderiv ℝ φ y v) a * (fderiv ℝ φ y w) b)
    (hgeo₂ : ∀ a : Fin 4,
      ∑ b, g₂ (φ (x τ)) a b * deriv (deriv (φ ∘ x)) τ b +
        ∑ c, ∑ d, ((fderiv ℝ (fun z => g₂ z a d) (φ (x τ)) (coordinateVector c) +
                    fderiv ℝ (fun z => g₂ z a c) (φ (x τ)) (coordinateVector d) -
                    fderiv ℝ (fun z => g₂ z c d) (φ (x τ)) (coordinateVector a)) / 2) *
          deriv (φ ∘ x) τ c * deriv (φ ∘ x) τ d = 0) :
    ∀ σ : Fin 4,
      ∑ lam, g₁ (x τ) σ lam * deriv (deriv x) τ lam +
        ∑ μ, ∑ ν, ((fderiv ℝ (fun y => g₁ y σ ν) (x τ) (coordinateVector μ) +
                    fderiv ℝ (fun y => g₁ y σ μ) (x τ) (coordinateVector ν) -
                    fderiv ℝ (fun y => g₁ y μ ν) (x τ) (coordinateVector σ)) / 2) *
          deriv x τ μ * deriv x τ ν = 0 := by
  let x₀ : E4 := x τ
  let v₀ : E4 := deriv x τ
  let a₀ : E4 := deriv (deriv x) τ
  let u : ℝ → E4 := φ ∘ x
  let u₀ : E4 := φ x₀
  let w₀ : E4 := deriv u τ
  let b₀ : E4 := deriv (deriv u) τ
  have hu : ContDiffAt ℝ 2 u τ := hφ.comp τ hx
  have hx1 : HasDerivAt x v₀ τ := (hx.differentiableAt (by simp)).hasDerivAt
  have hdx_diff : DifferentiableAt ℝ (deriv x) τ := contDiffAt_two_deriv_differentiableAt hx
  have hx2 : HasDerivAt (deriv x) a₀ τ := hdx_diff.hasDerivAt
  have hu1 : HasDerivAt u w₀ τ := (hu.differentiableAt (by simp)).hasDerivAt
  have hdu_diff : DifferentiableAt ℝ (deriv u) τ := contDiffAt_two_deriv_differentiableAt hu
  have hu2 : HasDerivAt (deriv u) b₀ τ := hdu_diff.hasDerivAt
  have hφ_diff_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ φ y := by
    obtain ⟨U, hU, hC⟩ := hφ.contDiffOn (m := 2) le_rfl (by simp)
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
    filter_upwards [hVo.mem_nhds hxV] with y hy
    exact ((hC.mono hVU).contDiffAt (hVo.mem_nhds hy)).differentiableAt (by simp)
  have hx_diff_ev : ∀ᶠ t in 𝓝 τ, DifferentiableAt ℝ x t := by
    obtain ⟨U, hU, hC⟩ := hx.contDiffOn (m := 2) le_rfl (by simp)
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hτV⟩
    filter_upwards [hVo.mem_nhds hτV] with t ht
    exact ((hC.mono hVU).contDiffAt (hVo.mem_nhds ht)).differentiableAt (by simp)
  have hdu_ev : ∀ᶠ t in 𝓝 τ, deriv u t = fderiv ℝ φ (x t) (deriv x t) := by
    filter_upwards [hx.continuousAt.eventually hφ_diff_ev, hx_diff_ev] with t hφt hxt
    exact (hφt.hasFDerivAt.comp_hasDerivAt t hxt.hasDerivAt).deriv
  have hw₀ : w₀ = fderiv ℝ φ x₀ v₀ := hdu_ev.self_of_nhds
  have hDφ_diff : DifferentiableAt ℝ (fderiv ℝ φ) x₀ :=
    (hφ.fderiv_right (m := 1) (by rfl)).differentiableAt (by simp)
  have hD2_symm : ∀ v₁ v₂ : E4, fderiv ℝ (fderiv ℝ φ) x₀ v₁ v₂ = fderiv ℝ (fderiv ℝ φ) x₀ v₂ v₁ :=
    fun v₁ v₂ => hφ.isSymmSndFDerivAt (by simp) v₁ v₂
  intro σ
  let e : E4 := coordinateVector σ
  -- Step 1: Differentiate momentum p_σ(t) = ∑ lam, g₁(x t) σ lam * x'(t) lam
  have hmom_ev : (fun t => ∑ lam, g₁ (x t) σ lam * deriv x t lam) =ᶠ[𝓝 τ]
      (fun t => ∑ a, ∑ b, g₂ (u t) a b * (fderiv ℝ φ (x t) e) a * deriv u t b) := by
    filter_upwards [hx.continuousAt.eventually hmatch, hdu_ev] with t hmt hdut
    have hmt' := hmt e (deriv x t)
    have hL : (∑ i, ∑ j, g₁ (x t) i j * e i * deriv x t j) =
        ∑ lam, g₁ (x t) σ lam * deriv x t lam := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      simp [e, coordinateVector]
    rw [← hL, hmt']
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [hdut]; rfl
  have hmom_L : HasDerivAt (fun t => ∑ lam, g₁ (x t) σ lam * deriv x t lam)
      (∑ lam, (fderiv ℝ (fun y => g₁ y σ lam) x₀ v₀ * v₀ lam + g₁ x₀ σ lam * a₀ lam)) τ := by
    refine HasDerivAt.fun_sum fun lam _ => ?_
    have hg : HasDerivAt (fun t => g₁ (x t) σ lam) (fderiv ℝ (fun y => g₁ y σ lam) x₀ v₀) τ :=
      ((hg₁ σ lam).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ hx1
    have hdx : HasDerivAt (fun t => deriv x t lam) (a₀ lam) τ := hasDerivAt_coord hx2 lam
    exact hg.fun_mul hdx
  have hDφe_t : HasDerivAt (fun t => fderiv ℝ φ (x t) e) (fderiv ℝ (fderiv ℝ φ) x₀ v₀ e) τ := by
    have h := (hDφ_diff.hasFDerivAt.clm_apply (hasFDerivAt_const e x₀)).comp_hasDerivAt τ hx1
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply, ContinuousLinearMap.flip_apply, map_zero, zero_add] using h
  have hmom_R : HasDerivAt
      (fun t => ∑ a, ∑ b, g₂ (u t) a b * (fderiv ℝ φ (x t) e) a * deriv u t b)
      (∑ a, ∑ b,
        ((fderiv ℝ (fun z => g₂ z a b) u₀ w₀ * (fderiv ℝ φ x₀ e) a +
          g₂ u₀ a b * (fderiv ℝ (fderiv ℝ φ) x₀ v₀ e) a) * w₀ b +
         g₂ u₀ a b * (fderiv ℝ φ x₀ e) a * b₀ b)) τ := by
    refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
    have hg : HasDerivAt (fun t => g₂ (u t) a b) (fderiv ℝ (fun z => g₂ z a b) u₀ w₀) τ := by
      change HasDerivAt ((fun z => g₂ z a b) ∘ u) (fderiv ℝ (fun z => g₂ z a b) u₀ w₀) τ
      exact ((hg₂ a b).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ hu1
    have hfe : HasDerivAt (fun t => (fderiv ℝ φ (x t) e) a) ((fderiv ℝ (fderiv ℝ φ) x₀ v₀ e) a) τ :=
      hasDerivAt_coord hDφe_t a
    have hdu : HasDerivAt (fun t => deriv u t b) (b₀ b) τ := hasDerivAt_coord hu2 b
    exact (hg.fun_mul hfe).fun_mul hdu
  have hStep1 :
      (∑ lam, (fderiv ℝ (fun y => g₁ y σ lam) x₀ v₀ * v₀ lam + g₁ x₀ σ lam * a₀ lam)) =
      ∑ a, ∑ b,
        ((fderiv ℝ (fun z => g₂ z a b) u₀ w₀ * (fderiv ℝ φ x₀ e) a +
          g₂ u₀ a b * (fderiv ℝ (fderiv ℝ φ) x₀ v₀ e) a) * w₀ b +
         g₂ u₀ a b * (fderiv ℝ φ x₀ e) a * b₀ b) :=
    (hmom_L.congr_of_eventuallyEq hmom_ev.symm).unique hmom_R
  -- Step 2: Differentiate kinetic energy y ↦ ∑ μ ν, g₁(y) μ ν * v₀ μ * v₀ ν along e
  have hkin_ev : (fun y => ∑ μ, ∑ ν, g₁ y μ ν * v₀ μ * v₀ ν) =ᶠ[𝓝 x₀]
      (fun y => ∑ a, ∑ b, g₂ (φ y) a b * (fderiv ℝ φ y v₀) a * (fderiv ℝ φ y v₀) b) := by
    filter_upwards [hmatch] with y hy
    exact hy v₀ v₀
  have hkin_L : HasFDerivAt (fun y => ∑ μ, ∑ ν, g₁ y μ ν * v₀ μ * v₀ ν)
      (∑ μ, ∑ ν, (v₀ μ * v₀ ν) • fderiv ℝ (fun y => g₁ y μ ν) x₀) x₀ := by
    refine HasFDerivAt.fun_sum fun μ _ => HasFDerivAt.fun_sum fun ν _ => ?_
    have hg := ((hg₁ μ ν).differentiableAt (by simp)).hasFDerivAt
    have h1 := (hg.mul_const (v₀ μ)).mul_const (v₀ ν)
    convert h1 using 1
    ext z; simp [smul_eq_mul]; ring
  have hDφv : HasFDerivAt (fun y => fderiv ℝ φ y v₀)
      ((fderiv ℝ (fderiv ℝ φ) x₀).flip v₀) x₀ := by
    have h := (hDφ_diff.clm_apply (differentiableAt_const v₀)).hasFDerivAt
    convert h using 1
    ext z a
    have h1 := ((hDφ_diff.hasFDerivAt).clm_apply (hasFDerivAt_const v₀ x₀)).fderiv
    have h2 : fderiv ℝ (fun y => fderiv ℝ φ y v₀) x₀ z = fderiv ℝ (fderiv ℝ φ) x₀ z v₀ := by
      rw [h1]; simp
    exact (congrFun h2 a).symm
  have hkin_R_diff : ∀ a b : Fin 4,
      HasFDerivAt (fun y => g₂ (φ y) a b * (fderiv ℝ φ y v₀) a * (fderiv ℝ φ y v₀) b)
        ((w₀ a * w₀ b) • ((fderiv ℝ (fun z => g₂ z a b) u₀).comp (fderiv ℝ φ x₀)) +
         (g₂ u₀ a b * w₀ b) • ((proj4 a).comp ((fderiv ℝ (fderiv ℝ φ) x₀).flip v₀)) +
         (g₂ u₀ a b * w₀ a) • ((proj4 b).comp ((fderiv ℝ (fderiv ℝ φ) x₀).flip v₀))) x₀ := by
    intro a b
    have hg : HasFDerivAt (fun y => g₂ (φ y) a b)
        ((fderiv ℝ (fun z => g₂ z a b) u₀).comp (fderiv ℝ φ x₀)) x₀ :=
      ((hg₂ a b).differentiableAt (by simp)).hasFDerivAt.comp x₀
        (hφ.differentiableAt (by simp)).hasFDerivAt
    have hfa : HasFDerivAt (fun y => (fderiv ℝ φ y v₀) a)
        ((proj4 a).comp ((fderiv ℝ (fderiv ℝ φ) x₀).flip v₀)) x₀ :=
      (proj4 a).hasFDerivAt.comp x₀ hDφv
    have hfb : HasFDerivAt (fun y => (fderiv ℝ φ y v₀) b)
        ((proj4 b).comp ((fderiv ℝ (fderiv ℝ φ) x₀).flip v₀)) x₀ :=
      (proj4 b).hasFDerivAt.comp x₀ hDφv
    have hmul := (hg.mul hfa).mul hfb
    convert hmul using 1
    ext z
    simp [proj4, hw₀]
    ring
  have hkin_R : HasFDerivAt
      (fun y => ∑ a : Fin 4, ∑ b : Fin 4, g₂ (φ y) a b * (fderiv ℝ φ y v₀) a * (fderiv ℝ φ y v₀) b)
      (∑ a : Fin 4, ∑ b : Fin 4,
        ((w₀ a * w₀ b) • ((fderiv ℝ (fun z => g₂ z a b) u₀).comp (fderiv ℝ φ x₀)) +
         (g₂ u₀ a b * w₀ b) • ((proj4 a).comp ((fderiv ℝ (fderiv ℝ φ) x₀).flip v₀)) +
         (g₂ u₀ a b * w₀ a) • ((proj4 b).comp ((fderiv ℝ (fderiv ℝ φ) x₀).flip v₀)))) x₀ :=
    HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ => hkin_R_diff a b
  have hStep2_clm := (hkin_L.congr_of_eventuallyEq hkin_ev.symm).unique hkin_R
  have hStep2_raw := congrArg (fun L => L e) hStep2_clm
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    proj4, ContinuousLinearMap.proj_apply, ContinuousLinearMap.flip_apply, smul_eq_mul] at hStep2_raw
  -- Symmetrize the two D²φ terms in hStep2_raw using g₂ symmetry + isSymmSndFDerivAt
  have hD2_eq :
      (∑ a, ∑ b, g₂ u₀ a b * w₀ a * (fderiv ℝ (fderiv ℝ φ) x₀ e v₀) b) =
      ∑ a, ∑ b, g₂ u₀ a b * (fderiv ℝ (fderiv ℝ φ) x₀ v₀ e) a * w₀ b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [hsym₂ u₀ b a, hD2_symm e v₀]; ring
  have hD2_eq' :
      (∑ a, ∑ b, g₂ u₀ a b * w₀ b * (fderiv ℝ (fderiv ℝ φ) x₀ e v₀) a) =
      ∑ a, ∑ b, g₂ u₀ a b * (fderiv ℝ (fderiv ℝ φ) x₀ v₀ e) a * w₀ b := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [hD2_symm e v₀]; ring
  -- Expand directional derivatives in coordinates and combine hStep1 - (1/2) hStep2
  have hL_comb :
      (∑ lam, g₁ x₀ σ lam * a₀ lam +
        ∑ μ, ∑ ν, ((fderiv ℝ (fun y => g₁ y σ ν) x₀ (coordinateVector μ) +
                    fderiv ℝ (fun y => g₁ y σ μ) x₀ (coordinateVector ν) -
                    fderiv ℝ (fun y => g₁ y μ ν) x₀ e) / 2) * v₀ μ * v₀ ν) =
      (∑ lam, (fderiv ℝ (fun y => g₁ y σ lam) x₀ v₀ * v₀ lam + g₁ x₀ σ lam * a₀ lam)) -
        (1 / 2 : ℝ) * (∑ μ, ∑ ν, v₀ μ * v₀ ν * fderiv ℝ (fun y => g₁ y μ ν) x₀ e) := by
    have hlin : (∑ lam, fderiv ℝ (fun y => g₁ y σ lam) x₀ v₀ * v₀ lam) =
        ∑ μ, ∑ ν, ((fderiv ℝ (fun y => g₁ y σ ν) x₀ (coordinateVector μ) +
                    fderiv ℝ (fun y => g₁ y σ μ) x₀ (coordinateVector ν)) / 2) * v₀ μ * v₀ ν := by
      have hA : (∑ lam, fderiv ℝ (fun y => g₁ y σ lam) x₀ v₀ * v₀ lam) =
          ∑ μ, ∑ ν, fderiv ℝ (fun y => g₁ y σ ν) x₀ (coordinateVector μ) * v₀ μ * v₀ ν := by
        simp_rw [fderiv_apply_eq_sum_coords v₀, Finset.sum_mul]
        rw [Finset.sum_comm]
      have hB : (∑ μ, ∑ ν, fderiv ℝ (fun y => g₁ y σ ν) x₀ (coordinateVector μ) * v₀ μ * v₀ ν) =
          ∑ μ, ∑ ν, fderiv ℝ (fun y => g₁ y σ μ) x₀ (coordinateVector ν) * v₀ μ * v₀ ν := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro μ _
        apply Finset.sum_congr rfl; intro ν _; ring
      calc
        ∑ lam, fderiv ℝ (fun y => g₁ y σ lam) x₀ v₀ * v₀ lam
          = (1 / 2 : ℝ) * (∑ μ, ∑ ν, fderiv ℝ (fun y => g₁ y σ ν) x₀ (coordinateVector μ) * v₀ μ * v₀ ν) +
            (1 / 2 : ℝ) * (∑ μ, ∑ ν, fderiv ℝ (fun y => g₁ y σ μ) x₀ (coordinateVector ν) * v₀ μ * v₀ ν) := by
            rw [hA, ← hB]; ring
        _ = _ := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro μ _
            apply Finset.sum_congr rfl; intro ν _; ring
    rw [Finset.sum_add_distrib, hlin]
    simp_rw [Finset.mul_sum]
    rw [add_sub_right_comm]
    simp_rw [← Finset.sum_sub_distrib]
    have hsub :
        (∑ μ, ∑ ν, (((fderiv ℝ (fun y => g₁ y σ ν) x₀ (coordinateVector μ) +
                      fderiv ℝ (fun y => g₁ y σ μ) x₀ (coordinateVector ν)) / 2) * v₀ μ * v₀ ν -
                    (1 / 2 : ℝ) * (v₀ μ * v₀ ν * fderiv ℝ (fun y => g₁ y μ ν) x₀ e))) =
        ∑ μ, ∑ ν, ((fderiv ℝ (fun y => g₁ y σ ν) x₀ (coordinateVector μ) +
                    fderiv ℝ (fun y => g₁ y σ μ) x₀ (coordinateVector ν) -
                    fderiv ℝ (fun y => g₁ y μ ν) x₀ e) / 2) * v₀ μ * v₀ ν := by
      apply Finset.sum_congr rfl; intro μ _
      apply Finset.sum_congr rfl; intro ν _; ring
    rw [hsub, add_comm]
  have hR_comb :
      (∑ a, ∑ b,
        ((fderiv ℝ (fun z => g₂ z a b) u₀ w₀ * (fderiv ℝ φ x₀ e) a +
          g₂ u₀ a b * (fderiv ℝ (fderiv ℝ φ) x₀ v₀ e) a) * w₀ b +
         g₂ u₀ a b * (fderiv ℝ φ x₀ e) a * b₀ b)) -
      (1 / 2 : ℝ) * (∑ a, ∑ b,
        (w₀ a * w₀ b * fderiv ℝ (fun z => g₂ z a b) u₀ (fderiv ℝ φ x₀ e) +
         g₂ u₀ a b * w₀ b * (fderiv ℝ (fderiv ℝ φ) x₀ e v₀) a +
         g₂ u₀ a b * w₀ a * (fderiv ℝ (fderiv ℝ φ) x₀ e v₀) b)) =
      ∑ a, (fderiv ℝ φ x₀ e) a *
        (∑ b, g₂ u₀ a b * b₀ b +
         ∑ c, ∑ d, ((fderiv ℝ (fun z => g₂ z a d) u₀ (coordinateVector c) +
                     fderiv ℝ (fun z => g₂ z a c) u₀ (coordinateVector d) -
                     fderiv ℝ (fun z => g₂ z c d) u₀ (coordinateVector a)) / 2) * w₀ c * w₀ d) := by
    have h1 : (∑ a, ∑ b,
        ((fderiv ℝ (fun z => g₂ z a b) u₀ w₀ * (fderiv ℝ φ x₀ e) a +
          g₂ u₀ a b * (fderiv ℝ (fderiv ℝ φ) x₀ v₀ e) a) * w₀ b +
         g₂ u₀ a b * (fderiv ℝ φ x₀ e) a * b₀ b)) =
        (∑ a, ∑ b, fderiv ℝ (fun z => g₂ z a b) u₀ w₀ * (fderiv ℝ φ x₀ e) a * w₀ b) +
        (∑ a, ∑ b, g₂ u₀ a b * (fderiv ℝ (fderiv ℝ φ) x₀ v₀ e) a * w₀ b) +
        (∑ a, ∑ b, g₂ u₀ a b * (fderiv ℝ φ x₀ e) a * b₀ b) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    have h2 : (∑ a, ∑ b,
        (w₀ a * w₀ b * fderiv ℝ (fun z => g₂ z a b) u₀ (fderiv ℝ φ x₀ e) +
         g₂ u₀ a b * w₀ b * (fderiv ℝ (fderiv ℝ φ) x₀ e v₀) a +
         g₂ u₀ a b * w₀ a * (fderiv ℝ (fderiv ℝ φ) x₀ e v₀) b)) =
        (∑ a, ∑ b, w₀ a * w₀ b * fderiv ℝ (fun z => g₂ z a b) u₀ (fderiv ℝ φ x₀ e)) +
        2 * (∑ a, ∑ b, g₂ u₀ a b * (fderiv ℝ (fderiv ℝ φ) x₀ v₀ e) a * w₀ b) := by
      simp_rw [Finset.sum_add_distrib]
      rw [hD2_eq, hD2_eq']; ring
    rw [h1, h2]
    have hcancel :
        ((∑ a, ∑ b, fderiv ℝ (fun z => g₂ z a b) u₀ w₀ * (fderiv ℝ φ x₀ e) a * w₀ b) +
         (∑ a, ∑ b, g₂ u₀ a b * (fderiv ℝ (fderiv ℝ φ) x₀ v₀ e) a * w₀ b) +
         (∑ a, ∑ b, g₂ u₀ a b * (fderiv ℝ φ x₀ e) a * b₀ b)) -
        (1 / 2 : ℝ) * ((∑ a, ∑ b, w₀ a * w₀ b * fderiv ℝ (fun z => g₂ z a b) u₀ (fderiv ℝ φ x₀ e)) +
         2 * (∑ a, ∑ b, g₂ u₀ a b * (fderiv ℝ (fderiv ℝ φ) x₀ v₀ e) a * w₀ b)) =
        (∑ a, ∑ b, g₂ u₀ a b * (fderiv ℝ φ x₀ e) a * b₀ b) +
        (∑ a, ∑ b, fderiv ℝ (fun z => g₂ z a b) u₀ w₀ * (fderiv ℝ φ x₀ e) a * w₀ b) -
        (1 / 2 : ℝ) * (∑ c, ∑ d, w₀ c * w₀ d * fderiv ℝ (fun z => g₂ z c d) u₀ (fderiv ℝ φ x₀ e)) := by
      ring
    rw [hcancel]
    have ht_b : (∑ a, ∑ b, g₂ u₀ a b * (fderiv ℝ φ x₀ e) a * b₀ b) =
        ∑ a, (fderiv ℝ φ x₀ e) a * ∑ b, g₂ u₀ a b * b₀ b := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
    have ht_dg1 : (∑ a, ∑ b, fderiv ℝ (fun z => g₂ z a b) u₀ w₀ * (fderiv ℝ φ x₀ e) a * w₀ b) =
        ∑ a, (fderiv ℝ φ x₀ e) a *
          ∑ c, ∑ d, ((fderiv ℝ (fun z => g₂ z a d) u₀ (coordinateVector c) +
                      fderiv ℝ (fun z => g₂ z a c) u₀ (coordinateVector d)) / 2) * w₀ c * w₀ d := by
      apply Finset.sum_congr rfl; intro a _
      have hA : (∑ b, fderiv ℝ (fun z => g₂ z a b) u₀ w₀ * (fderiv ℝ φ x₀ e) a * w₀ b) =
          (fderiv ℝ φ x₀ e) a *
            ∑ c, ∑ d, fderiv ℝ (fun z => g₂ z a d) u₀ (coordinateVector c) * w₀ c * w₀ d := by
        simp_rw [fderiv_apply_eq_sum_coords w₀, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro d _; ring
      have hB : (∑ c, ∑ d, fderiv ℝ (fun z => g₂ z a d) u₀ (coordinateVector c) * w₀ c * w₀ d) =
          ∑ c, ∑ d, fderiv ℝ (fun z => g₂ z a c) u₀ (coordinateVector d) * w₀ c * w₀ d := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro d _; ring
      rw [hA]; congr 1
      calc
        ∑ c, ∑ d, fderiv ℝ (fun z => g₂ z a d) u₀ (coordinateVector c) * w₀ c * w₀ d
          = (1 / 2 : ℝ) * (∑ c, ∑ d, fderiv ℝ (fun z => g₂ z a d) u₀ (coordinateVector c) * w₀ c * w₀ d) +
            (1 / 2 : ℝ) * (∑ c, ∑ d, fderiv ℝ (fun z => g₂ z a c) u₀ (coordinateVector d) * w₀ c * w₀ d) := by
            rw [← hB]; ring
        _ = _ := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro c _
            apply Finset.sum_congr rfl; intro d _; ring
    have ht_dg2 :
        (1 / 2 : ℝ) * (∑ c, ∑ d, w₀ c * w₀ d * fderiv ℝ (fun z => g₂ z c d) u₀ (fderiv ℝ φ x₀ e)) =
        ∑ a, (fderiv ℝ φ x₀ e) a *
          ∑ c, ∑ d, (fderiv ℝ (fun z => g₂ z c d) u₀ (coordinateVector a) / 2) * w₀ c * w₀ d := by
      simp_rw [fderiv_apply_eq_sum_coords (fderiv ℝ φ x₀ e), Finset.mul_sum]
      have hswap : ∀ F : Fin 4 → Fin 4 → Fin 4 → ℝ,
          (∑ c, ∑ d, ∑ a, F c d a) = ∑ a, ∑ c, ∑ d, F c d a := by
        intro F
        calc
          ∑ c, ∑ d, ∑ a, F c d a = ∑ c, ∑ a, ∑ d, F c d a :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a, ∑ c, ∑ d, F c d a := Finset.sum_comm
      rw [hswap]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _; ring
    rw [ht_b, ht_dg1, ht_dg2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← mul_add, ← mul_sub]; congr 1
    rw [add_sub_assoc]; congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro c _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro d _; ring
  change ∑ lam, g₁ x₀ σ lam * a₀ lam +
      ∑ μ, ∑ ν, ((fderiv ℝ (fun y => g₁ y σ ν) x₀ (coordinateVector μ) +
                  fderiv ℝ (fun y => g₁ y σ μ) x₀ (coordinateVector ν) -
                  fderiv ℝ (fun y => g₁ y μ ν) x₀ e) / 2) * v₀ μ * v₀ ν = 0
  rw [hL_comb, hStep1, hStep2_raw, hR_comb]
  exact Finset.sum_eq_zero fun a _ => by rw [hgeo₂ a, mul_zero]

private lemma allChart_ef_cover_of_eulerRegular (P : C2KerrCornerAttachment.Parameters)
    (c : Chart) (x : E4) (hx : x ∈ eulerRegularSet P) :
    ∃ p : Sphere, attachedEuler P c x ∈ (allChart P (.ef c) p).source := by
  have hp : ∃ p : Sphere, (EulerPoint x).2 ∈ (chart p).source := by
    rcases two_chart_cover (EulerPoint x).2 with h | h
    · exact ⟨north, h⟩
    · exact ⟨south, h⟩
  obtain ⟨p, hp⟩ := hp
  refine ⟨p, ?_⟩
  let z : StereoCoordinates := ((EulerPoint x).1, chart p (EulerPoint x).2)
  have hz : C2GlobalSphereVolume.spacetimeStereo p z = EulerPoint x := by
    apply Prod.ext
    · rfl
    · exact (chart p).left_inv hp
  let u : E4 := splitEquiv.symm z
  have hu : u ∈ (allChart P (.ef c) p).target := by
    apply (allChart_target_iff P (.ef c) p u).mpr
    dsimp only [u]
    rw [ContinuousLinearEquiv.apply_symm_apply, hz]
    exact hx
  have hval : allParameter P (.ef c) p u = attachedEuler P c x := by
    change parameter P (.ef c) (C2GlobalSphereVolume.spacetimeStereo p (splitEquiv (splitEquiv.symm z))) =
      parameter P (.ef c) (EulerPoint x)
    rw [ContinuousLinearEquiv.apply_symm_apply, hz]
  rw [← hval]
  simpa only [allChart_inverse] using (allChart P (.ef c) p).map_target hu

/-- **Direct Geodesic ODE Bridge from `GlobalCausalBridges.IsKerrGeodesic` to EF Coordinates:**
Whenever `γ : ℝ → Attached P` satisfies `GlobalCausalBridges.IsKerrGeodesic P γ τ₀ T`, and near
`τ ∈ (τ₀, T)` is represented by a `C²` EF curve `x : ℝ → E4` (`γ =ᶠ[𝓝 τ] attachedEuler P c ∘ x`,
`x τ ∈ eulerRegularSet P`), the curve `x` satisfies the exact 4D EF Levi-Civita geodesic ODE
`IsKerrEFGeodesicAt (chartSign c) P.M P.a x τ` (valid even at poles and horizons!). -/
theorem isKerrGeodesic_implies_EFGeodesic (P : C2KerrCornerAttachment.Parameters)
    {γ : ℝ → Attached P} {τ₀ T : ℝ} (hgeo : IsKerrGeodesic P γ τ₀ T)
    (c : Chart) (x : ℝ → E4) (τ : ℝ) (hτ : τ ∈ Ioo τ₀ T)
    (hx : ContDiffAt ℝ 2 x τ) (hreg : x τ ∈ eulerRegularSet P)
    (heq : γ =ᶠ[𝓝 τ] attachedEuler P c ∘ x) :
    IsKerrEFGeodesicAt (chartSign c) P.M P.a x τ := by
  obtain ⟨p, hmem⟩ := allChart_ef_cover_of_eulerRegular P c (x τ) hreg
  have hγτ : γ τ = attachedEuler P c (x τ) := heq.self_of_nhds
  have hmem_γ : γ τ ∈ (allChart P (.ef c) p).source := hγτ ▸ hmem
  let φ : E4 → E4 := allChart P (.ef c) p ∘ attachedEuler P c
  have hφ_ω : ContDiffAt ℝ ω φ (x τ) :=
    ((allChart_analyticAt P (.ef c) p (attachedEuler P c (x τ)) hmem).comp (x τ)
      (attachedEuler_analyticAt P c (x τ) hreg)).contDiffAt
  have hφ : ContDiffAt ℝ 2 φ (x τ) := hφ_ω.of_le (by simp)
  have hS : 0 < kerrSigmaVal P.a (x τ) := (eulerRegularSet_formula P (x τ)).mp hreg
  have hg₁ : ∀ i j, ContDiffAt ℝ 1 (fun y => fullMetric (chartSign c) P.M P.a y i j) (x τ) :=
    fun i j => (fullMetric_contDiffAt (chartSign c) P.M P.a (x τ) hS i j).of_le (by simp)
  have huτ : φ (x τ) ∈ (allChart P (.ef c) p).target := (allChart P (.ef c) p).map_source hmem
  have hg₂ : ∀ a b, ContDiffAt ℝ 1 (fun z => entry P (.ef c) p z a b) (φ (x τ)) :=
    fun a b => (entry_analyticAt P (.ef c) p (φ (x τ)) huτ a b).contDiffAt
  -- Pullback metric identity on a neighborhood of x τ
  have hmatch : ∀ᶠ y in 𝓝 (x τ), ∀ v w : E4,
      ∑ i, ∑ j, fullMetric (chartSign c) P.M P.a y i j * v i * w j =
        ∑ a, ∑ b, entry P (.ef c) p (φ y) a b * (fderiv ℝ φ y v) a * (fderiv ℝ φ y w) b := by
    have hreg_ev : ∀ᶠ y in 𝓝 (x τ), y ∈ eulerRegularSet P :=
      (eulerRegularSet_open P).mem_nhds hreg
    have hsrc_ev : ∀ᶠ y in 𝓝 (x τ), attachedEuler P c y ∈ (allChart P (.ef c) p).source :=
      (attachedEuler_analyticAt P c (x τ) hreg).continuousAt.eventually
        ((allChart P (.ef c) p).open_source.mem_nhds hmem)
    filter_upwards [hreg_ev, hsrc_ev] with y hy hysrc
    intro v w
    have hytgt : φ y ∈ (allChart P (.ef c) p).target := (allChart P (.ef c) p).map_source hysrc
    have hinv : allParameter P (.ef c) p (φ y) = attachedEuler P c y := by
      simpa only [allChart_inverse] using (allChart P (.ef c) p).left_inv hysrc
    have hcomp_ev : allParameter P (.ef c) p ∘ φ =ᶠ[𝓝 y] attachedEuler P c := by
      filter_upwards [(attachedEuler_analyticAt P c y hy).continuousAt.eventually
          ((allChart P (.ef c) p).open_source.mem_nhds hysrc)] with z hz
      simpa only [allChart_inverse] using (allChart P (.ef c) p).left_inv hz
    have hret := actual_metric_return P (.ef c) p (φ y) hytgt (fderiv ℝ φ y v) (fderiv ℝ φ y w)
    rw [← hret]
    have hmet := attachedEuler_fullMetric_return P c y v w hy
    rw [← hmet]
    -- Rewrite allParameter = attachedEuler using hinv
    have hmd_φ : MDifferentiableAt CoordinateModel CoordinateModel φ y :=
      (((allChart_analyticAt P (.ef c) p (attachedEuler P c y) hysrc).comp y
        (attachedEuler_analyticAt P c y hy)).mdifferentiableAt (by simp))
    have hmd_p : MDifferentiableAt CoordinateModel ProductModel (allParameter P (.ef c) p) (φ y) :=
      (allParameter_analyticAt P (.ef c) p (φ y) hytgt).mdifferentiableAt (by simp)
    have heq_f : ∀ dir : E4,
        allDerivativeEquiv P (.ef c) p (φ y) hytgt (fderiv ℝ φ y dir) =
          mfderiv CoordinateModel ProductModel (allParameter P (.ef c) p ∘ φ) y dir := by
      intro dir
      rw [allDerivativeEquiv_apply, mfderiv_comp_apply y hmd_p hmd_φ dir, mfderiv_eq_fderiv]; rfl
    rw [heq_f v, heq_f w]
    have hmf := Filter.EventuallyEq.mfderiv_eq (I := CoordinateModel) (I' := ProductModel) hcomp_ev
    calc
      metric P (attachedEuler P c y)
          (mfderiv CoordinateModel NativeModel (attachedEuler P c) y v)
          (mfderiv CoordinateModel NativeModel (attachedEuler P c) y w)
        = metric P (allParameter P (.ef c) p (φ y))
            (mfderiv CoordinateModel NativeModel (attachedEuler P c) y v)
            (mfderiv CoordinateModel NativeModel (attachedEuler P c) y w) :=
          metric_congr_point P hinv.symm _ _
      _ = metric P (allParameter P (.ef c) p (φ y))
            (mfderiv CoordinateModel ProductModel (allParameter P (.ef c) p ∘ φ) y v)
            (mfderiv CoordinateModel ProductModel (allParameter P (.ef c) p ∘ φ) y w) := by
          rw [hmf]; rfl
  -- Extract the stereographic first-kind geodesic ODE from IsKerrGeodesic at (.ef c, p)
  have hgeo₂ : ∀ a : Fin 4,
      ∑ b, entry P (.ef c) p (φ (x τ)) a b * deriv (deriv (φ ∘ x)) τ b +
        ∑ k, ∑ d, ((fderiv ℝ (fun z => entry P (.ef c) p z a d) (φ (x τ)) (coordinateVector k) +
                    fderiv ℝ (fun z => entry P (.ef c) p z a k) (φ (x τ)) (coordinateVector d) -
                    fderiv ℝ (fun z => entry P (.ef c) p z k d) (φ (x τ)) (coordinateVector a)) / 2) *
          deriv (φ ∘ x) τ k * deriv (φ ∘ x) τ d = 0 := by
    have hode := hgeo.2.2 τ hτ (.ef c) p hmem_γ
    have hev_u : (fun t => allChart P (.ef c) p (γ t)) =ᶠ[𝓝 τ] φ ∘ x := by
      filter_upwards [heq] with t ht
      exact congrArg (allChart P (.ef c) p) ht
    have hd1 : deriv (fun t => allChart P (.ef c) p (γ t)) =ᶠ[𝓝 τ] deriv (φ ∘ x) :=
      hev_u.deriv
    have hd1τ : deriv (fun t => allChart P (.ef c) p (γ t)) τ = deriv (φ ∘ x) τ :=
      hd1.self_of_nhds
    have hd2τ : deriv (deriv (fun t => allChart P (.ef c) p (γ t))) τ = deriv (deriv (φ ∘ x)) τ :=
      hd1.deriv_eq
    have hu_eq : allChart P (.ef c) p (γ τ) = φ (x τ) := hev_u.self_of_nhds
    intro a
    -- Pair the zero vector hode with allDerivativeEquiv (coordinateVector a)
    have hpair0 := congrArg
      (fun V => metric P (allParameter P (.ef c) p (allChart P (.ef c) p (γ τ))) V
        (allDerivativeEquiv P (.ef c) p (allChart P (.ef c) p (γ τ))
          ((allChart P (.ef c) p).map_source hmem_γ) (coordinateVector a)))
      hode
    change metricBilin P _ (_ + _) _ = metricBilin P _ 0 _ at hpair0
    simp only [map_add, map_zero, LinearMap.add_apply, LinearMap.zero_apply] at hpair0
    change metric P _ _ _ + metric P _ _ _ = 0 at hpair0
    have hterm1 :
        metric P (allParameter P (.ef c) p (allChart P (.ef c) p (γ τ)))
          (allDerivativeEquiv P (.ef c) p (allChart P (.ef c) p (γ τ))
            ((allChart P (.ef c) p).map_source hmem_γ)
            (deriv (deriv (fun t => allChart P (.ef c) p (γ t))) τ))
          (allDerivativeEquiv P (.ef c) p (allChart P (.ef c) p (γ τ))
            ((allChart P (.ef c) p).map_source hmem_γ) (coordinateVector a)) =
        ∑ b, entry P (.ef c) p (allChart P (.ef c) p (γ τ)) a b *
          deriv (deriv (fun t => allChart P (.ef c) p (γ t))) τ b := by
      rw [actual_metric_return P (.ef c) p _ _ _ _]
      simp only [coordinateVector, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      apply Finset.sum_congr rfl; intro b _
      rw [entry_symmetric P (.ef c) p _ b a]
    have hterm2 :
        metric P (allParameter P (.ef c) p (allChart P (.ef c) p (γ τ)))
          (correction P (.ef c) p (allChart P (.ef c) p (γ τ))
            ((allChart P (.ef c) p).map_source hmem_γ)
            (deriv (fun t => allChart P (.ef c) p (γ t)) τ)
            (deriv (fun t => allChart P (.ef c) p (γ t)) τ))
          (allDerivativeEquiv P (.ef c) p (allChart P (.ef c) p (γ τ))
            ((allChart P (.ef c) p).map_source hmem_γ) (coordinateVector a)) =
        ∑ k, ∑ d, firstKind P (.ef c) p (allChart P (.ef c) p (γ τ)) a k d *
          deriv (fun t => allChart P (.ef c) p (γ t)) τ k *
          deriv (fun t => allChart P (.ef c) p (γ t)) τ d := by
      unfold correction
      have hbil : ∀ (z : Attached P) (s : Finset (Fin 4)) (f : Fin 4 → GlobalNative P z)
          (Z : GlobalNative P z), metric P z (∑ i ∈ s, f i) Z = ∑ i ∈ s, metric P z (f i) Z := by
        intro z s f Z
        change metricBilin P z (∑ i ∈ s, f i) Z = _
        simp [map_sum, LinearMap.sum_apply]
      rw [hbil]
      apply Finset.sum_congr rfl; intro k _
      rw [hbil]
      apply Finset.sum_congr rfl; intro d _
      have hsm : metric P _ ((deriv (fun t => allChart P (.ef c) p (γ t)) τ k *
            deriv (fun t => allChart P (.ef c) p (γ t)) τ d) •
            nativeCoefficient P (.ef c) p (allChart P (.ef c) p (γ τ))
              ((allChart P (.ef c) p).map_source hmem_γ) k d)
            (allDerivativeEquiv P (.ef c) p (allChart P (.ef c) p (γ τ))
              ((allChart P (.ef c) p).map_source hmem_γ) (coordinateVector a)) =
          (deriv (fun t => allChart P (.ef c) p (γ t)) τ k *
            deriv (fun t => allChart P (.ef c) p (γ t)) τ d) *
          metric P _ (nativeCoefficient P (.ef c) p (allChart P (.ef c) p (γ τ))
              ((allChart P (.ef c) p).map_source hmem_γ) k d)
            (allDerivativeEquiv P (.ef c) p (allChart P (.ef c) p (γ τ))
              ((allChart P (.ef c) p).map_source hmem_γ) (coordinateVector a)) := by
        change metricBilin P _ (_ • _) _ = _
        simp [smul_eq_mul]
      rw [hsm, nativeCoefficient_pairing]
      simp only [coordinateVector, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    rw [hterm1, hterm2, hd1τ, hd2τ, hu_eq] at hpair0
    simpa [firstKind] using hpair0
  have hres := euler_lagrange_geodesic_pullback
    (fullMetric (chartSign c) P.M P.a) (entry P (.ef c) p) φ x τ
    (entry_symmetric P (.ef c) p)
    hφ hx hg₁ hg₂ hmatch hgeo₂
  intro σ
  have hσ := hres σ
  have hjet : ∀ k i j : Fin 4,
      fderiv ℝ (fun y => fullMetric (chartSign c) P.M P.a y i j) (x τ) (coordinateVector k) =
        actualFirstJet (chartSign c) P.M P.a (x τ) k i j := by
    intro k i j
    exact (C2KerrNativeFieldMetricCompatibility.coordinateD_fderiv
      (fun y => fullMetric (chartSign c) P.M P.a y i j) (x τ)
      ((hg₁ i j).differentiableAt (by simp)) k).symm
  simp_rw [hjet] at hσ
  exact hσ

/-- **Local Existence of a `C²` Euler Coordinate Lift for Any Regular Nonpolar Kerr Geodesic:**
At any interior point `τ ∈ (τ₀, T)` where `γ τ = attachedEuler P c x₀` (`x₀ ∈ eulerRegularSet P`,
`sin(x₀ 2) ≠ 0`), `x := attachedEulerInverse P c x₀ hsn ∘ γ` is `C²` at `τ`, lifts `γ` near `τ`,
and satisfies the EF geodesic ODE `IsKerrEFGeodesicAt (chartSign c) P.M P.a x τ`. -/
theorem isKerrGeodesic_exists_euler_lift (P : C2KerrCornerAttachment.Parameters)
    {γ : ℝ → Attached P} {τ₀ T : ℝ} (hgeo : IsKerrGeodesic P γ τ₀ T)
    (c : Chart) (x₀ : E4) (τ : ℝ) (hτ : τ ∈ Ioo τ₀ T)
    (hreg : x₀ ∈ eulerRegularSet P) (hsn : Real.sin (x₀ 2) ≠ 0)
    (hγτ : γ τ = attachedEuler P c x₀) :
    let x : ℝ → E4 := attachedEulerInverse P c x₀ hsn ∘ γ
    ContDiffAt ℝ 2 x τ ∧ x τ = x₀ ∧ γ =ᶠ[𝓝 τ] attachedEuler P c ∘ x ∧
      IsKerrEFGeodesicAt (chartSign c) P.M P.a x τ := by
  intro x
  have hγ_c2 : ContMDiffAt 𝓘(ℝ, ℝ) ProductModel 2 γ τ :=
    hgeo.2.1.contMDiffAt (isOpen_Ioo.mem_nhds hτ)
  have hinv_c2 : ContMDiffAt ProductModel CoordinateModel 2
      (attachedEulerInverse P c x₀ hsn) (γ τ) := by
    rw [hγτ]
    exact (attachedEulerInverse_analyticAt P c x₀ hreg hsn).of_le (by simp)
  have hx_c2 : ContDiffAt ℝ 2 x τ := (hinv_c2.comp τ hγ_c2).contDiffAt
  have hxτ : x τ = x₀ := by
    change attachedEulerInverse P c x₀ hsn (γ τ) = x₀
    rw [hγτ]
    exact attachedEulerInverse_value P c x₀ hreg hsn
  have hright : attachedEuler P c ∘ attachedEulerInverse P c x₀ hsn =ᶠ[𝓝 (γ τ)] id := by
    rw [hγτ]; exact attachedEulerInverse_right P c x₀ hreg hsn
  have heq : γ =ᶠ[𝓝 τ] attachedEuler P c ∘ x := by
    filter_upwards [hγ_c2.continuousAt.eventually hright] with t ht
    exact ht.symm
  have hreg_x : x τ ∈ eulerRegularSet P := hxτ.symm ▸ hreg
  exact ⟨hx_c2, hxτ, heq, isKerrGeodesic_implies_EFGeodesic P hgeo c x τ hτ hx_c2 hreg_x heq⟩

/-- **Global Mass-Shell Conservation on ALL of `Attached P` (Every EF & Corner Chart, Including Poles):**
For ANY `IsKerrGeodesic P γ τ₀ T` and EVERY interior parameter `τ ∈ (τ₀, T)`,
`d/dτ [-g(γ'(τ), γ'(τ))] = 0`. -/
theorem isKerrGeodesic_massShell_deriv_eq_zero (P : C2KerrCornerAttachment.Parameters)
    {γ : ℝ → Attached P} {τ₀ T : ℝ} (hgeo : IsKerrGeodesic P γ τ₀ T)
    (τ : ℝ) (hτ : τ ∈ Ioo τ₀ T) :
    deriv (fun t => -metric P (γ t)
      (mfderiv 𝓘(ℝ, ℝ) ProductModel γ t 1) (mfderiv 𝓘(ℝ, ℝ) ProductModel γ t 1)) τ = 0 := by
  obtain ⟨a, p, u₀, hu₀, hq₀⟩ := all_point_parameter_cover P (γ τ)
  have hmem : γ τ ∈ (allChart P a p).source := by
    rw [← hq₀]; simpa only [allChart_inverse] using (allChart P a p).map_target hu₀
  let u : ℝ → E4 := fun t => allChart P a p (γ t)
  have hγ_c2 : ContMDiffAt 𝓘(ℝ, ℝ) ProductModel 2 γ τ :=
    hgeo.2.1.contMDiffAt (isOpen_Ioo.mem_nhds hτ)
  have hu_c2 : ContDiffAt ℝ 2 u τ :=
    (((allChart_analyticAt P a p (γ τ) hmem).of_le (by simp)).comp τ hγ_c2).contDiffAt
  have hu1 : HasDerivAt u (deriv u τ) τ := (hu_c2.differentiableAt (by simp)).hasDerivAt
  have hdu_diff : DifferentiableAt ℝ (deriv u) τ := contDiffAt_two_deriv_differentiableAt hu_c2
  have hu2 : HasDerivAt (deriv u) (deriv (deriv u) τ) τ := hdu_diff.hasDerivAt
  have hms_ev : (fun t => -metric P (γ t)
      (mfderiv 𝓘(ℝ, ℝ) ProductModel γ t 1) (mfderiv 𝓘(ℝ, ℝ) ProductModel γ t 1)) =ᶠ[𝓝 τ]
      (fun t => -(∑ i, ∑ j, entry P a p (u t) i j * deriv u t i * deriv u t j)) := by
    have hopen : ∀ᶠ t in 𝓝 τ, γ t ∈ (allChart P a p).source :=
      hγ_c2.continuousAt.eventually ((allChart P a p).open_source.mem_nhds hmem)
    have hγ_diff_ev : ∀ᶠ t in 𝓝 τ, MDifferentiableAt 𝓘(ℝ, ℝ) ProductModel γ t := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht
      exact (hgeo.2.1.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp)
    filter_upwards [hopen, hγ_diff_ev] with t ht hdt
    have hut : u t ∈ (allChart P a p).target := (allChart P a p).map_source ht
    have hinv : allParameter P a p (u t) = γ t := by
      simpa only [allChart_inverse] using (allChart P a p).left_inv ht
    have hcomp : allParameter P a p ∘ u =ᶠ[𝓝 t] γ := by
      filter_upwards [hdt.continuousAt.eventually ((allChart P a p).open_source.mem_nhds ht)] with s hs
      simpa only [allChart_inverse] using (allChart P a p).left_inv hs
    have hdu_md : MDifferentiableAt 𝓘(ℝ, ℝ) CoordinateModel u t :=
      ((allChart_analyticAt P a p (γ t) ht).mdifferentiableAt (by simp)).comp t hdt
    have hmp_md : MDifferentiableAt CoordinateModel ProductModel (allParameter P a p) (u t) :=
      (allParameter_analyticAt P a p (u t) hut).mdifferentiableAt (by simp)
    have htan : allDerivativeEquiv P a p (u t) hut (deriv u t) =
        mfderiv 𝓘(ℝ, ℝ) ProductModel (allParameter P a p ∘ u) t 1 := by
      rw [allDerivativeEquiv_apply, mfderiv_comp_apply t hmp_md hdu_md 1, mfderiv_eq_fderiv]
      change mfderiv CoordinateModel ProductModel (allParameter P a p) (u t) (deriv u t) =
        mfderiv CoordinateModel ProductModel (allParameter P a p) (u t) (fderiv ℝ u t 1)
      rw [fderiv_apply_one_eq_deriv]
    have hmf := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := ProductModel) hcomp
    congr 1
    rw [← actual_metric_return P a p (u t) hut (deriv u t) (deriv u t), htan]
    calc
      metric P (γ t) (mfderiv 𝓘(ℝ, ℝ) ProductModel γ t 1) (mfderiv 𝓘(ℝ, ℝ) ProductModel γ t 1)
        = metric P (allParameter P a p (u t))
            (mfderiv 𝓘(ℝ, ℝ) ProductModel γ t 1) (mfderiv 𝓘(ℝ, ℝ) ProductModel γ t 1) :=
          metric_congr_point P hinv.symm _ _
      _ = metric P (allParameter P a p (u t))
            (mfderiv 𝓘(ℝ, ℝ) ProductModel (allParameter P a p ∘ u) t 1)
            (mfderiv 𝓘(ℝ, ℝ) ProductModel (allParameter P a p ∘ u) t 1) := by
          rw [hmf]; rfl
  rw [hms_ev.deriv_eq]
  have hgt : u τ ∈ (allChart P a p).target := (allChart P a p).map_source hmem
  have hderiv : HasDerivAt
      (fun t => -(∑ i, ∑ j, entry P a p (u t) i j * deriv u t i * deriv u t j))
      (-(∑ i, ∑ j,
        ((fderiv ℝ (fun z => entry P a p z i j) (u τ) (deriv u τ) * deriv u τ i +
          entry P a p (u τ) i j * deriv (deriv u) τ i) * deriv u τ j +
         entry P a p (u τ) i j * deriv u τ i * deriv (deriv u) τ j))) τ := by
    refine HasDerivAt.fun_neg (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_)
    have hg : HasDerivAt (fun t => entry P a p (u t) i j)
        (fderiv ℝ (fun z => entry P a p z i j) (u τ) (deriv u τ)) τ :=
      (entry_analyticAt P a p (u τ) hgt i j).differentiableAt.hasFDerivAt.comp_hasDerivAt τ hu1
    have hdi : HasDerivAt (fun t => deriv u t i) (deriv (deriv u) τ i) τ := hasDerivAt_coord hu2 i
    have hdj : HasDerivAt (fun t => deriv u t j) (deriv (deriv u) τ j) τ := hasDerivAt_coord hu2 j
    exact (hg.fun_mul hdi).fun_mul hdj
  rw [hderiv.deriv]
  -- Reduce to -2 * ∑ i, u'(τ) i * (∑ j, entry i j u'' j + ∑ b d, firstKind i b d u' b u' d) = 0
  have hode := hgeo.2.2 τ hτ a p hmem
  have hgeo_i : ∀ i : Fin 4,
      ∑ j, entry P a p (u τ) i j * deriv (deriv u) τ j +
        ∑ b, ∑ d, firstKind P a p (u τ) i b d * deriv u τ b * deriv u τ d = 0 := by
    intro i
    have hpair0 := congrArg
      (fun V => metric P (allParameter P a p (u τ)) V
        (allDerivativeEquiv P a p (u τ) hgt (coordinateVector i)))
      hode
    change metricBilin P _ (_ + _) _ = metricBilin P _ 0 _ at hpair0
    simp only [map_add, map_zero, LinearMap.add_apply, LinearMap.zero_apply] at hpair0
    change metric P _ _ _ + metric P _ _ _ = 0 at hpair0
    have ht1 :
        metric P (allParameter P a p (u τ))
          (allDerivativeEquiv P a p (u τ) hgt (deriv (deriv u) τ))
          (allDerivativeEquiv P a p (u τ) hgt (coordinateVector i)) =
        ∑ j, entry P a p (u τ) i j * deriv (deriv u) τ j := by
      rw [actual_metric_return P a p (u τ) hgt]
      simp only [coordinateVector, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      apply Finset.sum_congr rfl; intro j _
      rw [entry_symmetric P a p _ j i]
    have ht2 :
        metric P (allParameter P a p (u τ))
          (correction P a p (u τ) hgt (deriv u τ) (deriv u τ))
          (allDerivativeEquiv P a p (u τ) hgt (coordinateVector i)) =
        ∑ b, ∑ d, firstKind P a p (u τ) i b d * deriv u τ b * deriv u τ d := by
      unfold correction
      have hbil : ∀ (z : Attached P) (s : Finset (Fin 4)) (f : Fin 4 → GlobalNative P z)
          (Z : GlobalNative P z), metric P z (∑ k ∈ s, f k) Z = ∑ k ∈ s, metric P z (f k) Z := by
        intro z s f Z; change metricBilin P z (∑ k ∈ s, f k) Z = _; simp [map_sum, LinearMap.sum_apply]
      rw [hbil]; apply Finset.sum_congr rfl; intro b _
      rw [hbil]; apply Finset.sum_congr rfl; intro d _
      have hsm : metric P _ ((deriv u τ b * deriv u τ d) • nativeCoefficient P a p (u τ) hgt b d)
            (allDerivativeEquiv P a p (u τ) hgt (coordinateVector i)) =
          (deriv u τ b * deriv u τ d) *
          metric P _ (nativeCoefficient P a p (u τ) hgt b d)
            (allDerivativeEquiv P a p (u τ) hgt (coordinateVector i)) := by
        change metricBilin P _ (_ • _) _ = _; simp [smul_eq_mul]
      rw [hsm, nativeCoefficient_pairing]
      simp only [coordinateVector, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    rw [ht1, ht2] at hpair0
    exact hpair0
  have hsum2 :
      (∑ i, ∑ j,
        ((fderiv ℝ (fun z => entry P a p z i j) (u τ) (deriv u τ) * deriv u τ i +
          entry P a p (u τ) i j * deriv (deriv u) τ i) * deriv u τ j +
         entry P a p (u τ) i j * deriv u τ i * deriv (deriv u) τ j)) =
      2 * ∑ i, deriv u τ i *
        (∑ j, entry P a p (u τ) i j * deriv (deriv u) τ j +
         ∑ b, ∑ d, firstKind P a p (u τ) i b d * deriv u τ b * deriv u τ d) := by
    have hacc :
        (∑ i, ∑ j, entry P a p (u τ) i j * deriv (deriv u) τ i * deriv u τ j) =
        ∑ i, ∑ j, entry P a p (u τ) i j * deriv u τ i * deriv (deriv u) τ j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [entry_symmetric P a p _ j i]; ring
    have hdg :
        (∑ i, ∑ j, fderiv ℝ (fun z => entry P a p z i j) (u τ) (deriv u τ) * deriv u τ i * deriv u τ j) =
        2 * ∑ i, ∑ b, ∑ d, firstKind P a p (u τ) i b d * deriv u τ i * deriv u τ b * deriv u τ d := by
      simp_rw [fderiv_apply_eq_sum_coords (deriv u τ), Finset.sum_mul]
      have hfk : ∀ i b d : Fin 4,
          firstKind P a p (u τ) i b d =
            (fderiv ℝ (fun z => entry P a p z i d) (u τ) (coordinateVector b) +
             fderiv ℝ (fun z => entry P a p z i b) (u τ) (coordinateVector d) -
             fderiv ℝ (fun z => entry P a p z b d) (u τ) (coordinateVector i)) / 2 := fun _ _ _ => rfl
      simp_rw [hfk]
      have hs1 : (∑ i, ∑ b, ∑ d, fderiv ℝ (fun z => entry P a p z i d) (u τ) (coordinateVector b) *
          deriv u τ i * deriv u τ b * deriv u τ d) =
          ∑ i, ∑ j, ∑ c, fderiv ℝ (fun z => entry P a p z i j) (u τ) (coordinateVector c) *
            deriv u τ c * deriv u τ i * deriv u τ j := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro c _; ring
      have hs2 : (∑ i, ∑ b, ∑ d, fderiv ℝ (fun z => entry P a p z i b) (u τ) (coordinateVector d) *
          deriv u τ i * deriv u τ b * deriv u τ d) =
          ∑ i, ∑ j, ∑ c, fderiv ℝ (fun z => entry P a p z i j) (u τ) (coordinateVector c) *
            deriv u τ c * deriv u τ i * deriv u τ j := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro c _; ring
      have hs3 : (∑ i, ∑ b, ∑ d, fderiv ℝ (fun z => entry P a p z b d) (u τ) (coordinateVector i) *
          deriv u τ i * deriv u τ b * deriv u τ d) =
          ∑ i, ∑ j, ∑ c, fderiv ℝ (fun z => entry P a p z i j) (u τ) (coordinateVector c) *
            deriv u τ c * deriv u τ i * deriv u τ j := by
        calc
          ∑ i, ∑ b, ∑ d, fderiv ℝ (fun z => entry P a p z b d) (u τ) (coordinateVector i) *
              deriv u τ i * deriv u τ b * deriv u τ d
            = ∑ b, ∑ i, ∑ d, fderiv ℝ (fun z => entry P a p z b d) (u τ) (coordinateVector i) *
                deriv u τ i * deriv u τ b * deriv u τ d := Finset.sum_comm
          _ = ∑ b, ∑ d, ∑ i, fderiv ℝ (fun z => entry P a p z b d) (u τ) (coordinateVector i) *
                deriv u τ i * deriv u τ b * deriv u τ d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _
              apply Finset.sum_congr rfl; intro c _; ring
      have hexp :
          2 * (∑ i, ∑ b, ∑ d, ((fderiv ℝ (fun z => entry P a p z i d) (u τ) (coordinateVector b) +
              fderiv ℝ (fun z => entry P a p z i b) (u τ) (coordinateVector d) -
              fderiv ℝ (fun z => entry P a p z b d) (u τ) (coordinateVector i)) / 2) *
            deriv u τ i * deriv u τ b * deriv u τ d) =
          (∑ i, ∑ b, ∑ d, fderiv ℝ (fun z => entry P a p z i d) (u τ) (coordinateVector b) *
            deriv u τ i * deriv u τ b * deriv u τ d) +
          (∑ i, ∑ b, ∑ d, fderiv ℝ (fun z => entry P a p z i b) (u τ) (coordinateVector d) *
            deriv u τ i * deriv u τ b * deriv u τ d) -
          (∑ i, ∑ b, ∑ d, fderiv ℝ (fun z => entry P a p z b d) (u τ) (coordinateVector i) *
            deriv u τ i * deriv u τ b * deriv u τ d) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro d _; ring
      rw [hexp, hs1, hs2, hs3]; ring
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hacc, hdg]
    simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    have hfin : (∑ i, ∑ b, ∑ d, 2 * (deriv u τ i * (firstKind P a p (u τ) i b d * deriv u τ b * deriv u τ d))) =
        ∑ i, ∑ b, ∑ d, 2 * (firstKind P a p (u τ) i b d * deriv u τ i * deriv u τ b * deriv u τ d) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro d _; ring
    have hfin2 : (∑ i, ∑ j, 2 * (deriv u τ i * (entry P a p (u τ) i j * deriv (deriv u) τ j))) =
        2 * ∑ i, ∑ j, entry P a p (u τ) i j * deriv u τ i * deriv (deriv u) τ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hfin, hfin2]; ring
  rw [hsum2]
  have hzero : ∑ i, deriv u τ i *
      (∑ j, entry P a p (u τ) i j * deriv (deriv u) τ j +
       ∑ b, ∑ d, firstKind P a p (u τ) i b d * deriv u τ b * deriv u τ d) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hgeo_i i, mul_zero]
  rw [hzero]; ring

/-! #### Five Conserved Quantities along Smooth 4D Kerr Geodesics (`μ, E, L_z, K_c, Q`) -/

/-- Mass-shell `μ(τ) = -g(x'(τ), x'(τ))` along an EF curve `x : ℝ → E4`. -/
def geodesicMassShell (s M a : ℝ) (x : ℝ → E4) (τ : ℝ) : ℝ :=
  -(∑ μ, ∑ ν, fullMetric s M a (x τ) μ ν * deriv x τ μ * deriv x τ ν)

/-- Killing energy `E(τ) = -g(∂_v, x'(τ))` along an EF curve `x : ℝ → E4`. -/
def geodesicEnergy (s M a : ℝ) (x : ℝ → E4) (τ : ℝ) : ℝ :=
  -(∑ ν, fullMetric s M a (x τ) 0 ν * deriv x τ ν)

/-- Axial Killing angular momentum `L_z(τ) = g(∂_φ, x'(τ))` along an EF curve `x : ℝ → E4`. -/
def geodesicAngularMomentum (s M a : ℝ) (x : ℝ → E4) (τ : ℝ) : ℝ :=
  ∑ ν, fullMetric s M a (x τ) 3 ν * deriv x τ ν

/-- Carter constant `K_c(τ) = K_{μ ν}(x τ) x'^μ(τ) x'^ν(τ)` along an EF curve `x : ℝ → E4`. -/
def geodesicCarterConstant (s M a : ℝ) (x : ℝ → E4) (τ : ℝ) : ℝ :=
  ∑ μ, ∑ ν, carterCoordTensor s M a (x τ) μ ν * deriv x τ μ * deriv x τ ν

/-- Reduced Carter constant `Q(τ) = K_c(τ) - (L_z(τ) - a E(τ))²`. -/
def geodesicCarterQ (s M a : ℝ) (x : ℝ → E4) (τ : ℝ) : ℝ :=
  geodesicCarterConstant s M a x τ -
    (geodesicAngularMomentum s M a x τ - a * geodesicEnergy s M a x τ) ^ 2

private lemma hasDerivAt_coord_metric_along_curve (s M a : ℝ) (x : ℝ → E4) (τ : ℝ)
    (hx : ContDiffAt ℝ 2 x τ) (hS : 0 < kerrSigmaVal a (x τ)) (i j : Fin 4) :
    HasDerivAt (fun t => fullMetric s M a (x t) i j)
      (∑ ρ, actualFirstJet s M a (x τ) ρ i j * deriv x τ ρ) τ := by
  have hg := (fullMetric_contDiffAt s M a (x τ) hS i j).differentiableAt (by simp)
  have hx1 : HasDerivAt x (deriv x τ) τ := (hx.differentiableAt (by simp)).hasDerivAt
  have h := hg.hasFDerivAt.comp_hasDerivAt τ hx1
  refine h.congr_deriv ?_
  rw [fderiv_apply_eq_sum_coords (deriv x τ)]
  apply Finset.sum_congr rfl; intro ρ _
  rw [← C2KerrNativeFieldMetricCompatibility.coordinateD_fderiv
    (fun y => fullMetric s M a y i j) (x τ) hg ρ]
  rfl

private lemma hasDerivAt_deriv_coord {x : ℝ → E4} {τ : ℝ} (hx : ContDiffAt ℝ 2 x τ) (i : Fin 4) :
    HasDerivAt (fun t => deriv x t i) (deriv (deriv x) τ i) τ :=
  hasDerivAt_coord (contDiffAt_two_deriv_differentiableAt hx).hasDerivAt i

/-- **Conservation of Mass-Shell (`dμ/dτ = 0`) along any smooth EF Kerr geodesic** (valid on ALL
of `Σ > 0`, including poles and horizons). -/
theorem geodesicMassShell_deriv_eq_zero (s M a : ℝ) (x : ℝ → E4) (τ : ℝ)
    (hx : ContDiffAt ℝ 2 x τ) (hS : 0 < kerrSigmaVal a (x τ))
    (hgeo : IsKerrEFGeodesicAt s M a x τ) :
    HasDerivAt (geodesicMassShell s M a x) 0 τ ∧ deriv (geodesicMassShell s M a x) τ = 0 := by
  have hd : HasDerivAt (geodesicMassShell s M a x)
      (-(∑ μ, ∑ ν,
        (((∑ ρ, actualFirstJet s M a (x τ) ρ μ ν * deriv x τ ρ) * deriv x τ μ +
          fullMetric s M a (x τ) μ ν * deriv (deriv x) τ μ) * deriv x τ ν +
         fullMetric s M a (x τ) μ ν * deriv x τ μ * deriv (deriv x) τ ν))) τ := by
    unfold geodesicMassShell
    refine HasDerivAt.fun_neg (HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ => ?_)
    exact ((hasDerivAt_coord_metric_along_curve s M a x τ hx hS μ ν).fun_mul
      (hasDerivAt_deriv_coord hx μ)).fun_mul (hasDerivAt_deriv_coord hx ν)
  have hval :
      -(∑ μ, ∑ ν,
        (((∑ ρ, actualFirstJet s M a (x τ) ρ μ ν * deriv x τ ρ) * deriv x τ μ +
          fullMetric s M a (x τ) μ ν * deriv (deriv x) τ μ) * deriv x τ ν +
         fullMetric s M a (x τ) μ ν * deriv x τ μ * deriv (deriv x) τ ν)) = 0 := by
    have hacc :
        (∑ μ, ∑ ν, fullMetric s M a (x τ) μ ν * deriv (deriv x) τ μ * deriv x τ ν) =
        ∑ μ, ∑ ν, fullMetric s M a (x τ) μ ν * deriv x τ μ * deriv (deriv x) τ ν := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro μ _
      apply Finset.sum_congr rfl; intro ν _
      rw [fullMetric_symmetric s M a (x τ) ν μ]; ring
    have hdg :
        (∑ μ, ∑ ν, (∑ ρ, actualFirstJet s M a (x τ) ρ μ ν * deriv x τ ρ) * deriv x τ μ * deriv x τ ν) =
        2 * ∑ σ, deriv x τ σ * ∑ μ, ∑ ν, actualFirstKind s M a (x τ) σ μ ν * deriv x τ μ * deriv x τ ν := by
      simp_rw [Finset.sum_mul]
      have h1 : (∑ σ, ∑ μ, ∑ ν, actualFirstJet s M a (x τ) μ σ ν * deriv x τ σ * deriv x τ μ * deriv x τ ν) =
          ∑ μ, ∑ ν, ∑ ρ, actualFirstJet s M a (x τ) ρ μ ν * deriv x τ ρ * deriv x τ μ * deriv x τ ν := by
        apply Finset.sum_congr rfl; intro μ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro ν _
        apply Finset.sum_congr rfl; intro ρ _; ring
      have h2 : (∑ σ, ∑ μ, ∑ ν, actualFirstJet s M a (x τ) ν σ μ * deriv x τ σ * deriv x τ μ * deriv x τ ν) =
          ∑ μ, ∑ ν, ∑ ρ, actualFirstJet s M a (x τ) ρ μ ν * deriv x τ ρ * deriv x τ μ * deriv x τ ν := by
        apply Finset.sum_congr rfl; intro μ _
        apply Finset.sum_congr rfl; intro ν _
        apply Finset.sum_congr rfl; intro ρ _; ring
      have h3 : (∑ σ, ∑ μ, ∑ ν, actualFirstJet s M a (x τ) σ μ ν * deriv x τ σ * deriv x τ μ * deriv x τ ν) =
          ∑ μ, ∑ ν, ∑ ρ, actualFirstJet s M a (x τ) ρ μ ν * deriv x τ ρ * deriv x τ μ * deriv x τ ν := by
        calc
          ∑ σ, ∑ μ, ∑ ν, actualFirstJet s M a (x τ) σ μ ν * deriv x τ σ * deriv x τ μ * deriv x τ ν
            = ∑ μ, ∑ σ, ∑ ν, actualFirstJet s M a (x τ) σ μ ν * deriv x τ σ * deriv x τ μ * deriv x τ ν :=
              Finset.sum_comm
          _ = ∑ μ, ∑ ν, ∑ σ, actualFirstJet s M a (x τ) σ μ ν * deriv x τ σ * deriv x τ μ * deriv x τ ν :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro μ _
              apply Finset.sum_congr rfl; intro ν _
              apply Finset.sum_congr rfl; intro ρ _; ring
      have hexp :
          2 * ∑ σ, deriv x τ σ * ∑ μ, ∑ ν, actualFirstKind s M a (x τ) σ μ ν * deriv x τ μ * deriv x τ ν =
          (∑ σ, ∑ μ, ∑ ν, actualFirstJet s M a (x τ) μ σ ν * deriv x τ σ * deriv x τ μ * deriv x τ ν) +
          (∑ σ, ∑ μ, ∑ ν, actualFirstJet s M a (x τ) ν σ μ * deriv x τ σ * deriv x τ μ * deriv x τ ν) -
          (∑ σ, ∑ μ, ∑ ν, actualFirstJet s M a (x τ) σ μ ν * deriv x τ σ * deriv x τ μ * deriv x τ ν) := by
        unfold actualFirstKind
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro σ _
        apply Finset.sum_congr rfl; intro μ _
        apply Finset.sum_congr rfl; intro ν _; ring
      rw [hexp, h1, h2, h3]; ring
    have hzero : ∑ σ, deriv x τ σ *
        (∑ lam, fullMetric s M a (x τ) σ lam * deriv (deriv x) τ lam +
         ∑ μ, ∑ ν, actualFirstKind s M a (x τ) σ μ ν * deriv x τ μ * deriv x τ ν) = 0 :=
      Finset.sum_eq_zero fun σ _ => by rw [hgeo σ, mul_zero]
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hacc, hdg]
    simp_rw [mul_add, Finset.sum_add_distrib] at hzero
    have hacc2 : (∑ μ, ∑ ν, fullMetric s M a (x τ) μ ν * deriv x τ μ * deriv (deriv x) τ ν) =
        ∑ σ, deriv x τ σ * ∑ lam, fullMetric s M a (x τ) σ lam * deriv (deriv x) τ lam := by
      apply Finset.sum_congr rfl; intro σ _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro lam _; ring
    rw [hacc2]
    linarith
  have hd0 := hd.congr_deriv hval
  exact ⟨hd0, hd0.deriv⟩

private lemma geodesic_killing_momentum_deriv_eq_zero (s M a : ℝ) (x : ℝ → E4) (τ : ℝ)
    (k : Fin 4) (hk : k = 0 ∨ k = 3)
    (hx : ContDiffAt ℝ 2 x τ) (hS : 0 < kerrSigmaVal a (x τ))
    (hgeo : IsKerrEFGeodesicAt s M a x τ) :
    HasDerivAt (fun t => ∑ ν, fullMetric s M a (x t) k ν * deriv x t ν) 0 τ := by
  have hd : HasDerivAt (fun t => ∑ ν, fullMetric s M a (x t) k ν * deriv x t ν)
      (∑ ν, ((∑ ρ, actualFirstJet s M a (x τ) ρ k ν * deriv x τ ρ) * deriv x τ ν +
             fullMetric s M a (x τ) k ν * deriv (deriv x) τ ν)) τ := by
    refine HasDerivAt.fun_sum fun ν _ => ?_
    exact (hasDerivAt_coord_metric_along_curve s M a x τ hx hS k ν).fun_mul
      (hasDerivAt_deriv_coord hx ν)
  refine hd.congr_deriv ?_
  have h1 : (∑ ν, (∑ ρ, actualFirstJet s M a (x τ) ρ k ν * deriv x τ ρ) * deriv x τ ν) =
      ∑ μ, ∑ ν, actualFirstKind s M a (x τ) k μ ν * deriv x τ μ * deriv x τ ν := by
    simp_rw [Finset.sum_mul]
    have hA : (∑ ν, ∑ ρ, actualFirstJet s M a (x τ) ρ k ν * deriv x τ ρ * deriv x τ ν) =
        ∑ μ, ∑ ν, actualFirstJet s M a (x τ) μ k ν * deriv x τ μ * deriv x τ ν := Finset.sum_comm
    have hB : (∑ μ, ∑ ν, actualFirstJet s M a (x τ) μ k ν * deriv x τ μ * deriv x τ ν) =
        ∑ μ, ∑ ν, actualFirstJet s M a (x τ) ν k μ * deriv x τ μ * deriv x τ ν := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro μ _
      apply Finset.sum_congr rfl; intro ν _; ring
    unfold actualFirstKind
    simp_rw [actualFirstJet_zero_of_killing_coord s M a (x τ) k hk]
    calc
      ∑ ν, ∑ ρ, actualFirstJet s M a (x τ) ρ k ν * deriv x τ ρ * deriv x τ ν
        = (1 / 2 : ℝ) * (∑ μ, ∑ ν, actualFirstJet s M a (x τ) μ k ν * deriv x τ μ * deriv x τ ν) +
          (1 / 2 : ℝ) * (∑ μ, ∑ ν, actualFirstJet s M a (x τ) ν k μ * deriv x τ μ * deriv x τ ν) := by
          rw [hA, ← hB]; ring
      _ = _ := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro μ _
          apply Finset.sum_congr rfl; intro ν _; ring
  rw [Finset.sum_add_distrib, h1, add_comm]
  exact hgeo k

/-- **Conservation of Killing Energy (`dE/dτ = 0`) along any smooth EF Kerr geodesic** (valid on
ALL of `Σ > 0`, including poles and horizons). -/
theorem geodesicEnergy_deriv_eq_zero (s M a : ℝ) (x : ℝ → E4) (τ : ℝ)
    (hx : ContDiffAt ℝ 2 x τ) (hS : 0 < kerrSigmaVal a (x τ))
    (hgeo : IsKerrEFGeodesicAt s M a x τ) :
    HasDerivAt (geodesicEnergy s M a x) 0 τ ∧ deriv (geodesicEnergy s M a x) τ = 0 := by
  have hd := (geodesic_killing_momentum_deriv_eq_zero s M a x τ 0 (Or.inl rfl) hx hS hgeo).fun_neg
  have hd0 : HasDerivAt (geodesicEnergy s M a x) 0 τ := by simpa [geodesicEnergy] using hd
  exact ⟨hd0, hd0.deriv⟩

/-- **Conservation of Axial Killing Angular Momentum (`dL_z/dτ = 0`) along any smooth EF Kerr
geodesic** (valid on ALL of `Σ > 0`, including poles and horizons). -/
theorem geodesicAngularMomentum_deriv_eq_zero (s M a : ℝ) (x : ℝ → E4) (τ : ℝ)
    (hx : ContDiffAt ℝ 2 x τ) (hS : 0 < kerrSigmaVal a (x τ))
    (hgeo : IsKerrEFGeodesicAt s M a x τ) :
    HasDerivAt (geodesicAngularMomentum s M a x) 0 τ ∧
      deriv (geodesicAngularMomentum s M a x) τ = 0 := by
  have hd := geodesic_killing_momentum_deriv_eq_zero s M a x τ 3 (Or.inr rfl) hx hS hgeo
  exact ⟨hd, hd.deriv⟩

/-- **Conservation of the Carter Constant (`dK_c/dτ = 0`) along any smooth 4D Kerr Geodesic:**
Follows directly from the Walker--Penrose Killing tensor equation `carter_killing_tensor_equation`
and the 4D Levi-Civita geodesic ODE `isKerrEFGeodesicAt_iff_christoffel`. -/
theorem geodesicCarterConstant_deriv_eq_zero (s M a : ℝ) (x : ℝ → E4) (τ : ℝ) (hs : s ^ 2 = 1)
    (hx : ContDiffAt ℝ 2 x τ) (hS : 0 < kerrSigmaVal a (x τ)) (hsn : Real.sin (x τ 2) ≠ 0)
    (hgeo : IsKerrEFGeodesicAt s M a x τ) :
    HasDerivAt (geodesicCarterConstant s M a x) 0 τ ∧
      deriv (geodesicCarterConstant s M a x) τ = 0 := by
  have hchr := (isKerrEFGeodesicAt_iff_christoffel s M a x τ hs hS hsn).mp hgeo
  have hx1 : HasDerivAt x (deriv x τ) τ := (hx.differentiableAt (by simp)).hasDerivAt
  have hK_deriv : ∀ μ ν : Fin 4,
      HasDerivAt (fun t => carterCoordTensor s M a (x t) μ ν)
        (∑ ρ, coordinateD (fun y => carterCoordTensor s M a y μ ν) (x τ) ρ * deriv x τ ρ) τ := by
    intro μ ν
    have hK := (carterCoordTensor_contDiffAt s M a (x τ) hS μ ν).differentiableAt (by simp)
    refine (hK.hasFDerivAt.comp_hasDerivAt τ hx1).congr_deriv ?_
    rw [fderiv_apply_eq_sum_coords (deriv x τ)]
    apply Finset.sum_congr rfl; intro ρ _
    rw [← C2KerrNativeFieldMetricCompatibility.coordinateD_fderiv
      (fun y => carterCoordTensor s M a y μ ν) (x τ) hK ρ]
  have hd : HasDerivAt (geodesicCarterConstant s M a x)
      (∑ μ, ∑ ν,
        (((∑ ρ, coordinateD (fun y => carterCoordTensor s M a y μ ν) (x τ) ρ * deriv x τ ρ) *
            deriv x τ μ +
          carterCoordTensor s M a (x τ) μ ν * deriv (deriv x) τ μ) * deriv x τ ν +
         carterCoordTensor s M a (x τ) μ ν * deriv x τ μ * deriv (deriv x) τ ν)) τ := by
    unfold geodesicCarterConstant
    refine HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ => ?_
    exact ((hK_deriv μ ν).fun_mul (hasDerivAt_deriv_coord hx μ)).fun_mul (hasDerivAt_deriv_coord hx ν)
  have hddx : ∀ lam : Fin 4,
      deriv (deriv x) τ lam =
        -(∑ ρ, ∑ μ, kerrChristoffel s M a (x τ) lam ρ μ * deriv x τ ρ * deriv x τ μ) := by
    intro lam; linarith [hchr lam]
  have hval :
      (∑ μ, ∑ ν,
        (((∑ ρ, coordinateD (fun y => carterCoordTensor s M a y μ ν) (x τ) ρ * deriv x τ ρ) *
            deriv x τ μ +
          carterCoordTensor s M a (x τ) μ ν * deriv (deriv x) τ μ) * deriv x τ ν +
         carterCoordTensor s M a (x τ) μ ν * deriv x τ μ * deriv (deriv x) τ ν)) = 0 := by
    -- Express as ∑ ρ μ ν, covDerivCarter ρ μ ν * x'^ρ * x'^μ * x'^ν
    have hcov :
        (∑ μ, ∑ ν,
          (((∑ ρ, coordinateD (fun y => carterCoordTensor s M a y μ ν) (x τ) ρ * deriv x τ ρ) *
              deriv x τ μ +
            carterCoordTensor s M a (x τ) μ ν * deriv (deriv x) τ μ) * deriv x τ ν +
           carterCoordTensor s M a (x τ) μ ν * deriv x τ μ * deriv (deriv x) τ ν)) =
        ∑ ρ, ∑ μ, ∑ ν, covDerivCarter s M a (x τ) ρ μ ν * deriv x τ ρ * deriv x τ μ * deriv x τ ν := by
      unfold covDerivCarter
      simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
      have h1 :
          (∑ μ, ∑ ν, ∑ ρ, coordinateD (fun y => carterCoordTensor s M a y μ ν) (x τ) ρ *
            deriv x τ ρ * deriv x τ μ * deriv x τ ν) =
          ∑ ρ, ∑ μ, ∑ ν, coordinateD (fun y => carterCoordTensor s M a y μ ν) (x τ) ρ *
            deriv x τ ρ * deriv x τ μ * deriv x τ ν := by
        calc
          ∑ μ, ∑ ν, ∑ ρ, coordinateD (fun y => carterCoordTensor s M a y μ ν) (x τ) ρ *
              deriv x τ ρ * deriv x τ μ * deriv x τ ν
            = ∑ μ, ∑ ρ, ∑ ν, coordinateD (fun y => carterCoordTensor s M a y μ ν) (x τ) ρ *
                deriv x τ ρ * deriv x τ μ * deriv x τ ν :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      have h2 :
          (∑ lam, ∑ ν, carterCoordTensor s M a (x τ) lam ν * deriv (deriv x) τ lam * deriv x τ ν) =
          -(∑ ρ, ∑ μ, ∑ ν, ∑ lam, kerrChristoffel s M a (x τ) lam ρ μ *
            carterCoordTensor s M a (x τ) lam ν * deriv x τ ρ * deriv x τ μ * deriv x τ ν) := by
        simp_rw [hddx, mul_neg, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1
        calc
          ∑ lam, ∑ ν, ∑ ρ, ∑ μ,
              carterCoordTensor s M a (x τ) lam ν *
                (kerrChristoffel s M a (x τ) lam ρ μ * deriv x τ ρ * deriv x τ μ) * deriv x τ ν
            = ∑ lam, ∑ ρ, ∑ μ, ∑ ν,
                carterCoordTensor s M a (x τ) lam ν *
                  (kerrChristoffel s M a (x τ) lam ρ μ * deriv x τ ρ * deriv x τ μ) * deriv x τ ν := by
              apply Finset.sum_congr rfl; intro lam _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro ρ _
              exact Finset.sum_comm
          _ = ∑ ρ, ∑ μ, ∑ ν, ∑ lam,
                carterCoordTensor s M a (x τ) lam ν *
                  (kerrChristoffel s M a (x τ) lam ρ μ * deriv x τ ρ * deriv x τ μ) * deriv x τ ν := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro ρ _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro μ _
              exact Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro ρ _
              apply Finset.sum_congr rfl; intro μ _
              apply Finset.sum_congr rfl; intro ν _
              apply Finset.sum_congr rfl; intro lam _; ring
      have h3 :
          (∑ μ, ∑ lam, carterCoordTensor s M a (x τ) μ lam * deriv x τ μ * deriv (deriv x) τ lam) =
          -(∑ ρ, ∑ μ, ∑ ν, ∑ lam, kerrChristoffel s M a (x τ) lam ρ ν *
            carterCoordTensor s M a (x τ) μ lam * deriv x τ ρ * deriv x τ μ * deriv x τ ν) := by
        simp_rw [hddx, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
        congr 1
        calc
          ∑ μ, ∑ lam, ∑ ρ, ∑ ν,
              carterCoordTensor s M a (x τ) μ lam * deriv x τ μ *
                (kerrChristoffel s M a (x τ) lam ρ ν * deriv x τ ρ * deriv x τ ν)
            = ∑ μ, ∑ ρ, ∑ ν, ∑ lam,
                carterCoordTensor s M a (x τ) μ lam * deriv x τ μ *
                  (kerrChristoffel s M a (x τ) lam ρ ν * deriv x τ ρ * deriv x τ ν) := by
              apply Finset.sum_congr rfl; intro μ _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro ρ _
              exact Finset.sum_comm
          _ = ∑ ρ, ∑ μ, ∑ ν, ∑ lam,
                carterCoordTensor s M a (x τ) μ lam * deriv x τ μ *
                  (kerrChristoffel s M a (x τ) lam ρ ν * deriv x τ ρ * deriv x τ ν) := Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro ρ _
              apply Finset.sum_congr rfl; intro μ _
              apply Finset.sum_congr rfl; intro ν _
              apply Finset.sum_congr rfl; intro lam _; ring
      rw [h1, h2, h3]; ring
    rw [hcov]
    -- Symmetrize cyclically and apply carter_killing_tensor_equation
    have hc2 :
        (∑ ρ, ∑ μ, ∑ ν, covDerivCarter s M a (x τ) ρ μ ν * deriv x τ ρ * deriv x τ μ * deriv x τ ν) =
        ∑ ρ, ∑ μ, ∑ ν, covDerivCarter s M a (x τ) μ ν ρ * deriv x τ ρ * deriv x τ μ * deriv x τ ν := by
      calc
        ∑ ρ, ∑ μ, ∑ ν, covDerivCarter s M a (x τ) ρ μ ν * deriv x τ ρ * deriv x τ μ * deriv x τ ν
          = ∑ ρ, ∑ ν, ∑ μ, covDerivCarter s M a (x τ) ρ μ ν * deriv x τ ρ * deriv x τ μ * deriv x τ ν :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ ν, ∑ ρ, ∑ μ, covDerivCarter s M a (x τ) ρ μ ν * deriv x τ ρ * deriv x τ μ * deriv x τ ν :=
            Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro ρ _
            apply Finset.sum_congr rfl; intro μ _
            apply Finset.sum_congr rfl; intro ν _; ring
    have hc3 :
        (∑ ρ, ∑ μ, ∑ ν, covDerivCarter s M a (x τ) ρ μ ν * deriv x τ ρ * deriv x τ μ * deriv x τ ν) =
        ∑ ρ, ∑ μ, ∑ ν, covDerivCarter s M a (x τ) ν ρ μ * deriv x τ ρ * deriv x τ μ * deriv x τ ν := by
      calc
        ∑ ρ, ∑ μ, ∑ ν, covDerivCarter s M a (x τ) ρ μ ν * deriv x τ ρ * deriv x τ μ * deriv x τ ν
          = ∑ μ, ∑ ρ, ∑ ν, covDerivCarter s M a (x τ) ρ μ ν * deriv x τ ρ * deriv x τ μ * deriv x τ ν :=
            Finset.sum_comm
        _ = ∑ μ, ∑ ν, ∑ ρ, covDerivCarter s M a (x τ) ρ μ ν * deriv x τ ρ * deriv x τ μ * deriv x τ ν :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro ρ _
            apply Finset.sum_congr rfl; intro μ _
            apply Finset.sum_congr rfl; intro ν _; ring
    have h3sum :
        3 * (∑ ρ, ∑ μ, ∑ ν, covDerivCarter s M a (x τ) ρ μ ν * deriv x τ ρ * deriv x τ μ * deriv x τ ν) =
        ∑ ρ, ∑ μ, ∑ ν,
          (covDerivCarter s M a (x τ) ρ μ ν + covDerivCarter s M a (x τ) μ ν ρ +
           covDerivCarter s M a (x τ) ν ρ μ) * deriv x τ ρ * deriv x τ μ * deriv x τ ν := by
      calc
        3 * (∑ ρ, ∑ μ, ∑ ν, covDerivCarter s M a (x τ) ρ μ ν * deriv x τ ρ * deriv x τ μ * deriv x τ ν)
          = (∑ ρ, ∑ μ, ∑ ν, covDerivCarter s M a (x τ) ρ μ ν * deriv x τ ρ * deriv x τ μ * deriv x τ ν) +
            (∑ ρ, ∑ μ, ∑ ν, covDerivCarter s M a (x τ) μ ν ρ * deriv x τ ρ * deriv x τ μ * deriv x τ ν) +
            (∑ ρ, ∑ μ, ∑ ν, covDerivCarter s M a (x τ) ν ρ μ * deriv x τ ρ * deriv x τ μ * deriv x τ ν) := by
            rw [← hc2, ← hc3]; ring
        _ = _ := by
            simp_rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro ρ _
            apply Finset.sum_congr rfl; intro μ _
            apply Finset.sum_congr rfl; intro ν _; ring
    have hzero3 :
        ∑ ρ, ∑ μ, ∑ ν,
          (covDerivCarter s M a (x τ) ρ μ ν + covDerivCarter s M a (x τ) μ ν ρ +
           covDerivCarter s M a (x τ) ν ρ μ) * deriv x τ ρ * deriv x τ μ * deriv x τ ν = 0 := by
      apply Finset.sum_eq_zero; intro ρ _
      apply Finset.sum_eq_zero; intro μ _
      apply Finset.sum_eq_zero; intro ν _
      rw [carter_killing_tensor_equation s M a (x τ) hs hS hsn ρ μ ν]; ring
    linarith
  have hd0 := hd.congr_deriv hval
  exact ⟨hd0, hd0.deriv⟩

/-- **Conservation of the Reduced Carter Constant `Q = K_c - (L_z - a E)²` (`dQ/dτ = 0`).** -/
theorem geodesicCarterQ_deriv_eq_zero (s M a : ℝ) (x : ℝ → E4) (τ : ℝ) (hs : s ^ 2 = 1)
    (hx : ContDiffAt ℝ 2 x τ) (hS : 0 < kerrSigmaVal a (x τ)) (hsn : Real.sin (x τ 2) ≠ 0)
    (hgeo : IsKerrEFGeodesicAt s M a x τ) :
    HasDerivAt (geodesicCarterQ s M a x) 0 τ ∧ deriv (geodesicCarterQ s M a x) τ = 0 := by
  have hK := (geodesicCarterConstant_deriv_eq_zero s M a x τ hs hx hS hsn hgeo).1
  have hE := (geodesicEnergy_deriv_eq_zero s M a x τ hx hS hgeo).1
  have hL := (geodesicAngularMomentum_deriv_eq_zero s M a x τ hx hS hgeo).1
  have hQ := hK.fun_sub (((hL.fun_sub (hE.const_mul a)).fun_pow 2))
  have hQ0 : HasDerivAt (geodesicCarterQ s M a x) 0 τ :=
    hQ.congr_deriv (by ring)
  exact ⟨hQ0, hQ0.deriv⟩

/-- **Interval Constancy of All Five Conserved Quantities `(μ, E, L_z, K_c, Q)` along a Smooth
4D Kerr Geodesic on `(τ₀, T)`.** -/
theorem geodesic_invariants_const_on_Ioo (s M a : ℝ) (x : ℝ → E4) (τ₀ T τ₁ : ℝ) (hs : s ^ 2 = 1)
    (hτ₁ : τ₁ ∈ Ioo τ₀ T)
    (hx : ContDiffOn ℝ 2 x (Ioo τ₀ T))
    (hS : ∀ τ ∈ Ioo τ₀ T, 0 < kerrSigmaVal a (x τ))
    (hsn : ∀ τ ∈ Ioo τ₀ T, Real.sin (x τ 2) ≠ 0)
    (hgeo : ∀ τ ∈ Ioo τ₀ T, IsKerrEFGeodesicAt s M a x τ) :
    ∀ τ ∈ Ioo τ₀ T,
      geodesicMassShell s M a x τ = geodesicMassShell s M a x τ₁ ∧
      geodesicEnergy s M a x τ = geodesicEnergy s M a x τ₁ ∧
      geodesicAngularMomentum s M a x τ = geodesicAngularMomentum s M a x τ₁ ∧
      geodesicCarterConstant s M a x τ = geodesicCarterConstant s M a x τ₁ ∧
      geodesicCarterQ s M a x τ = geodesicCarterQ s M a x τ₁ := by
  have hconst : ∀ f : ℝ → ℝ, (∀ τ ∈ Ioo τ₀ T, HasDerivAt f 0 τ) →
      ∀ τ ∈ Ioo τ₀ T, f τ = f τ₁ := by
    intro f hf τ hτ
    exact (convex_Ioo τ₀ T).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [fderivWithin_of_isOpen isOpen_Ioo ht, (hf t ht).hasFDerivAt.fderiv]
        simp)
      hτ hτ₁
  have hμ := hconst (geodesicMassShell s M a x) fun t ht =>
    (geodesicMassShell_deriv_eq_zero s M a x t (hx.contDiffAt (isOpen_Ioo.mem_nhds ht))
      (hS t ht) (hgeo t ht)).1
  have hE := hconst (geodesicEnergy s M a x) fun t ht =>
    (geodesicEnergy_deriv_eq_zero s M a x t (hx.contDiffAt (isOpen_Ioo.mem_nhds ht))
      (hS t ht) (hgeo t ht)).1
  have hL := hconst (geodesicAngularMomentum s M a x) fun t ht =>
    (geodesicAngularMomentum_deriv_eq_zero s M a x t (hx.contDiffAt (isOpen_Ioo.mem_nhds ht))
      (hS t ht) (hgeo t ht)).1
  have hK := hconst (geodesicCarterConstant s M a x) fun t ht =>
    (geodesicCarterConstant_deriv_eq_zero s M a x t hs (hx.contDiffAt (isOpen_Ioo.mem_nhds ht))
      (hS t ht) (hsn t ht) (hgeo t ht)).1
  have hQ := hconst (geodesicCarterQ s M a x) fun t ht =>
    (geodesicCarterQ_deriv_eq_zero s M a x t hs (hx.contDiffAt (isOpen_Ioo.mem_nhds ht))
      (hS t ht) (hsn t ht) (hgeo t ht)).1
  intro τ hτ
  exact ⟨hμ τ hτ, hE τ hτ, hL τ hτ, hK τ hτ, hQ τ hτ⟩

/-! #### Section 5.3: Exact Carter Radial Equation & Composition into `GlobalCausalBridges` -/

/-- **Exact Carter Radial Equation in EF Coordinates (All `Σ > 0`, Including Poles and Horizons):**
`Σ(x τ)² (dr/dτ)² = ((r² + a²) E - a L_z)² - Δ(r) (μ r² + K_c) = carterRadialPotential M a E L_z μ K_c r`. -/
theorem kerr_carter_radial_equation_coord (s M a : ℝ) (x : ℝ → E4) (τ : ℝ) (hs : s ^ 2 = 1)
    (hx : DifferentiableAt ℝ x τ) (hS : 0 < kerrSigmaVal a (x τ)) :
    (kerrSigmaVal a (x τ)) ^ 2 * (deriv (fun t => x t 1) τ) ^ 2 =
      carterRadialPotential M a
        (geodesicEnergy s M a x τ)
        (geodesicAngularMomentum s M a x τ)
        (geodesicMassShell s M a x τ)
        (geodesicCarterConstant s M a x τ)
        (x τ 1) := by
  have hdr : deriv (fun t => x t 1) τ = deriv x τ 1 :=
    (hasDerivAt_coord hx.hasDerivAt 1).deriv
  rw [hdr]
  have hS_eq : rhoSq a (EulerPoint (x τ)) = kerrSigmaVal a (x τ) := by
    simp [rhoSq, kerrSigmaVal, EulerPoint, eulerMap, eulerAmbient, vec3, angles]
  have hS_fib : 0 < rhoSq a (EulerPoint (x τ)) := hS_eq.symm ▸ hS
  have hfib := kerr_carter_radial_identity_fiber s M a hs (EulerPoint (x τ)) hS_fib
    (EulerTangent (x τ) (deriv x τ))
  have hμ_eq : kerrMassShellFiber s M a (EulerPoint (x τ)) (EulerTangent (x τ) (deriv x τ)) =
      geodesicMassShell s M a x τ := by
    unfold kerrMassShellFiber geodesicMassShell
    congr 1
    rw [C2KerrRingCurvature.actual_Euler_metric_return, ← C2KerrRingCurvature.fullMetric_pairing]
  have hE_eq : kerrEnergyFiber s M a (EulerPoint (x τ)) (EulerTangent (x τ) (deriv x τ)) =
      geodesicEnergy s M a x τ := by
    unfold kerrEnergyFiber geodesicEnergy
    congr 1
    have hv : (angles 1 0, (0 : Tangent (EulerPoint (x τ)).2)) =
        EulerTangent (x τ) (coordinateVector 0) := by
      apply Prod.ext
      · ext i; fin_cases i <;> simp [angles, EulerTangent, coordinateVector]
      · apply Subtype.ext
        have hz : angles (coordinateVector (0 : Fin 4) 2) (coordinateVector (0 : Fin 4) 3) = 0 := by
          ext i; fin_cases i <;> simp [angles, coordinateVector]
        change (0 : E3) = (eulerTangentMap (angles (x τ 2) (x τ 3))
          (angles (coordinateVector (0 : Fin 4) 2) (coordinateVector (0 : Fin 4) 3)) : E3)
        rw [hz, map_zero]; rfl
    rw [hv, C2KerrRingCurvature.actual_Euler_metric_return, ← C2KerrRingCurvature.fullMetric_pairing]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ν _
    simp [coordinateVector]
  have hL_eq : kerrAngularMomentumFiber s M a (EulerPoint (x τ)) (EulerTangent (x τ) (deriv x τ)) =
      geodesicAngularMomentum s M a x τ := by
    unfold kerrAngularMomentumFiber geodesicAngularMomentum
    have hφ : ((0 : E2), axialVector (EulerPoint (x τ)).2) =
        EulerTangent (x τ) (coordinateVector 3) := by
      apply Prod.ext
      · ext i; fin_cases i <;> simp [angles, EulerTangent, coordinateVector]
      · apply Subtype.ext
        change (axialVector (eulerMap (angles (x τ 2) (x τ 3))) : E3) =
          (eulerTangentMap (angles (x τ 2) (x τ 3))
            (angles (coordinateVector (3 : Fin 4) 2) (coordinateVector (3 : Fin 4) 3)) : E3)
        ext i
        fin_cases i <;>
          simp [axialVector, eulerMap, eulerAmbient, eulerTangentMap, eulerDerivative_apply,
            vec3, angles, coordinateVector]
    rw [hφ, C2KerrRingCurvature.actual_Euler_metric_return, ← C2KerrRingCurvature.fullMetric_pairing]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ν _
    simp [coordinateVector]
  have hK_eq : carterFiberTensor s M a (EulerPoint (x τ)) (EulerTangent (x τ) (deriv x τ))
        (EulerTangent (x τ) (deriv x τ)) = geodesicCarterConstant s M a x τ :=
    (carterCoordTensor_eq_fiber s M a (x τ) (deriv x τ) (deriv x τ) hS).symm
  rw [hS_eq, hμ_eq, hE_eq, hL_eq, hK_eq] at hfib
  simpa [EulerPoint, EulerTangent, angles] using hfib

/-- **Composition into `GlobalCausalBridges.carter_radial_speed_uniform_bound`:**
For any smooth Kerr geodesic `IsKerrGeodesic P γ τ₀ T` represented on `(τ₀, T)` by a `C²` regular
nonpolar EF curve `x : ℝ → E4` (`γ t = attachedEuler P c (x t)`), with conserved constants
`(E, L_z, μ, K_c)` evaluated at ANY base point `τ₁ ∈ (τ₀, T)`:
1. `γ` satisfies the exact intrinsic Carter radial equation on all of `(τ₀, T)` with the constant
   `(E, L_z, μ, K_c)`;
2. Whenever `0 < σMin ≤ attachedSigma P (γ τ)`, its signed radial speed satisfies the uniform
   bound `|d/dτ attachedRadius P (γ τ)| ≤ carterSpeedBound P.M P.a E L_z μ K_c σMin`. -/
theorem kerr_geodesic_carter_radial_speed_bound (P : C2KerrCornerAttachment.Parameters)
    {γ : ℝ → Attached P} {τ₀ T τ₁ : ℝ} (hgeo : IsKerrGeodesic P γ τ₀ T)
    (c : Chart) (x : ℝ → E4) (hτ₁ : τ₁ ∈ Ioo τ₀ T)
    (hx : ContDiffOn ℝ 2 x (Ioo τ₀ T))
    (hreg : ∀ τ ∈ Ioo τ₀ T, x τ ∈ eulerRegularSet P)
    (hsn : ∀ τ ∈ Ioo τ₀ T, Real.sin (x τ 2) ≠ 0)
    (hrep : ∀ τ ∈ Ioo τ₀ T, γ τ = attachedEuler P c (x τ)) :
    let s := chartSign c
    let E := geodesicEnergy s P.M P.a x τ₁
    let Lz := geodesicAngularMomentum s P.M P.a x τ₁
    let μ := geodesicMassShell s P.M P.a x τ₁
    let Kc := geodesicCarterConstant s P.M P.a x τ₁
    (∀ τ ∈ Ioo τ₀ T,
      (attachedSigma P (γ τ)) ^ 2 * (deriv (fun t => attachedRadius P (γ t)) τ) ^ 2 =
        carterRadialPotential P.M P.a E Lz μ Kc (attachedRadius P (γ τ))) ∧
    (∀ σMin : ℝ, 0 < σMin → ∀ τ ∈ Ioo τ₀ T, σMin ≤ attachedSigma P (γ τ) →
      |deriv (fun t => attachedRadius P (γ t)) τ| ≤ carterSpeedBound P.M P.a E Lz μ Kc σMin) := by
  intro s E Lz μ Kc
  have hEF : ∀ τ ∈ Ioo τ₀ T, IsKerrEFGeodesicAt s P.M P.a x τ := by
    intro τ hτ
    have hev : γ =ᶠ[𝓝 τ] attachedEuler P c ∘ x := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht
      exact hrep t ht
    exact isKerrGeodesic_implies_EFGeodesic P hgeo c x τ hτ
      (hx.contDiffAt (isOpen_Ioo.mem_nhds hτ)) (hreg τ hτ) hev
  have hS : ∀ τ ∈ Ioo τ₀ T, 0 < kerrSigmaVal P.a (x τ) :=
    fun τ hτ => (eulerRegularSet_formula P (x τ)).mp (hreg τ hτ)
  have hconst := geodesic_invariants_const_on_Ioo s P.M P.a x τ₀ T τ₁
    (chartSign_square c) hτ₁ hx hS hsn hEF
  have hcarter : ∀ τ ∈ Ioo τ₀ T,
      (attachedSigma P (γ τ)) ^ 2 * (deriv (fun t => attachedRadius P (γ t)) τ) ^ 2 =
        carterRadialPotential P.M P.a E Lz μ Kc (attachedRadius P (γ τ)) := by
    intro τ hτ
    have hrad_ev : (fun t => attachedRadius P (γ t)) =ᶠ[𝓝 τ] (fun t => x t 1) := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht
      rw [hrep t ht]
      have hp : EulerPoint (x t) ∈ (parameter P (.ef c)).source := by
        rw [parameter_source]; exact hreg t ht
      exact (radius_parameter_return P (.ef c) (EulerPoint (x t)) hp).trans rfl
    have hradτ : attachedRadius P (γ τ) = x τ 1 := hrad_ev.self_of_nhds
    have hcosτ : attachedCosTheta P (γ τ) = Real.cos (x τ 2) := by
      rw [hrep τ hτ]
      change attachedCosTheta P (parameter P (.ef c) (EulerPoint (x τ))) = Real.cos (x τ 2)
      rw [parameter_apply P (.ef c) ⟨EulerPoint (x τ), hreg τ hτ⟩]
      change oldCosTheta P (chartInto _ c ⟨EulerPoint (x τ), hreg τ hτ⟩) = Real.cos (x τ 2)
      rw [oldCosTheta_chart]
      simp [EulerPoint, eulerMap, eulerAmbient, vec3, angles]
    have hSigτ : attachedSigma P (γ τ) = kerrSigmaVal P.a (x τ) := by
      unfold attachedSigma kerrSigmaCoord kerrSigmaVal
      rw [hradτ, hcosτ]
    rw [hrad_ev.deriv_eq, hSigτ, hradτ]
    obtain ⟨hμc, hEc, hLc, hKc, _⟩ := hconst τ hτ
    dsimp only [E, Lz, μ, Kc]
    rw [← hμc, ← hEc, ← hLc, ← hKc]
    exact kerr_carter_radial_equation_coord s P.M P.a x τ (chartSign_square c)
      ((hx.contDiffAt (isOpen_Ioo.mem_nhds hτ)).differentiableAt (by simp)) (hS τ hτ)
  refine ⟨hcarter, ?_⟩
  intro σMin hσMin τ hτ hσ
  exact carter_radial_speed_uniform_bound_coord P.M P.a E Lz μ Kc σMin
    (attachedRadius P (γ τ)) (attachedCosTheta P (γ τ))
    (deriv (fun t => attachedRadius P (γ t)) τ) hσMin hσ (hcarter τ hτ)

/-- **Unified Part A + Part B Master Composition into `GlobalCausalBridges.kerr_global_confinement_and_C2_inextendibility_bridge`:**
Given a genuine 4D Kerr geodesic `IsKerrGeodesic P γ τ₀ T` (`τ₀ < T`) represented on `(τ₀, T)` by
a `C²` regular nonpolar EF curve `x : ℝ → E4` (`γ t = attachedEuler P c (x t)`), with conserved
constants `(E, L_z, μ, K_c)` evaluated at ANY `τ₁ ∈ (τ₀, T)`, if the ACTUAL 4D coordinate Riemann
contractions satisfy `(coordKretschmann ... (x τ))² + (coordDualKretschmann ... (x τ))² ≤ B²`
(`B > 0`) on `(τ₀, T)`, then:
1. Uniform ring avoidance: `Σ(γ τ) ≥ σMin := (48 M² / B)^(1/3) > 0` for all `τ ∈ [τ₀, T)`;
2. Compact signed-radius confinement: `|r(γ τ) - r(γ τ₀)| ≤ C_rad (T - τ₀)` for all `τ ∈ [τ₀, T)`;
3. Global height confinement: `|H(γ τ)| ≤ M_H` for all `τ ∈ [τ₀, T)`;
4. Finite copy-index confinement: `|2 k| ≤ M_H + 2` for every EF chart copy visited on `[τ₀, T)`. -/
theorem kerr_geodesic_attached_global_confinement (P : C2KerrCornerAttachment.Parameters)
    {γ : ℝ → Attached P} {τ₀ T τ₁ B : ℝ} (hτ : τ₀ < T) (hB : 0 < B)
    (hgeo : IsKerrGeodesic P γ τ₀ T)
    (c : Chart) (x : ℝ → E4) (hτ₁ : τ₁ ∈ Ioo τ₀ T)
    (hx : ContDiffOn ℝ 2 x (Ioo τ₀ T))
    (hreg : ∀ τ ∈ Ioo τ₀ T, x τ ∈ eulerRegularSet P)
    (hsn : ∀ τ ∈ Ioo τ₀ T, Real.sin (x τ 2) ≠ 0)
    (hrep : ∀ τ ∈ Ioo τ₀ T, γ τ = attachedEuler P c (x τ))
    (hCurvCoord : ∀ τ ∈ Ioo τ₀ T,
      (coordKretschmann (chartSign c) P.M P.a (x τ)) ^ 2 +
        (coordDualKretschmann (chartSign c) P.M P.a (x τ)) ^ 2 ≤ B ^ 2) :
    let s := chartSign c
    let E := geodesicEnergy s P.M P.a x τ₁
    let Lz := geodesicAngularMomentum s P.M P.a x τ₁
    let μ := geodesicMassShell s P.M P.a x τ₁
    let Kc := geodesicCarterConstant s P.M P.a x τ₁
    let σMin := (48 * P.M ^ 2 / B) ^ ((1 : ℝ) / 3)
    let C_rad := carterSpeedBound P.M P.a E Lz μ Kc σMin
    let M_H := |attachedHeight P (γ τ₀)| + (C_rad / gap P.M P.a) * (T - τ₀)
    0 < σMin ∧
    (∀ τ ∈ Ico τ₀ T, σMin ≤ attachedSigma P (γ τ)) ∧
    (∀ τ ∈ Ico τ₀ T, |attachedRadius P (γ τ) - attachedRadius P (γ τ₀)| ≤ C_rad * (T - τ₀)) ∧
    (∀ τ ∈ Ico τ₀ T, |attachedHeight P (γ τ)| ≤ M_H) ∧
    (∀ τ ∈ Ico τ₀ T, ∀ (c' : Chart) (x' : Space),
      x' ∈ (parameter P (.ef c')).source → γ τ = parameter P (.ef c') x' →
      |2 * (c'.2.1 : ℝ)| ≤ M_H + 2) := by
  intro s E Lz μ Kc σMin C_rad M_H
  have hCarter := (kerr_geodesic_carter_radial_speed_bound P hgeo c x hτ₁ hx hreg hsn hrep).1
  -- Lift actual 4D coordinate curvature bound on (τ₀, T) to attachedKretschmann/attachedDualKretschmann
  have hCurvIoo : ∀ τ ∈ Ioo τ₀ T,
      (attachedKretschmann P (γ τ)) ^ 2 + (attachedDualKretschmann P (γ τ)) ^ 2 ≤ B ^ 2 := by
    intro τ hτm
    obtain ⟨hK, hD, _⟩ := attachedEuler_curvature_contractions_match_global P c (x τ)
      (hreg τ hτm) (hsn τ hτm)
    rw [hrep τ hτm, ← hK, ← hD]
    exact hCurvCoord τ hτm
  -- Extend curvature bound from (τ₀, T) to [τ₀, T) by continuity at τ₀
  have hCurvIco : ∀ τ ∈ Ico τ₀ T,
      (attachedKretschmann P (γ τ)) ^ 2 + (attachedDualKretschmann P (γ τ)) ^ 2 ≤ B ^ 2 := by
    intro τ hτm
    rcases eq_or_lt_of_le hτm.1 with rfl | hgt
    · -- Continuity of (48 M²)² / Σ(γ t)⁶ as t → τ₀⁺
      have hcontSig : ContinuousOn (fun t => attachedSigma P (γ t)) (Ico τ₀ T) := by
        unfold attachedSigma kerrSigmaCoord
        exact (((attachedRadius_continuous P).comp_continuousOn hgeo.1).pow 2).add
          (continuousOn_const.mul (((attachedCosTheta_continuous P).comp_continuousOn hgeo.1).pow 2))
      have hcontF : ContinuousOn (fun t => (48 * P.M ^ 2) ^ 2 / (attachedSigma P (γ t)) ^ 6)
          (Ico τ₀ T) :=
        continuousOn_const.div (hcontSig.pow 6) fun t _ =>
          pow_ne_zero 6 (ne_of_gt (attachedSigma_pos P (γ t)))
      have hten : Tendsto (fun t => (48 * P.M ^ 2) ^ 2 / (attachedSigma P (γ t)) ^ 6)
          (𝓝[>] τ₀) (𝓝 ((48 * P.M ^ 2) ^ 2 / (attachedSigma P (γ τ₀)) ^ 6)) := by
        have hwithin : Tendsto (fun t => (48 * P.M ^ 2) ^ 2 / (attachedSigma P (γ t)) ^ 6)
            (𝓝[Ico τ₀ T] τ₀) (𝓝 ((48 * P.M ^ 2) ^ 2 / (attachedSigma P (γ τ₀)) ^ 6)) :=
          hcontF.continuousWithinAt ⟨le_rfl, hτ⟩
        have hle : 𝓝[>] τ₀ ≤ 𝓝[Ico τ₀ T] τ₀ := by
          apply nhdsWithin_le_iff.mpr
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hτ), self_mem_nhdsWithin] with t ht1 ht2
          exact ⟨le_of_lt ht2, ht1⟩
        exact hwithin.mono_left hle
      have hev_le : ∀ᶠ t in 𝓝[>] τ₀,
          (48 * P.M ^ 2) ^ 2 / (attachedSigma P (γ t)) ^ 6 ≤ B ^ 2 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hτ), self_mem_nhdsWithin] with t ht1 ht2
        have hEq := kerr_two_invariant_identity_coord P.M P.a
          (attachedRadius P (γ t)) (attachedCosTheta P (γ t)) (attachedSigma_pos P (γ t))
        change (48 * P.M ^ 2) ^ 2 /
          (kerrSigmaCoord P.a (attachedRadius P (γ t)) (attachedCosTheta P (γ t))) ^ 6 ≤ B ^ 2
        rw [← hEq]
        exact hCurvIoo t ⟨ht2, ht1⟩
      have hle0 : (48 * P.M ^ 2) ^ 2 / (attachedSigma P (γ τ₀)) ^ 6 ≤ B ^ 2 :=
        le_of_tendsto hten hev_le
      have hEq0 := kerr_two_invariant_identity_coord P.M P.a
        (attachedRadius P (γ τ₀)) (attachedCosTheta P (γ τ₀)) (attachedSigma_pos P (γ τ₀))
      change (48 * P.M ^ 2) ^ 2 /
        (kerrSigmaCoord P.a (attachedRadius P (γ τ₀)) (attachedCosTheta P (γ τ₀))) ^ 6 ≤ B ^ 2 at hle0
      rwa [← hEq0] at hle0
    · exact hCurvIoo τ ⟨hgt, hτm.2⟩
  exact kerr_global_confinement_and_C2_inextendibility_bridge P γ τ₀ T B E Lz μ Kc
    hτ hB hgeo.1 (isKerrGeodesic_radius_differentiableAt P hgeo) hCurvIco hCarter

/-! ### Section 6: All-Chart Intrinsic Curvature, Global Killing/Carter Conservation Across Poles & Corners, and Unconditional `hFirstExit` Return -/

/-! #### Section 6.1: Dense Nonpolar EF Locus in Every Stereographic All-Chart -/

private lemma sphere_coords_sq_sum (q : Sphere) :
    ((q : E3) 0) ^ 2 + ((q : E3) 1) ^ 2 + ((q : E3) 2) ^ 2 = 1 := by
  have h1 : ‖(q : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp q.property
  have h2 : ‖(q : E3)‖ ^ 2 = ∑ i : Fin 3, ((q : E3) i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp [Real.norm_eq_abs]
  rw [h1, one_pow, Fin.sum_univ_three] at h2
  linarith

private lemma sphere_exists_nonpolar_euler (q : Sphere) (hn : q ≠ north) (hs : q ≠ south) :
    ∃ θ φ : ℝ, eulerMap (angles θ φ) = q ∧ Real.sin θ ≠ 0 := by
  have hsq := sphere_coords_sq_sum q
  have hz_lt : ((q : E3) 2) ^ 2 < 1 := by
    rcases lt_or_eq_of_le (show ((q : E3) 2) ^ 2 ≤ 1 by nlinarith [sq_nonneg ((q : E3) 0), sq_nonneg ((q : E3) 1)])
      with hlt | heq
    · exact hlt
    · exfalso
      have h0 : (q : E3) 0 = 0 := by nlinarith [sq_nonneg ((q : E3) 0), sq_nonneg ((q : E3) 1)]
      have h1 : (q : E3) 1 = 0 := by nlinarith [sq_nonneg ((q : E3) 0), sq_nonneg ((q : E3) 1)]
      rcases sq_eq_one_iff.mp heq with h2 | h2
      · apply hn; apply Subtype.ext; ext i
        fin_cases i <;> simp [north, vec3, h0, h1, h2]
      · apply hs; apply Subtype.ext; ext i
        fin_cases i <;> simp [south, north, vec3, h0, h1, h2]
  have hz_bounds : -1 ≤ (q : E3) 2 ∧ (q : E3) 2 ≤ 1 := by
    constructor <;> nlinarith
  let θ : ℝ := Real.arccos ((q : E3) 2)
  have hcosθ : Real.cos θ = (q : E3) 2 := Real.cos_arccos hz_bounds.1 hz_bounds.2
  have hsinθ : Real.sin θ = √(1 - ((q : E3) 2) ^ 2) := Real.sin_arccos ((q : E3) 2)
  have hsin_pos : 0 < Real.sin θ := by rw [hsinθ]; exact Real.sqrt_pos.mpr (by linarith)
  have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
  have hsin_sq : (Real.sin θ) ^ 2 = ((q : E3) 0) ^ 2 + ((q : E3) 1) ^ 2 := by
    rw [hsinθ, Real.sq_sqrt (by linarith)]; linarith
  let cφ : ℝ := (q : E3) 0 / Real.sin θ
  let sφ : ℝ := (q : E3) 1 / Real.sin θ
  have hcs_sq : cφ ^ 2 + sφ ^ 2 = 1 := by
    dsimp only [cφ, sφ]; field_simp [hsin_ne]; linarith
  have hcφ_bounds : -1 ≤ cφ ∧ cφ ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg sφ]
  let φ : ℝ := if 0 ≤ sφ then Real.arccos cφ else -Real.arccos cφ
  have hcosφ : Real.cos φ = cφ := by
    dsimp only [φ]
    split_ifs
    · exact Real.cos_arccos hcφ_bounds.1 hcφ_bounds.2
    · rw [Real.cos_neg]; exact Real.cos_arccos hcφ_bounds.1 hcφ_bounds.2
  have hsinφ : Real.sin φ = sφ := by
    have hsqrt : √(1 - cφ ^ 2) = |sφ| := by
      have h1 : 1 - cφ ^ 2 = sφ ^ 2 := by linarith
      rw [h1, Real.sqrt_sq_eq_abs]
    dsimp only [φ]
    split_ifs with hge
    · rw [Real.sin_arccos, hsqrt, abs_of_nonneg hge]
    · rw [Real.sin_neg, Real.sin_arccos, hsqrt, abs_of_neg (lt_of_not_ge hge)]; ring
  refine ⟨θ, φ, ?_, hsin_ne⟩
  apply Subtype.ext; ext i
  fin_cases i
  · change Real.sin θ * Real.cos φ = (q : E3) 0
    rw [hcosφ]; dsimp only [cφ]; field_simp [hsin_ne]
  · change Real.sin θ * Real.sin φ = (q : E3) 1
    rw [hsinφ]; dsimp only [sφ]; field_simp [hsin_ne]
  · change Real.cos θ = (q : E3) 2
    exact hcosθ

private lemma exists_seq_nonpolar_ef_in_allChart (P : C2KerrCornerAttachment.Parameters)
    (a : Piece) (p : Sphere) (u₀ : E4) (hu₀ : u₀ ∈ (allChart P a p).target) :
    ∃ (u : ℕ → E4) (c' : Chart) (y : ℕ → E4),
      Tendsto u atTop (𝓝 u₀) ∧
      (∀ n, u n ∈ (allChart P a p).target) ∧
      (∀ n, y n ∈ eulerRegularSet P ∧ Real.sin (y n 2) ≠ 0 ∧
        allParameter P a p (u n) = attachedEuler P c' (y n)) := by
  let sgnU : ℝ := if 0 ≤ u₀ 0 then 1 else -1
  let posU : Bool := decide (0 ≤ u₀ 0)
  let seq : ℕ → E4 := fun n =>
    ![u₀ 0 + sgnU / ((n : ℝ) + 1), u₀ 1, u₀ 2 + 1 / ((n : ℝ) + 1), u₀ 3]
  have h1n : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hseq_lim : Tendsto seq atTop (𝓝 u₀) := by
    rw [tendsto_pi_nhds]; intro i
    fin_cases i
    · have h : Tendsto (fun n : ℕ => u₀ 0 + sgnU * (1 / ((n : ℝ) + 1))) atTop (𝓝 (u₀ 0 + sgnU * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul h1n)
      simpa [seq, div_eq_mul_inv] using h
    · simp only [seq]; exact tendsto_const_nhds
    · simpa [seq] using tendsto_const_nhds.add h1n
    · simp only [seq]; exact tendsto_const_nhds
  have hev_tgt : ∀ᶠ n in atTop, seq n ∈ (allChart P a p).target :=
    hseq_lim.eventually ((allChart P a p).open_target.mem_nhds hu₀)
  -- Injectivity of n ↦ stereo p (angularCoordinates (seq n)) implies eventually neither north nor south
  have hinj_st : Function.Injective (fun n : ℕ => C2GlobalSphereVolume.stereo p (splitEquiv (seq n)).2) := by
    intro m n hmn
    have hw := C2GlobalSphereVolume.stereo_injective p hmn
    have h2 : (splitEquiv (seq m)).2 0 = (splitEquiv (seq n)).2 0 := congrArg (fun v : E2 => v 0) hw
    change u₀ 2 + 1 / ((m : ℝ) + 1) = u₀ 2 + 1 / ((n : ℝ) + 1) at h2
    have hinv : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by linarith
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hmn_r : (m : ℝ) + 1 = (n : ℝ) + 1 := by
      have := (div_eq_div_iff hm1 hn1).mp hinv; linarith
    exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
  have hev_np : ∀ᶠ n in atTop,
      C2GlobalSphereVolume.stereo p (splitEquiv (seq n)).2 ≠ north ∧
      C2GlobalSphereVolume.stereo p (splitEquiv (seq n)).2 ≠ south := by
    have hfin1 : {n : ℕ | C2GlobalSphereVolume.stereo p (splitEquiv (seq n)).2 = north}.Finite :=
      (Set.finite_singleton north).preimage hinj_st.injOn
    have hfin2 : {n : ℕ | C2GlobalSphereVolume.stereo p (splitEquiv (seq n)).2 = south}.Finite :=
      (Set.finite_singleton south).preimage hinj_st.injOn
    have hcompl : ∀ s : Set ℕ, s.Finite → ∀ᶠ n in atTop, n ∉ s := by
      intro s hs
      rcases hs.bddAbove with ⟨N, hN⟩
      filter_upwards [eventually_gt_atTop N] with n hn hns
      exact absurd (hN hns) (not_le_of_gt hn)
    filter_upwards [hcompl _ hfin1, hcompl _ hfin2] with n hn1 hn2
    exact ⟨hn1, hn2⟩
  have hsignU : ∀ n : ℕ, 0 < C2KerrPuncturedCollarEmbeddings.branchSign posU * (seq n 0) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_cases h0 : 0 ≤ u₀ 0
    · simp only [posU, sgnU, seq, h0, decide_true, C2KerrPuncturedCollarEmbeddings.branchSign,
        if_true, one_mul, Matrix.cons_val_zero]
      linarith
    · have hlt : u₀ 0 < 0 := lt_of_not_ge h0
      simp only [posU, sgnU, seq, h0, decide_false, C2KerrPuncturedCollarEmbeddings.branchSign,
        if_false, Bool.false_eq_true, Matrix.cons_val_zero]
      rw [neg_div]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_tgt.and hev_np)
  let u : ℕ → E4 := fun n => seq (n + N)
  have hu_lim : Tendsto u atTop (𝓝 u₀) := hseq_lim.comp (tendsto_add_atTop_nat N)
  have hu_tgt : ∀ n, u n ∈ (allChart P a p).target := fun n => (hN (n + N) (Nat.le_add_left N n)).1
  have hu_np : ∀ n, C2GlobalSphereVolume.stereo p (splitEquiv (u n)).2 ≠ north ∧
      C2GlobalSphereVolume.stereo p (splitEquiv (u n)).2 ≠ south :=
    fun n => (hN (n + N) (Nat.le_add_left N n)).2
  cases a with
  | ef c =>
    have hex : ∀ n, ∃ y : E4, y ∈ eulerRegularSet P ∧ Real.sin (y 2) ≠ 0 ∧
        allParameter P (.ef c) p (u n) = attachedEuler P c y := by
      intro n
      obtain ⟨θ, φ, hq, hsn⟩ := sphere_exists_nonpolar_euler _ (hu_np n).1 (hu_np n).2
      let y : E4 := ![u n 0, u n 1, θ, φ]
      have hEP : EulerPoint y = C2GlobalSphereVolume.spacetimeStereo p (splitEquiv (u n)) := by
        apply Prod.ext
        · ext i; fin_cases i <;> rfl
        · exact hq
      have hreg : y ∈ eulerRegularSet P := by
        have ht := (allChart_target_iff P (.ef c) p (u n)).mp (hu_tgt n)
        change EulerPoint y ∈ regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P)
        rwa [hEP]
      refine ⟨y, hreg, hsn, ?_⟩
      change parameter P (.ef c) (C2GlobalSphereVolume.spacetimeStereo p (splitEquiv (u n))) =
        parameter P (.ef c) (EulerPoint y)
      rw [hEP]
    choose y hy using hex
    exact ⟨u, c, y, hu_lim, hu_tgt, hy⟩
  | corner t =>
    let c' : Chart := C2KerrPuncturedCollarEmbeddings.label t.1 t.2 false posU
    have hex : ∀ n, ∃ y : E4, y ∈ eulerRegularSet P ∧ Real.sin (y 2) ≠ 0 ∧
        allParameter P (.corner t) p (u n) = attachedEuler P c' y := by
      intro n
      let x : Space := C2GlobalSphereVolume.spacetimeStereo p (splitEquiv (u n))
      have hx_col : x ∈ collarSet P t.1 := (allChart_target_iff P (.corner t) p (u n)).mp (hu_tgt n)
      have hx_patch : x ∈ (C2KerrPuncturedCollarEmbeddings.patch P t.1 false posU).source := by
        rw [C2KerrPuncturedCollarEmbeddings.source_description]
        refine ⟨(shrink_spec P t.1 x hx_col).1, ?_⟩
        exact hsignU (n + N)
      let xef : Space := C2KerrPuncturedCollarEmbeddings.patch P t.1 false posU x
      have hxef_reg : xef ∈ regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P) :=
        C2KerrPuncturedCollarEmbeddings.target_subset_regular P t.1 false posU
          ((C2KerrPuncturedCollarEmbeddings.patch P t.1 false posU).map_source hx_patch)
      have hxef_z : (xef.2 : E3) 2 = (x.2 : E3) 2 := by
        dsimp only [xef]; rw [C2KerrPuncturedCollarEmbeddings.patch_apply]
        cases t.1 <;> rfl
      have hxef_np : xef.2 ≠ north ∧ xef.2 ≠ south := by
        have hsq := sphere_coords_sq_sum x.2
        have hlt : ((x.2 : E3) 2) ^ 2 < 1 := by
          rcases lt_or_eq_of_le (show ((x.2 : E3) 2) ^ 2 ≤ 1 by nlinarith [sq_nonneg ((x.2 : E3) 0), sq_nonneg ((x.2 : E3) 1)])
            with hlt | heq
          · exact hlt
          · exfalso
            have h0 : (x.2 : E3) 0 = 0 := by nlinarith [sq_nonneg ((x.2 : E3) 0), sq_nonneg ((x.2 : E3) 1)]
            have h1 : (x.2 : E3) 1 = 0 := by nlinarith [sq_nonneg ((x.2 : E3) 0), sq_nonneg ((x.2 : E3) 1)]
            rcases sq_eq_one_iff.mp heq with h2 | h2
            · apply (hu_np n).1; apply Subtype.ext; ext i
              fin_cases i <;> simp [x, C2GlobalSphereVolume.spacetimeStereo, C2GlobalSphereVolume.stereo, north, vec3] at h0 h1 h2 ⊢ <;> assumption
            · apply (hu_np n).2; apply Subtype.ext; ext i
              fin_cases i <;> simp [x, C2GlobalSphereVolume.spacetimeStereo, C2GlobalSphereVolume.stereo, south, north, vec3] at h0 h1 h2 ⊢ <;> assumption
        constructor
        · intro he; have h2 := congrArg (fun q : Sphere => (q : E3) 2) he
          dsimp only at h2; rw [hxef_z] at h2; simp [north, vec3] at h2; nlinarith
        · intro he; have h2 := congrArg (fun q : Sphere => (q : E3) 2) he
          dsimp only at h2; rw [hxef_z] at h2; simp [south, north, vec3] at h2; nlinarith
      obtain ⟨θ, φ, hq, hsn⟩ := sphere_exists_nonpolar_euler xef.2 hxef_np.1 hxef_np.2
      let y : E4 := ![xef.1 0, xef.1 1, θ, φ]
      have hEP : EulerPoint y = xef := by
        apply Prod.ext
        · ext i; fin_cases i <;> rfl
        · exact hq
      have hreg : y ∈ eulerRegularSet P := by
        change EulerPoint y ∈ regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P)
        rwa [hEP]
      refine ⟨y, hreg, hsn, ?_⟩
      change parameter P (.corner t) x = parameter P (.ef c') (EulerPoint y)
      rw [hEP]
      exact collar_leaf_diagram P t false posU x hx_col hx_patch
    choose y hy using hex
    exact ⟨u, c', y, hu_lim, hu_tgt, hy⟩

/-! #### Section 6.2: General Local `C³` Isometry Pullback of Levi-Civita Connection, Riemann Tensor, Curvature Contractions, & Covariant Derivatives -/

/-- Inverse matrix of a `4 × 4` symmetric metric table `M : Fin 4 → Fin 4 → ℝ`. -/
def mat4Inv (M : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  (Matrix.of M)⁻¹ i j

/-- Coordinate Levi-Civita Christoffel symbols of any `4 × 4` coordinate metric `g`. -/
def coordChristoffelOf (g : E4 → Fin 4 → Fin 4 → ℝ) (x : E4) (lam μ ν : Fin 4) : ℝ :=
  ∑ σ, mat4Inv (g x) lam σ *
    ((coordinateD (fun y => g y σ ν) x μ +
      coordinateD (fun y => g y σ μ) x ν -
      coordinateD (fun y => g y μ ν) x σ) / 2)

/-- Coordinate Riemann tensor `R^rho_{σ μ ν}` of any connection table `Γ`. -/
def coordRiemannOf (Γ : E4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : E4) (rho σ μ ν : Fin 4) : ℝ :=
  coordinateD (fun y => Γ y rho ν σ) x μ -
  coordinateD (fun y => Γ y rho μ σ) x ν +
  ∑ lam, (Γ x rho μ lam * Γ x lam ν σ - Γ x rho ν lam * Γ x lam μ σ)

/-- Coordinate lowered Riemann tensor `R_{α β μ ν}` of `g`. -/
def coordRiemannLowOf (g : E4 → Fin 4 → Fin 4 → ℝ) (x : E4) (α β μ ν : Fin 4) : ℝ :=
  ∑ rho, g x α rho * coordRiemannOf (coordChristoffelOf g) x rho β μ ν

/-- Coordinate Ricci tensor `R_{σ ν} = ∑ μ, R^μ_{σ μ ν}` of `g`. -/
def coordRicciOf (g : E4 → Fin 4 → Fin 4 → ℝ) (x : E4) (σ ν : Fin 4) : ℝ :=
  ∑ μ, coordRiemannOf (coordChristoffelOf g) x μ σ μ ν

/-- Coordinate Kretschmann scalar `R_{α β γ δ} R^{α β γ δ}` of `g`. -/
def coordKretschmannOf (g : E4 → Fin 4 → Fin 4 → ℝ) (x : E4) : ℝ :=
  ∑ α, ∑ β, ∑ γ, ∑ δ, ∑ α', ∑ β', ∑ γ', ∑ δ',
    mat4Inv (g x) α α' * mat4Inv (g x) β β' *
    mat4Inv (g x) γ γ' * mat4Inv (g x) δ δ' *
    coordRiemannLowOf g x α β γ δ * coordRiemannLowOf g x α' β' γ' δ'

/-- Coordinate oriented dual Weyl contraction `R_{α β γ δ} (*R)^{α β γ δ}` of `g`
using the coordinate volume density `√|det g|` and Levi-Civita symbol `leviCivita4`. -/
def coordDualKretschmannOf (g : E4 → Fin 4 → Fin 4 → ℝ) (x : E4) : ℝ :=
  (1 / (2 * √|(Matrix.of (g x)).det|)) *
    ∑ α, ∑ β, ∑ γ, ∑ δ, ∑ α', ∑ β', ∑ ρ, ∑ σ,
      leviCivita4 γ δ ρ σ *
      mat4Inv (g x) α α' * mat4Inv (g x) β β' *
      coordRiemannLowOf g x α β γ δ * coordRiemannLowOf g x α' β' ρ σ

private lemma mat4Inv_mul {M : Fin 4 → Fin 4 → ℝ} (hdet : (Matrix.of M).det ≠ 0) (i j : Fin 4) :
    ∑ k, mat4Inv M i k * M k j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul (Matrix.of M) (isUnit_iff_ne_zero.mpr hdet)) i) j
  simpa [mat4Inv, Matrix.mul_apply, Matrix.one_apply] using h

private lemma mul_mat4Inv {M : Fin 4 → Fin 4 → ℝ} (hdet : (Matrix.of M).det ≠ 0) (i j : Fin 4) :
    ∑ k, M i k * mat4Inv M k j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv (Matrix.of M) (isUnit_iff_ne_zero.mpr hdet)) i) j
  simpa [mat4Inv, Matrix.mul_apply, Matrix.one_apply] using h

private lemma mat4_det_contDiffAt {M : E4 → Fin 4 → Fin 4 → ℝ} {x : E4} {n : WithTop ℕ∞}
    (hM : ∀ i j, ContDiffAt ℝ n (fun y => M y i j) x) :
    ContDiffAt ℝ n (fun y => (Matrix.of (M y)).det) x := by
  have hdet_eq : (fun y => (Matrix.of (M y)).det) =
      fun y => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (M y (σ 0) 0 * M y (σ 1) 1 * M y (σ 2) 2 * M y (σ 3) 3) := by
    funext y; rw [Matrix.det_apply]
    apply Finset.sum_congr rfl; intro σ _
    rw [Units.smul_def, zsmul_eq_mul, Fin.prod_univ_four]
    simp only [Matrix.of_apply]
  rw [hdet_eq]
  exact ContDiffAt.sum fun σ _ =>
    contDiffAt_const.mul ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))

private lemma mat4Inv_contDiffAt {M : E4 → Fin 4 → Fin 4 → ℝ} {x : E4} {n : WithTop ℕ∞}
    (hM : ∀ i j, ContDiffAt ℝ n (fun y => M y i j) x) (hdet : (Matrix.of (M x)).det ≠ 0) (i j : Fin 4) :
    ContDiffAt ℝ n (fun y => mat4Inv (M y) i j) x := by
  have hdetC := mat4_det_contDiffAt hM
  have hadjC : ContDiffAt ℝ n (fun y => (Matrix.of (M y)).adjugate i j) x := by
    have heq : (fun y => (Matrix.of (M y)).adjugate i j) =
        fun y => (Matrix.of (fun r c => if r = j then (if c = i then (1 : ℝ) else 0) else M y r c)).det := by
      funext y
      rw [Matrix.adjugate_apply]
      congr 1; ext r c
      by_cases hr : r = j
      · subst hr; simp [Matrix.updateRow_self, Pi.single_apply]
      · simp [hr]
    rw [heq]
    apply mat4_det_contDiffAt
    intro r c
    by_cases hr : r = j
    · subst hr; simp only [if_true]; exact contDiffAt_const
    · simp only [hr, if_false]; exact hM r c
  have hev : (fun y => mat4Inv (M y) i j) =ᶠ[𝓝 x]
      fun y => ((Matrix.of (M y)).det)⁻¹ * (Matrix.of (M y)).adjugate i j := by
    filter_upwards [(hdetC.continuousAt).eventually (isOpen_ne.mem_nhds hdet)] with y hy
    unfold mat4Inv
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((hdetC.inv hdet).mul hadjC).congr_of_eventuallyEq hev

private lemma coordinateD_contDiffAt_of_contDiffAt {f : E4 → ℝ} {x : E4} {k : ℕ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) f x) (μ : Fin 4) :
    ContDiffAt ℝ (k : ℕ) (fun y => coordinateD f y μ) x := by
  have hopen : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
    obtain ⟨U, hU, hC⟩ := hf.contDiffOn (m := (k + 1 : ℕ)) le_rfl (by simp)
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
    filter_upwards [hVo.mem_nhds hxV] with y hy
    exact ((hC.mono hVU).contDiffAt (hVo.mem_nhds hy)).differentiableAt (by simp)
  have hev : (fun y => coordinateD f y μ) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f y (coordinateVector μ) := by
    filter_upwards [hopen] with y hy
    exact C2KerrNativeFieldMetricCompatibility.coordinateD_fderiv f y hy μ
  have hfd : ContDiffAt ℝ (k : ℕ) (fderiv ℝ f) x :=
    hf.fderiv_right (m := (k : ℕ)) (by norm_cast)
  exact (hfd.clm_apply contDiffAt_const).congr_of_eventuallyEq hev

private lemma coordinateD_chain_rule {F : E4 → ℝ} {φ : E4 → E4} {y : E4}
    (hF : DifferentiableAt ℝ F (φ y)) (hφ : DifferentiableAt ℝ φ y) (μ : Fin 4) :
    coordinateD (F ∘ φ) y μ =
      ∑ a : Fin 4, coordinateD F (φ y) a * (fderiv ℝ φ y (coordinateVector μ)) a := by
  rw [C2KerrNativeFieldMetricCompatibility.coordinateD_fderiv (F ∘ φ) y (hF.comp y hφ) μ,
    fderiv_comp y hF hφ, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_coords]
  apply Finset.sum_congr rfl; intro a _
  rw [C2KerrNativeFieldMetricCompatibility.coordinateD_fderiv F (φ y) hF a]

private lemma hasDerivAt_update_of_differentiableAt {f : E4 → ℝ} {y : E4}
    (hf : DifferentiableAt ℝ f y) (ρ : Fin 4) :
    HasDerivAt (fun t => f (Function.update y ρ t)) (coordinateD f y ρ) (y ρ) := by
  have hupd : HasDerivAt (fun t : ℝ => Function.update y ρ t) (coordinateVector ρ) (y ρ) := by
    rw [hasDerivAt_pi]
    intro i
    by_cases hi : i = ρ
    · subst hi; simpa [coordinateVector, Function.update_self] using hasDerivAt_id (y i)
    · simpa [coordinateVector, Function.update_of_ne hi, hi] using hasDerivAt_const (y ρ) (y i)
  have h1 : HasFDerivAt f (fderiv ℝ f y) (Function.update y ρ (y ρ)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  have h2 := h1.comp_hasDerivAt (y ρ) hupd
  rw [← C2KerrNativeFieldMetricCompatibility.coordinateD_fderiv f y hf ρ] at h2
  exact h2

private lemma eventually_update_of_nhds {P : E4 → Prop} {y : E4} (hP : ∀ᶠ z in 𝓝 y, P z) (ρ : Fin 4) :
    ∀ᶠ t in 𝓝 (y ρ), P (Function.update y ρ t) := by
  have hupd : ContinuousAt (fun t : ℝ => Function.update y ρ t) (y ρ) :=
    continuousAt_pi.mpr fun i => by
      by_cases hi : i = ρ
      · subst hi; simp only [Function.update_self]; exact continuousAt_id
      · simp only [Function.update_of_ne hi]; exact continuousAt_const
  exact hupd.eventually (by dsimp only; rw [Function.update_eq_self]; exact hP)

private lemma jacobian_symm_D2 {φ : E4 → E4} {y : E4} (hφ : ContDiffAt ℝ 2 φ y) (a μ ν : Fin 4) :
    coordinateD (fun z => (fderiv ℝ φ z (coordinateVector ν)) a) y μ =
    coordinateD (fun z => (fderiv ℝ φ z (coordinateVector μ)) a) y ν := by
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    (hφ.fderiv_right (m := 1) (by rfl)).differentiableAt (by simp)
  have heq : ∀ α β : Fin 4,
      coordinateD (fun z => (fderiv ℝ φ z (coordinateVector β)) a) y α =
        (fderiv ℝ (fderiv ℝ φ) y (coordinateVector α) (coordinateVector β)) a := by
    intro α β
    have hclm : HasFDerivAt (fun z => fderiv ℝ φ z (coordinateVector β))
        ((fderiv ℝ (fderiv ℝ φ) y).flip (coordinateVector β)) y := by
      have h1 := hD.hasFDerivAt.clm_apply (hasFDerivAt_const (coordinateVector β) y)
      convert h1 using 1
      ext v; simp
    have hcomp := (proj4 a).hasFDerivAt.comp y hclm
    change coordinateD (proj4 a ∘ fun z => fderiv ℝ φ z (coordinateVector β)) y α = _
    rw [C2KerrNativeFieldMetricCompatibility.coordinateD_fderiv _ y hcomp.differentiableAt α, hcomp.fderiv]
    simp [proj4]
  rw [heq μ ν, heq ν μ]
  exact congrFun (hφ.isSymmSndFDerivAt (by simp) (coordinateVector μ) (coordinateVector ν)) a

private lemma christoffel_pullback_of_isometry
    {g₁ g₂ : E4 → Fin 4 → Fin 4 → ℝ} {φ : E4 → E4} {y₀ : E4}
    (_hsym₁ : ∀ y i j, g₁ y i j = g₁ y j i) (hsym₂ : ∀ z a b, g₂ z a b = g₂ z b a)
    (hg₁ : ∀ i j, ContDiffAt ℝ 2 (fun y => g₁ y i j) y₀)
    (hg₂ : ∀ a b, ContDiffAt ℝ 2 (fun z => g₂ z a b) (φ y₀))
    (hdet₁ : (Matrix.of (g₁ y₀)).det ≠ 0) (hdet₂ : (Matrix.of (g₂ (φ y₀))).det ≠ 0)
    (hφ : ContDiffAt ℝ 3 φ y₀)
    (hmatch : ∀ᶠ y in 𝓝 y₀, ∀ μ ν : Fin 4,
      g₁ y μ ν = ∑ a, ∑ b, g₂ (φ y) a b *
        (fderiv ℝ φ y (coordinateVector μ)) a * (fderiv ℝ φ y (coordinateVector ν)) b) :
    ∀ᶠ y in 𝓝 y₀, ∀ a μ ν : Fin 4,
      ∑ lam, (fderiv ℝ φ y (coordinateVector lam)) a * coordChristoffelOf g₁ y lam μ ν =
        ∑ b, ∑ c, coordChristoffelOf g₂ (φ y) a b c *
          (fderiv ℝ φ y (coordinateVector μ)) b * (fderiv ℝ φ y (coordinateVector ν)) c +
        coordinateD (fun z => (fderiv ℝ φ z (coordinateVector ν)) a) y μ := by
  have hφ_ev : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ 2 φ y := by
    obtain ⟨U, hU, hC⟩ := hφ.contDiffOn (m := 3) le_rfl (by simp)
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hyV⟩
    filter_upwards [hVo.mem_nhds hyV] with y hy
    exact ((hC.mono hVU).contDiffAt (hVo.mem_nhds hy)).of_le (by norm_num)
  have hg₁_ev : ∀ᶠ y in 𝓝 y₀, ∀ i j, DifferentiableAt ℝ (fun z => g₁ z i j) y := by
    have hall : ∀ i j : Fin 4, ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ (fun z => g₁ z i j) y := by
      intro i j
      obtain ⟨U, hU, hC⟩ := (hg₁ i j).contDiffOn (m := 2) le_rfl (by simp)
      rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hyV⟩
      filter_upwards [hVo.mem_nhds hyV] with y hy
      exact ((hC.mono hVU).contDiffAt (hVo.mem_nhds hy)).differentiableAt (by simp)
    rw [eventually_all]; intro i; rw [eventually_all]; intro j; exact hall i j
  have hg₂_ev : ∀ᶠ y in 𝓝 y₀, ∀ a b, DifferentiableAt ℝ (fun z => g₂ z a b) (φ y) := by
    have hall : ∀ a b : Fin 4, ∀ᶠ z in 𝓝 (φ y₀), DifferentiableAt ℝ (fun w => g₂ w a b) z := by
      intro a b
      obtain ⟨U, hU, hC⟩ := (hg₂ a b).contDiffOn (m := 2) le_rfl (by simp)
      rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hzV⟩
      filter_upwards [hVo.mem_nhds hzV] with z hz
      exact ((hC.mono hVU).contDiffAt (hVo.mem_nhds hz)).differentiableAt (by simp)
    have hcomb : ∀ᶠ z in 𝓝 (φ y₀), ∀ a b, DifferentiableAt ℝ (fun w => g₂ w a b) z := by
      rw [eventually_all]; intro a; rw [eventually_all]; intro b; exact hall a b
    exact hφ.continuousAt.eventually hcomb
  have hdet₁_ev : ∀ᶠ y in 𝓝 y₀, (Matrix.of (g₁ y)).det ≠ 0 :=
    ((mat4_det_contDiffAt hg₁).continuousAt).eventually (isOpen_ne.mem_nhds hdet₁)
  have hdet₂_ev : ∀ᶠ y in 𝓝 y₀, (Matrix.of (g₂ (φ y))).det ≠ 0 :=
    hφ.continuousAt.eventually (((mat4_det_contDiffAt hg₂).continuousAt).eventually (isOpen_ne.mem_nhds hdet₂))
  filter_upwards [hmatch.eventually_nhds, hφ_ev, hg₁_ev, hg₂_ev, hdet₁_ev, hdet₂_ev]
    with y hmy hφy hg₁y hg₂y hd₁y hd₂y
  let J : E4 → Fin 4 → Fin 4 → ℝ := fun z a μ => (fderiv ℝ φ z (coordinateVector μ)) a
  have hJ_diff : ∀ a μ : Fin 4, DifferentiableAt ℝ (fun z => J z a μ) y := by
    intro a μ
    have hD : DifferentiableAt ℝ (fderiv ℝ φ) y :=
      (hφy.fderiv_right (m := 1) (by rfl)).differentiableAt (by simp)
    exact (proj4 a).differentiableAt.comp y (hD.clm_apply (differentiableAt_const _))
  -- Step 1: Differentiate g₁ μ ν = ∑ a b, g₂(φ y) a b * J a μ * J b ν along e_ρ
  have hdg : ∀ ρ μ ν : Fin 4,
      coordinateD (fun z => g₁ z μ ν) y ρ =
        ∑ a, ∑ b, (∑ c, coordinateD (fun w => g₂ w a b) (φ y) c * J y c ρ) * J y a μ * J y b ν +
        ∑ a, ∑ b, g₂ (φ y) a b * coordinateD (fun z => J z a μ) y ρ * J y b ν +
        ∑ a, ∑ b, g₂ (φ y) a b * J y a μ * coordinateD (fun z => J z b ν) y ρ := by
    intro ρ μ ν
    have hev_μν : (fun z => g₁ z μ ν) =ᶠ[𝓝 y]
        fun z => ∑ a, ∑ b, g₂ (φ z) a b * J z a μ * J z b ν := by
      filter_upwards [hmy] with z hz; exact hz μ ν
    have hcd_eq : coordinateD (fun z => g₁ z μ ν) y ρ =
        coordinateD (fun z => ∑ a, ∑ b, g₂ (φ z) a b * J z a μ * J z b ν) y ρ := by
      unfold coordinateD
      apply Filter.EventuallyEq.deriv_eq
      have hupd : ContinuousAt (fun t : ℝ => Function.update y ρ t) (y ρ) :=
        continuousAt_pi.mpr fun i => by
          by_cases hi : i = ρ
          · subst hi; simp only [Function.update_self]; exact continuousAt_id
          · simp only [Function.update_of_ne hi]; exact continuousAt_const
      have hself : Function.update y ρ (y ρ) = y := Function.update_eq_self ρ y
      filter_upwards [hupd.eventually (hself.symm ▸ hev_μν)] with t ht
      exact ht
    rw [hcd_eq]
    have hterm : ∀ a b : Fin 4,
        HasDerivAt (fun t => g₂ (φ (Function.update y ρ t)) a b *
            J (Function.update y ρ t) a μ * J (Function.update y ρ t) b ν)
          (((∑ c, coordinateD (fun w => g₂ w a b) (φ y) c * J y c ρ) * J y a μ +
            g₂ (φ y) a b * coordinateD (fun z => J z a μ) y ρ) * J y b ν +
           g₂ (φ y) a b * J y a μ * coordinateD (fun z => J z b ν) y ρ) (y ρ) := by
      intro a b
      have h1 : HasDerivAt (fun t => g₂ (φ (Function.update y ρ t)) a b)
          (∑ c, coordinateD (fun w => g₂ w a b) (φ y) c * J y c ρ) (y ρ) :=
        (hasDerivAt_update_of_differentiableAt ((hg₂y a b).comp y (hφy.differentiableAt (by simp))) ρ).congr_deriv
          (coordinateD_chain_rule (hg₂y a b) (hφy.differentiableAt (by simp)) ρ)
      have h2 := hasDerivAt_update_of_differentiableAt (hJ_diff a μ) ρ
      have h3 := hasDerivAt_update_of_differentiableAt (hJ_diff b ν) ρ
      simpa only [Function.update_eq_self] using (h1.fun_mul h2).fun_mul h3
    have hsum : HasDerivAt (fun t => ∑ a, ∑ b, g₂ (φ (Function.update y ρ t)) a b *
          J (Function.update y ρ t) a μ * J (Function.update y ρ t) b ν)
        (∑ a, ∑ b, (((∑ c, coordinateD (fun w => g₂ w a b) (φ y) c * J y c ρ) * J y a μ +
          g₂ (φ y) a b * coordinateD (fun z => J z a μ) y ρ) * J y b ν +
         g₂ (φ y) a b * J y a μ * coordinateD (fun z => J z b ν) y ρ)) (y ρ) :=
      HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => hterm a b
    change deriv (fun t => ∑ a, ∑ b, g₂ (φ (Function.update y ρ t)) a b *
        J (Function.update y ρ t) a μ * J (Function.update y ρ t) b ν) (y ρ) = _
    rw [hsum.deriv]
    simp_rw [add_mul, Finset.sum_add_distrib]
  -- Step 2: Koszul first-kind combination cancels symmetric D²φ except J^a_σ * ∂_μ J^b_ν
  have hkos : ∀ σ μ ν : Fin 4,
      (coordinateD (fun z => g₁ z σ ν) y μ + coordinateD (fun z => g₁ z σ μ) y ν -
        coordinateD (fun z => g₁ z μ ν) y σ) / 2 =
      ∑ a, ∑ b, ∑ c, ((coordinateD (fun w => g₂ w a c) (φ y) b +
                       coordinateD (fun w => g₂ w a b) (φ y) c -
                       coordinateD (fun w => g₂ w b c) (φ y) a) / 2) *
        J y a σ * J y b μ * J y c ν +
      ∑ a, ∑ b, g₂ (φ y) a b * J y a σ * coordinateD (fun z => J z b ν) y μ := by
    intro σ μ ν
    rw [hdg μ σ ν, hdg ν σ μ, hdg σ μ ν]
    -- Use symmetry of g₂ and symmetry of ∂_α J^a_β = ∂_β J^a_α
    have hJ2 : ∀ a α β : Fin 4, coordinateD (fun z => J z a β) y α = coordinateD (fun z => J z a α) y β :=
      fun a α β => jacobian_symm_D2 hφy a α β
    -- Pair up the 6 D²φ sums:
    have hA1 : (∑ a, ∑ b, g₂ (φ y) a b * coordinateD (fun z => J z a σ) y μ * J y b ν) =
        ∑ a, ∑ b, g₂ (φ y) a b * coordinateD (fun z => J z a μ) y σ * J y b ν := by
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      rw [hJ2 a μ σ]
    have hA2 : (∑ a, ∑ b, g₂ (φ y) a b * coordinateD (fun z => J z a σ) y ν * J y b μ) =
        ∑ a, ∑ b, g₂ (φ y) a b * J y a μ * coordinateD (fun z => J z b ν) y σ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      rw [hsym₂ (φ y) b a, hJ2 b ν σ]; ring
    have hA3 : (∑ a, ∑ b, g₂ (φ y) a b * J y a σ * coordinateD (fun z => J z b μ) y ν) =
        ∑ a, ∑ b, g₂ (φ y) a b * J y a σ * coordinateD (fun z => J z b ν) y μ := by
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      rw [hJ2 b ν μ]
    -- Re-index the 3 ∂g₂ sums cleanly to (a, b, c) with J a σ * J b μ * J c ν
    have hG1 : (∑ a, ∑ b, (∑ c, coordinateD (fun w => g₂ w a b) (φ y) c * J y c μ) * J y a σ * J y b ν) =
        ∑ a, ∑ b, ∑ c, coordinateD (fun w => g₂ w a c) (φ y) b * J y a σ * J y b μ * J y c ν := by
      apply Finset.sum_congr rfl; intro a _
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro c _; ring
    have hG2 : (∑ a, ∑ b, (∑ c, coordinateD (fun w => g₂ w a b) (φ y) c * J y c ν) * J y a σ * J y b μ) =
        ∑ a, ∑ b, ∑ c, coordinateD (fun w => g₂ w a b) (φ y) c * J y a σ * J y b μ * J y c ν := by
      apply Finset.sum_congr rfl; intro a _
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro c _; ring
    have hG3 : (∑ a, ∑ b, (∑ c, coordinateD (fun w => g₂ w a b) (φ y) c * J y c σ) * J y a μ * J y b ν) =
        ∑ a, ∑ b, ∑ c, coordinateD (fun w => g₂ w b c) (φ y) a * J y a σ * J y b μ * J y c ν := by
      simp_rw [Finset.sum_mul]
      calc
        ∑ a, ∑ b, ∑ c, coordinateD (fun w => g₂ w a b) (φ y) c * J y c σ * J y a μ * J y b ν
          = ∑ a, ∑ c, ∑ b, coordinateD (fun w => g₂ w a b) (φ y) c * J y c σ * J y a μ * J y b ν :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ c, ∑ a, ∑ b, coordinateD (fun w => g₂ w a b) (φ y) c * J y c σ * J y a μ * J y b ν :=
            Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro c _; ring
    rw [hA1, hA2, hA3, hG1, hG2, hG3]
    have hcombG :
        ((∑ a, ∑ b, ∑ c, coordinateD (fun w => g₂ w a c) (φ y) b * J y a σ * J y b μ * J y c ν) +
         (∑ a, ∑ b, ∑ c, coordinateD (fun w => g₂ w a b) (φ y) c * J y a σ * J y b μ * J y c ν) -
         (∑ a, ∑ b, ∑ c, coordinateD (fun w => g₂ w b c) (φ y) a * J y a σ * J y b μ * J y c ν)) / 2 =
        ∑ a, ∑ b, ∑ c, ((coordinateD (fun w => g₂ w a c) (φ y) b +
                         coordinateD (fun w => g₂ w a b) (φ y) c -
                         coordinateD (fun w => g₂ w b c) (φ y) a) / 2) *
          J y a σ * J y b μ * J y c ν := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro b _
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro c _; ring
    rw [← hcombG]; ring
  -- Step 3: Contract g₁_{σ lam} Γ₁^lam_{μ ν} = firstKind₁_{σ μ ν} with J^{-1} / g₂^{-1}
  have hg₁_eq : ∀ σ lam : Fin 4, g₁ y σ lam = ∑ d, ∑ e, g₂ (φ y) d e * J y d σ * J y e lam :=
    hmy.self_of_nhds
  -- Lowering Γ₁ recovers hkos: ∑ lam, g₁ σ lam Γ₁^lam_{μ ν} = firstKind₁_{σ μ ν}
  have hlow₁ : ∀ σ μ ν : Fin 4,
      ∑ lam, g₁ y σ lam * coordChristoffelOf g₁ y lam μ ν =
        (coordinateD (fun z => g₁ z σ ν) y μ + coordinateD (fun z => g₁ z σ μ) y ν -
          coordinateD (fun z => g₁ z μ ν) y σ) / 2 := by
    intro σ μ ν
    unfold coordChristoffelOf
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep : ∀ ρ : Fin 4,
        (∑ lam, g₁ y σ lam * (mat4Inv (g₁ y) lam ρ *
          ((coordinateD (fun z => g₁ z ρ ν) y μ + coordinateD (fun z => g₁ z ρ μ) y ν -
            coordinateD (fun z => g₁ z μ ν) y ρ) / 2))) =
        (if σ = ρ then 1 else 0) *
          ((coordinateD (fun z => g₁ z ρ ν) y μ + coordinateD (fun z => g₁ z ρ μ) y ν -
            coordinateD (fun z => g₁ z μ ν) y ρ) / 2) := by
      intro ρ
      rw [← mul_mat4Inv hd₁y σ ρ, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro lam _; ring
    simp_rw [hstep, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  -- Similarly for g₂: ∑ d, g₂ e d * (RHS^d) = hkos RHS!
  -- Wait: use J^T * g₂ * (J Γ₁ - RHS) = 0, and g₁ = J^T g₂ J is invertible, so J is invertible and g₂ is invertible!
  have hdetJ : (Matrix.of (J y)).det ≠ 0 := by
    have hprod : Matrix.of (g₁ y) = (Matrix.of (J y)).transpose * Matrix.of (g₂ (φ y)) * Matrix.of (J y) := by
      ext σ lam
      rw [Matrix.of_apply, hg₁_eq σ lam]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d _; apply Finset.sum_congr rfl; intro e _; ring
    intro hJ0
    apply hd₁y
    rw [hprod, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hJ0, zero_mul, mul_zero]
  intro a μ ν
  let R : Fin 4 → ℝ := fun e =>
    (∑ lam, J y e lam * coordChristoffelOf g₁ y lam μ ν) -
    (∑ b, ∑ c, coordChristoffelOf g₂ (φ y) e b c * J y b μ * J y c ν +
      coordinateD (fun z => J z e ν) y μ)
  -- Show ∑ e, g₂ (φ y) d e * R e = 0 for every d, by contracting with J y d σ (invertible!)
  have hJR0 : ∀ σ : Fin 4, ∑ d, J y d σ * (∑ e, g₂ (φ y) d e * R e) = 0 := by
    intro σ
    have h1 : (∑ d, J y d σ * (∑ e, g₂ (φ y) d e * (∑ lam, J y e lam * coordChristoffelOf g₁ y lam μ ν))) =
        ∑ lam, g₁ y σ lam * coordChristoffelOf g₁ y lam μ ν := by
      simp_rw [Finset.mul_sum, hg₁_eq σ, Finset.sum_mul]
      calc
        ∑ d, ∑ e, ∑ lam, J y d σ * (g₂ (φ y) d e * (J y e lam * coordChristoffelOf g₁ y lam μ ν))
          = ∑ d, ∑ lam, ∑ e, J y d σ * (g₂ (φ y) d e * (J y e lam * coordChristoffelOf g₁ y lam μ ν)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ lam, ∑ d, ∑ e, J y d σ * (g₂ (φ y) d e * (J y e lam * coordChristoffelOf g₁ y lam μ ν)) :=
            Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro lam _; apply Finset.sum_congr rfl; intro d _
            apply Finset.sum_congr rfl; intro e _; ring
    have h2 : (∑ d, J y d σ * (∑ e, g₂ (φ y) d e *
        (∑ b, ∑ c, coordChristoffelOf g₂ (φ y) e b c * J y b μ * J y c ν))) =
        ∑ d, ∑ b, ∑ c, ((coordinateD (fun w => g₂ w d c) (φ y) b +
                         coordinateD (fun w => g₂ w d b) (φ y) c -
                         coordinateD (fun w => g₂ w b c) (φ y) d) / 2) *
          J y d σ * J y b μ * J y c ν := by
      apply Finset.sum_congr rfl; intro d _
      have hlow₂ : ∀ b c : Fin 4,
          ∑ e, g₂ (φ y) d e * coordChristoffelOf g₂ (φ y) e b c =
            (coordinateD (fun w => g₂ w d c) (φ y) b + coordinateD (fun w => g₂ w d b) (φ y) c -
              coordinateD (fun w => g₂ w b c) (φ y) d) / 2 := by
        intro b c; unfold coordChristoffelOf; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        have hs : ∀ ρ : Fin 4,
            (∑ e, g₂ (φ y) d e * (mat4Inv (g₂ (φ y)) e ρ *
              ((coordinateD (fun w => g₂ w ρ c) (φ y) b + coordinateD (fun w => g₂ w ρ b) (φ y) c -
                coordinateD (fun w => g₂ w b c) (φ y) ρ) / 2))) =
            (if d = ρ then 1 else 0) *
              ((coordinateD (fun w => g₂ w ρ c) (φ y) b + coordinateD (fun w => g₂ w ρ b) (φ y) c -
                coordinateD (fun w => g₂ w b c) (φ y) ρ) / 2) := by
          intro ρ; rw [← mul_mat4Inv hd₂y d ρ, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro e _; ring
        simp_rw [hs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      simp_rw [Finset.mul_sum]
      calc
        ∑ e, ∑ b, ∑ c, J y d σ * (g₂ (φ y) d e * (coordChristoffelOf g₂ (φ y) e b c * J y b μ * J y c ν))
          = ∑ b, ∑ e, ∑ c, J y d σ * (g₂ (φ y) d e * (coordChristoffelOf g₂ (φ y) e b c * J y b μ * J y c ν)) :=
            Finset.sum_comm
        _ = ∑ b, ∑ c, ∑ e, J y d σ * (g₂ (φ y) d e * (coordChristoffelOf g₂ (φ y) e b c * J y b μ * J y c ν)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro c _
            rw [← hlow₂ b c, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro e _; ring
    have h3 : (∑ d, J y d σ * (∑ e, g₂ (φ y) d e * coordinateD (fun z => J z e ν) y μ)) =
        ∑ d, ∑ e, g₂ (φ y) d e * J y d σ * coordinateD (fun z => J z e ν) y μ := by
      apply Finset.sum_congr rfl; intro d _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro e _; ring
    have hsplit : (∑ d, J y d σ * (∑ e, g₂ (φ y) d e * R e)) =
        (∑ d, J y d σ * (∑ e, g₂ (φ y) d e * (∑ lam, J y e lam * coordChristoffelOf g₁ y lam μ ν))) -
        ((∑ d, J y d σ * (∑ e, g₂ (φ y) d e * (∑ b, ∑ c, coordChristoffelOf g₂ (φ y) e b c * J y b μ * J y c ν))) +
         (∑ d, J y d σ * (∑ e, g₂ (φ y) d e * coordinateD (fun z => J z e ν) y μ))) := by
      simp_rw [R, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsplit, h1, h2, h3, hlow₁ σ μ ν, hkos σ μ ν]; ring
  -- Multiply hJR0 by mat4Inv (J y) σ d' to get ∑ e, g₂ d' e * R e = 0, then by mat4Inv (g₂) a d' to get R a = 0!
  have hgR0 : ∀ d' : Fin 4, ∑ e, g₂ (φ y) d' e * R e = 0 := by
    intro d'
    have h : ∑ σ, ∑ d, mat4Inv (J y) σ d' * (J y d σ * (∑ e, g₂ (φ y) d e * R e)) = 0 := by
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [← Finset.mul_sum, hJR0 σ, mul_zero]
    rw [Finset.sum_comm] at h
    have hred : ∀ d : Fin 4,
        (∑ σ, mat4Inv (J y) σ d' * (J y d σ * (∑ e, g₂ (φ y) d e * R e))) =
        (if d = d' then 1 else 0) * (∑ e, g₂ (φ y) d e * R e) := by
      intro d
      rw [← mul_mat4Inv hdetJ d d', Finset.sum_mul]
      apply Finset.sum_congr rfl; intro σ _; ring
    simp_rw [hred, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact h
  have hRa0 : R a = 0 := by
    have h := Finset.sum_eq_zero fun d' (_ : d' ∈ Finset.univ) =>
      show mat4Inv (g₂ (φ y)) a d' * (∑ e, g₂ (φ y) d' e * R e) = 0 by rw [hgR0 d', mul_zero]
    simp_rw [Finset.mul_sum] at h
    rw [Finset.sum_comm] at h
    have hred : ∀ e : Fin 4,
        (∑ d', mat4Inv (g₂ (φ y)) a d' * (g₂ (φ y) d' e * R e)) = (if a = e then 1 else 0) * R e := by
      intro e
      rw [← mat4Inv_mul hd₂y a e, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d' _; ring
    simp_rw [hred, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    exact h
  exact sub_eq_zero.mp hRa0

private lemma sum_contract2 (M : Fin 4 → Fin 4 → ℝ) (J : Fin 4 → Fin 4 → ℝ)
    (f g : Fin 4 → ℝ) :
    (∑ α, ∑ α', M α α' * (∑ a, f a * J a α) * (∑ a', g a' * J a' α')) =
    ∑ a, ∑ a', (∑ α, ∑ α', M α α' * J a α * J a' α') * f a * g a' := by
  have hexp : ∀ α α',
      M α α' * (∑ a, f a * J a α) * (∑ a', g a' * J a' α') =
      ∑ a, ∑ a', (M α α' * J a α * J a' α') * f a * g a' := by
    intro α α'
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a' _; ring
  simp_rw [hexp]
  calc
    ∑ α, ∑ α', ∑ a, ∑ a', (M α α' * J a α * J a' α') * f a * g a'
      = ∑ α, ∑ a, ∑ α', ∑ a', (M α α' * J a α * J a' α') * f a * g a' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ α, ∑ α', ∑ a', (M α α' * J a α * J a' α') * f a * g a' := Finset.sum_comm
    _ = ∑ a, ∑ α, ∑ a', ∑ α', (M α α' * J a α * J a' α') * f a * g a' := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ a', ∑ α, ∑ α', (M α α' * J a α * J a' α') * f a * g a' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro a' _
        simp_rw [Finset.sum_mul]

private lemma sum_contract_lc4 (J : Fin 4 → Fin 4 → ℝ) (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ γ, ∑ δ, ∑ ρ, ∑ σ, leviCivita4 γ δ ρ σ *
      (∑ c, ∑ d, A c d * J c γ * J d δ) * (∑ r, ∑ s, B r s * J r ρ * J s σ)) =
    ∑ c, ∑ d, ∑ r, ∑ s,
      (∑ γ, ∑ δ, ∑ ρ, ∑ σ, leviCivita4 γ δ ρ σ * J c γ * J d δ * J r ρ * J s σ) * A c d * B r s := by
  have h1 : ∀ γ δ ρ σ,
      leviCivita4 γ δ ρ σ * (∑ c, ∑ d, A c d * J c γ * J d δ) * (∑ r, ∑ s, B r s * J r ρ * J s σ) =
      ∑ c, ∑ d, ∑ r, ∑ s, (leviCivita4 γ δ ρ σ * J c γ * J d δ * J r ρ * J s σ) * A c d * B r s := by
    intro γ δ ρ σ
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro c _
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _; ring
  simp_rw [h1]
  have swap4 : ∀ (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∑ γ, ∑ δ, ∑ ρ, ∑ σ, ∑ x, F γ δ ρ σ x) = ∑ x, ∑ γ, ∑ δ, ∑ ρ, ∑ σ, F γ δ ρ σ x := by
    intro F
    calc
      ∑ γ, ∑ δ, ∑ ρ, ∑ σ, ∑ x, F γ δ ρ σ x
        = ∑ γ, ∑ δ, ∑ ρ, ∑ x, ∑ σ, F γ δ ρ σ x := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ γ, ∑ δ, ∑ x, ∑ ρ, ∑ σ, F γ δ ρ σ x := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ γ, ∑ x, ∑ δ, ∑ ρ, ∑ σ, F γ δ ρ σ x := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x, ∑ γ, ∑ δ, ∑ ρ, ∑ σ, F γ δ ρ σ x := Finset.sum_comm
  rw [swap4]; apply Finset.sum_congr rfl; intro c _
  rw [swap4]; apply Finset.sum_congr rfl; intro d _
  rw [swap4]; apply Finset.sum_congr rfl; intro r _
  rw [swap4]; apply Finset.sum_congr rfl; intro s _
  simp_rw [Finset.sum_mul]

private lemma sum_pull_1_of_4 (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ b, ∑ c, ∑ d, ∑ a, F a b c d := by
  calc
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ b, ∑ a, ∑ c, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, F a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ a, F a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma sum_pull_1_of_3 (F : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ b, ∑ c, ∑ a, F a b c := by
  calc
    ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ a, ∑ c, F a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, F a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma sum_pull_last_of_7 (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ x1, ∑ x2, ∑ x3, ∑ x4, ∑ x5, ∑ x6, ∑ y, G x1 x2 x3 x4 x5 x6 y) =
    ∑ y, ∑ x1, ∑ x2, ∑ x3, ∑ x4, ∑ x5, ∑ x6, G x1 x2 x3 x4 x5 x6 y := by
  calc
    _ = ∑ x1, ∑ x2, ∑ x3, ∑ x4, ∑ x5, ∑ y, ∑ x6, G x1 x2 x3 x4 x5 x6 y := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x1, ∑ x2, ∑ x3, ∑ x4, ∑ y, ∑ x5, ∑ x6, G x1 x2 x3 x4 x5 x6 y := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x1, ∑ x2, ∑ x3, ∑ y, ∑ x4, ∑ x5, ∑ x6, G x1 x2 x3 x4 x5 x6 y := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x1, ∑ x2, ∑ y, ∑ x3, ∑ x4, ∑ x5, ∑ x6, G x1 x2 x3 x4 x5 x6 y := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x1, ∑ y, ∑ x2, ∑ x3, ∑ x4, ∑ x5, ∑ x6, G x1 x2 x3 x4 x5 x6 y := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private lemma sum_pull_last_of_5 (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ x1, ∑ x2, ∑ x3, ∑ x4, ∑ y, G x1 x2 x3 x4 y) =
    ∑ y, ∑ x1, ∑ x2, ∑ x3, ∑ x4, G x1 x2 x3 x4 y := by
  calc
    _ = ∑ x1, ∑ x2, ∑ x3, ∑ y, ∑ x4, G x1 x2 x3 x4 y := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x1, ∑ x2, ∑ y, ∑ x3, ∑ x4, G x1 x2 x3 x4 y := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x1, ∑ y, ∑ x2, ∑ x3, ∑ x4, G x1 x2 x3 x4 y := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private lemma sum8_interleave (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a, ∑ a', ∑ b, ∑ b', ∑ c, ∑ c', ∑ d, ∑ d', F a a' b b' c c' d d') =
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ a', ∑ b', ∑ c', ∑ d', F a a' b b' c c' d d' := by
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
  calc
    ∑ a', ∑ b', ∑ c, ∑ c', ∑ d, ∑ d', F a a' b b' c c' d d'
      = ∑ a', ∑ c, ∑ b', ∑ c', ∑ d, ∑ d', F a a' b b' c c' d d' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a', ∑ b', ∑ c', ∑ d, ∑ d', F a a' b b' c c' d d' := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a', ∑ b', ∑ c', ∑ d', F a a' b b' c c' d d' := by
        apply Finset.sum_congr rfl; intro c _
        calc
          _ = ∑ a', ∑ b', ∑ d, ∑ c', ∑ d', F a a' b b' c c' d d' := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a', ∑ d, ∑ b', ∑ c', ∑ d', F a a' b b' c c' d d' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm

private lemma riemann_pullback_of_isometry
    {g₁ g₂ : E4 → Fin 4 → Fin 4 → ℝ} {φ : E4 → E4} {y₀ : E4}
    (hsym₁ : ∀ y i j, g₁ y i j = g₁ y j i) (hsym₂ : ∀ z a b, g₂ z a b = g₂ z b a)
    (hg₁ : ∀ i j, ContDiffAt ℝ 3 (fun y => g₁ y i j) y₀)
    (hg₂ : ∀ a b, ContDiffAt ℝ 3 (fun z => g₂ z a b) (φ y₀))
    (hdet₁ : (Matrix.of (g₁ y₀)).det ≠ 0) (hdet₂ : (Matrix.of (g₂ (φ y₀))).det ≠ 0)
    (hφ : ContDiffAt ℝ 4 φ y₀)
    (hmatch : ∀ᶠ y in 𝓝 y₀, ∀ μ ν : Fin 4,
      g₁ y μ ν = ∑ a, ∑ b, g₂ (φ y) a b *
        (fderiv ℝ φ y (coordinateVector μ)) a * (fderiv ℝ φ y (coordinateVector ν)) b) :
    let J : Fin 4 → Fin 4 → ℝ := fun a μ => (fderiv ℝ φ y₀ (coordinateVector μ)) a
    (Matrix.of J).det ≠ 0 ∧
    (∀ a a' : Fin 4, ∑ α, ∑ α', mat4Inv (g₁ y₀) α α' * J a α * J a' α' = mat4Inv (g₂ (φ y₀)) a a') ∧
    (∀ a σ μ ν : Fin 4,
      ∑ lam, J a lam * coordRiemannOf (coordChristoffelOf g₁) y₀ lam σ μ ν =
      ∑ b, ∑ c, ∑ d, coordRiemannOf (coordChristoffelOf g₂) (φ y₀) a b c d * J b σ * J c μ * J d ν) ∧
    (∀ α β γ δ : Fin 4,
      coordRiemannLowOf g₁ y₀ α β γ δ =
      ∑ a, ∑ b, ∑ c, ∑ d, coordRiemannLowOf g₂ (φ y₀) a b c d * J a α * J b β * J c γ * J d δ) := by
  intro J
  let Jf : E4 → Fin 4 → Fin 4 → ℝ := fun z a μ => (fderiv ℝ φ z (coordinateVector μ)) a
  have hchr := christoffel_pullback_of_isometry hsym₁ hsym₂
    (fun i j => (hg₁ i j).of_le (by norm_num)) (fun a b => (hg₂ a b).of_le (by norm_num))
    hdet₁ hdet₂ (hφ.of_le (by norm_num)) hmatch
  have hJ_c3 : ∀ a μ : Fin 4, ContDiffAt ℝ 3 (fun z => Jf z a μ) y₀ := fun a μ =>
    (proj4 a).contDiff.contDiffAt.comp y₀ ((hφ.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const)
  have hΓ₁_c2 : ∀ lam μ ν : Fin 4, ContDiffAt ℝ 2 (fun y => coordChristoffelOf g₁ y lam μ ν) y₀ := by
    intro lam μ ν; unfold coordChristoffelOf
    refine ContDiffAt.sum fun σ _ => (mat4Inv_contDiffAt (fun i j => (hg₁ i j).of_le (by norm_num)) hdet₁ lam σ).mul ?_
    exact (((coordinateD_contDiffAt_of_contDiffAt (k := 2) (hg₁ σ ν) μ).add
      (coordinateD_contDiffAt_of_contDiffAt (k := 2) (hg₁ σ μ) ν)).sub
      (coordinateD_contDiffAt_of_contDiffAt (k := 2) (hg₁ μ ν) σ)).div_const 2
  have hΓ₂_c2 : ∀ a b c : Fin 4, ContDiffAt ℝ 2 (fun z => coordChristoffelOf g₂ z a b c) (φ y₀) := by
    intro a b c; unfold coordChristoffelOf
    refine ContDiffAt.sum fun σ _ => (mat4Inv_contDiffAt (fun i j => (hg₂ i j).of_le (by norm_num)) hdet₂ a σ).mul ?_
    exact (((coordinateD_contDiffAt_of_contDiffAt (k := 2) (hg₂ σ c) b).add
      (coordinateD_contDiffAt_of_contDiffAt (k := 2) (hg₂ σ b) c)).sub
      (coordinateD_contDiffAt_of_contDiffAt (k := 2) (hg₂ b c) σ)).div_const 2
  have hdetJ : (Matrix.of J).det ≠ 0 := by
    have hprod : Matrix.of (g₁ y₀) = (Matrix.of J).transpose * Matrix.of (g₂ (φ y₀)) * Matrix.of J := by
      ext σ lam; rw [Matrix.of_apply, hmatch.self_of_nhds σ lam]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, J, Finset.sum_mul]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
    intro h0; apply hdet₁
    rw [hprod, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, mul_zero]
  -- Step 1: Differentiate the Christoffel pullback identity along ρ
  have hdchr : ∀ a ρ μ ν : Fin 4,
      ∑ lam, (coordinateD (fun z => Jf z a lam) y₀ ρ * coordChristoffelOf g₁ y₀ lam μ ν +
              J a lam * coordinateD (fun z => coordChristoffelOf g₁ z lam μ ν) y₀ ρ) =
      ∑ b, ∑ c, ((∑ d, coordinateD (fun w => coordChristoffelOf g₂ w a b c) (φ y₀) d * J d ρ) * J b μ * J c ν +
                 coordChristoffelOf g₂ (φ y₀) a b c * coordinateD (fun z => Jf z b μ) y₀ ρ * J c ν +
                 coordChristoffelOf g₂ (φ y₀) a b c * J b μ * coordinateD (fun z => Jf z c ν) y₀ ρ) +
      coordinateD (fun y => coordinateD (fun z => Jf z a ν) y μ) y₀ ρ := by
    intro a ρ μ ν
    have hev : (fun y => ∑ lam, Jf y a lam * coordChristoffelOf g₁ y lam μ ν) =ᶠ[𝓝 y₀]
        fun y => (∑ b, ∑ c, coordChristoffelOf g₂ (φ y) a b c * Jf y b μ * Jf y c ν) +
                 coordinateD (fun z => Jf z a ν) y μ := by
      filter_upwards [hchr] with y hy; exact hy a μ ν
    have hL : HasDerivAt (fun t => ∑ lam, Jf (Function.update y₀ ρ t) a lam *
        coordChristoffelOf g₁ (Function.update y₀ ρ t) lam μ ν)
        (∑ lam, (coordinateD (fun z => Jf z a lam) y₀ ρ * coordChristoffelOf g₁ y₀ lam μ ν +
                 J a lam * coordinateD (fun z => coordChristoffelOf g₁ z lam μ ν) y₀ ρ)) (y₀ ρ) := by
      refine HasDerivAt.fun_sum fun lam _ => ?_
      have h1 := hasDerivAt_update_of_differentiableAt ((hJ_c3 a lam).differentiableAt (by simp)) ρ
      have h2 := hasDerivAt_update_of_differentiableAt ((hΓ₁_c2 lam μ ν).differentiableAt (by simp)) ρ
      simpa only [Function.update_eq_self] using h1.fun_mul h2
    have hR : HasDerivAt (fun t => (∑ b, ∑ c, coordChristoffelOf g₂ (φ (Function.update y₀ ρ t)) a b c *
          Jf (Function.update y₀ ρ t) b μ * Jf (Function.update y₀ ρ t) c ν) +
          coordinateD (fun z => Jf z a ν) (Function.update y₀ ρ t) μ)
        ((∑ b, ∑ c, ((∑ d, coordinateD (fun w => coordChristoffelOf g₂ w a b c) (φ y₀) d * J d ρ) * J b μ * J c ν +
                     coordChristoffelOf g₂ (φ y₀) a b c * coordinateD (fun z => Jf z b μ) y₀ ρ * J c ν +
                     coordChristoffelOf g₂ (φ y₀) a b c * J b μ * coordinateD (fun z => Jf z c ν) y₀ ρ)) +
         coordinateD (fun y => coordinateD (fun z => Jf z a ν) y μ) y₀ ρ) (y₀ ρ) := by
      have hsum : HasDerivAt (fun t => ∑ b, ∑ c, coordChristoffelOf g₂ (φ (Function.update y₀ ρ t)) a b c *
            Jf (Function.update y₀ ρ t) b μ * Jf (Function.update y₀ ρ t) c ν)
          (∑ b, ∑ c, ((∑ d, coordinateD (fun w => coordChristoffelOf g₂ w a b c) (φ y₀) d * J d ρ) * J b μ * J c ν +
                      coordChristoffelOf g₂ (φ y₀) a b c * coordinateD (fun z => Jf z b μ) y₀ ρ * J c ν +
                      coordChristoffelOf g₂ (φ y₀) a b c * J b μ * coordinateD (fun z => Jf z c ν) y₀ ρ)) (y₀ ρ) := by
        refine HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun c _ => ?_
        have hcomp : DifferentiableAt ℝ ((fun w => coordChristoffelOf g₂ w a b c) ∘ φ) y₀ :=
          ((hΓ₂_c2 a b c).differentiableAt (by simp)).comp y₀ (hφ.differentiableAt (by simp))
        have h1 : HasDerivAt (fun t => coordChristoffelOf g₂ (φ (Function.update y₀ ρ t)) a b c)
            (∑ d, coordinateD (fun w => coordChristoffelOf g₂ w a b c) (φ y₀) d * J d ρ) (y₀ ρ) :=
          (hasDerivAt_update_of_differentiableAt hcomp ρ).congr_deriv
            (coordinateD_chain_rule ((hΓ₂_c2 a b c).differentiableAt (by simp))
              (hφ.differentiableAt (by simp)) ρ)
        have h2 := hasDerivAt_update_of_differentiableAt ((hJ_c3 b μ).differentiableAt (by simp)) ρ
        have h3 := hasDerivAt_update_of_differentiableAt ((hJ_c3 c ν).differentiableAt (by simp)) ρ
        simpa only [Function.update_eq_self, add_mul] using (h1.fun_mul h2).fun_mul h3
      have hD2 := hasDerivAt_update_of_differentiableAt
        ((coordinateD_contDiffAt_of_contDiffAt (k := 2) (hJ_c3 a ν) μ).differentiableAt (by simp)) ρ
      exact hsum.fun_add hD2
    have hev_t : (fun t => ∑ lam, Jf (Function.update y₀ ρ t) a lam *
          coordChristoffelOf g₁ (Function.update y₀ ρ t) lam μ ν) =ᶠ[𝓝 (y₀ ρ)]
        fun t => (∑ b, ∑ c, coordChristoffelOf g₂ (φ (Function.update y₀ ρ t)) a b c *
          Jf (Function.update y₀ ρ t) b μ * Jf (Function.update y₀ ρ t) c ν) +
          coordinateD (fun z => Jf z a ν) (Function.update y₀ ρ t) μ :=
      eventually_update_of_nhds hev ρ
    exact (hL.congr_of_eventuallyEq hev_t.symm).unique hR
  -- Step 2: Riemann pullback ∑ lam, J a lam * R₁^lam_{σ μ ν} = ∑ b c d, R₂^a_{b c d} J b σ J c μ J d ν
  have hR_up : ∀ a σ μ ν : Fin 4,
      ∑ lam, J a lam * coordRiemannOf (coordChristoffelOf g₁) y₀ lam σ μ ν =
      ∑ b, ∑ c, ∑ d, coordRiemannOf (coordChristoffelOf g₂) (φ y₀) a b c d * J b σ * J c μ * J d ν := by
    intro a σ μ ν
    have hD3_comm : coordinateD (fun y => coordinateD (fun z => Jf z a σ) y ν) y₀ μ =
        coordinateD (fun y => coordinateD (fun z => Jf z a σ) y μ) y₀ ν :=
      coordinateD_comm_of_contDiffAt ((hJ_c3 a σ).of_le (by norm_num)) μ ν
    have hD2_sym : ∀ b α β : Fin 4, coordinateD (fun z => Jf z b β) y₀ α = coordinateD (fun z => Jf z b α) y₀ β :=
      fun b α β => jacobian_symm_D2 (hφ.of_le (by norm_num)) b α β
    have hchr0 : ∀ e α β : Fin 4,
        (∑ lam, J e lam * coordChristoffelOf g₁ y₀ lam α β) =
        (∑ b, ∑ c, coordChristoffelOf g₂ (φ y₀) e b c * J b α * J c β) +
          coordinateD (fun z => Jf z e β) y₀ α := hchr.self_of_nhds
    have h1 := hdchr a μ ν σ
    have h2 := hdchr a ν μ σ
    have hquad : ∀ α β : Fin 4,
        (∑ lam, J a lam * ∑ tau, coordChristoffelOf g₁ y₀ lam α tau * coordChristoffelOf g₁ y₀ tau β σ) =
        ∑ b, ∑ c, ∑ d, (∑ e, coordChristoffelOf g₂ (φ y₀) a c e * coordChristoffelOf g₂ (φ y₀) e d b) *
          J b σ * J c α * J d β +
        ∑ c, ∑ e, coordChristoffelOf g₂ (φ y₀) a c e * J c α * coordinateD (fun z => Jf z e σ) y₀ β +
        ∑ tau, coordinateD (fun z => Jf z a tau) y₀ α * coordChristoffelOf g₁ y₀ tau β σ := by
      intro α β
      have hstep1 :
          (∑ lam, J a lam * ∑ tau, coordChristoffelOf g₁ y₀ lam α tau * coordChristoffelOf g₁ y₀ tau β σ) =
          ∑ tau, (∑ lam, J a lam * coordChristoffelOf g₁ y₀ lam α tau) * coordChristoffelOf g₁ y₀ tau β σ := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro tau _; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro lam _; ring
      rw [hstep1]
      simp_rw [hchr0 a α, add_mul, Finset.sum_add_distrib]
      have hterm1 :
          (∑ tau, (∑ c, ∑ e, coordChristoffelOf g₂ (φ y₀) a c e * J c α * J e tau) *
            coordChristoffelOf g₁ y₀ tau β σ) =
          ∑ c, ∑ e, coordChristoffelOf g₂ (φ y₀) a c e * J c α *
            (∑ tau, J e tau * coordChristoffelOf g₁ y₀ tau β σ) := by
        simp_rw [Finset.sum_mul]
        calc
          ∑ tau, ∑ c, ∑ e, coordChristoffelOf g₂ (φ y₀) a c e * J c α * J e tau * coordChristoffelOf g₁ y₀ tau β σ
            = ∑ c, ∑ tau, ∑ e, coordChristoffelOf g₂ (φ y₀) a c e * J c α * J e tau * coordChristoffelOf g₁ y₀ tau β σ :=
              Finset.sum_comm
          _ = ∑ c, ∑ e, ∑ tau, coordChristoffelOf g₂ (φ y₀) a c e * J c α * J e tau * coordChristoffelOf g₁ y₀ tau β σ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro e _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro tau _; ring
      rw [hterm1]
      simp_rw [hchr0 _ β σ, mul_add, Finset.sum_add_distrib]
      have hqq :
          (∑ c, ∑ e, coordChristoffelOf g₂ (φ y₀) a c e * J c α *
            ∑ d, ∑ b, coordChristoffelOf g₂ (φ y₀) e d b * J d β * J b σ) =
          ∑ b, ∑ c, ∑ d, (∑ e, coordChristoffelOf g₂ (φ y₀) a c e * coordChristoffelOf g₂ (φ y₀) e d b) *
            J b σ * J c α * J d β := by
        simp_rw [Finset.mul_sum]
        calc
          ∑ c, ∑ e, ∑ d, ∑ b, coordChristoffelOf g₂ (φ y₀) a c e * J c α *
              (coordChristoffelOf g₂ (φ y₀) e d b * J d β * J b σ)
            = ∑ c, ∑ d, ∑ e, ∑ b, coordChristoffelOf g₂ (φ y₀) a c e * J c α *
                (coordChristoffelOf g₂ (φ y₀) e d b * J d β * J b σ) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c, ∑ d, ∑ b, ∑ e, coordChristoffelOf g₂ (φ y₀) a c e * J c α *
                (coordChristoffelOf g₂ (φ y₀) e d b * J d β * J b σ) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c, ∑ b, ∑ d, ∑ e, coordChristoffelOf g₂ (φ y₀) a c e * J c α *
                (coordChristoffelOf g₂ (φ y₀) e d b * J d β * J b σ) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b, ∑ c, ∑ d, ∑ e, coordChristoffelOf g₂ (φ y₀) a c e * J c α *
                (coordChristoffelOf g₂ (φ y₀) e d b * J d β * J b σ) :=
              Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro c _
              apply Finset.sum_congr rfl; intro d _; simp_rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro e _; ring
      rw [hqq]
    -- Combine h1 - h2 + hquad μ ν - hquad ν μ: EVERY ∂J term cancels!
    have hq1 := hquad μ ν
    have hq2 := hquad ν μ
    -- Notice: in h1, the middle term ∑ b c, Γ₂ a b c * ∂_μ J b ν * J c σ = ∑ b c, Γ₂ a b c * ∂_ν J b μ * J c σ (in h2)!
    have hcancel_mid :
        (∑ b, ∑ c, coordChristoffelOf g₂ (φ y₀) a b c * coordinateD (fun z => Jf z b ν) y₀ μ * J c σ) =
        ∑ b, ∑ c, coordChristoffelOf g₂ (φ y₀) a b c * coordinateD (fun z => Jf z b μ) y₀ ν * J c σ := by
      apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro c _
      rw [hD2_sym b μ ν]
    -- Also in h1 vs hq1: ∂_μ J a lam * Γ₁^lam_{ν σ} cancels with hq1's second term on LHS!
    -- Wait: in hq1, the RHS has ∑ c e, Γ₂ a c e * J c μ * ∂_ν J e σ, which equals h2's 3rd term ∑ b c, Γ₂ a b c * J b μ * ∂_ν J c σ!
    -- Re-index the ∂Γ₂ terms in h1 and h2 to (b, c, d) with J b σ * J c μ * J d ν
    have hdG1 : (∑ d, ∑ b, (∑ c, coordinateD (fun w => coordChristoffelOf g₂ w a d b) (φ y₀) c * J c μ) * J d ν * J b σ) =
        ∑ b, ∑ c, ∑ d, coordinateD (fun w => coordChristoffelOf g₂ w a d b) (φ y₀) c * J b σ * J c μ * J d ν := by
      simp_rw [Finset.sum_mul]
      calc
        ∑ d, ∑ b, ∑ c, coordinateD (fun w => coordChristoffelOf g₂ w a d b) (φ y₀) c * J c μ * J d ν * J b σ
          = ∑ b, ∑ d, ∑ c, coordinateD (fun w => coordChristoffelOf g₂ w a d b) (φ y₀) c * J c μ * J d ν * J b σ :=
            Finset.sum_comm
        _ = ∑ b, ∑ c, ∑ d, coordinateD (fun w => coordChristoffelOf g₂ w a d b) (φ y₀) c * J c μ * J d ν * J b σ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro c _
            apply Finset.sum_congr rfl; intro d _; ring
    have hdG2 : (∑ c, ∑ b, (∑ d, coordinateD (fun w => coordChristoffelOf g₂ w a c b) (φ y₀) d * J d ν) * J c μ * J b σ) =
        ∑ b, ∑ c, ∑ d, coordinateD (fun w => coordChristoffelOf g₂ w a c b) (φ y₀) d * J b σ * J c μ * J d ν := by
      simp_rw [Finset.sum_mul]
      calc
        ∑ c, ∑ b, ∑ d, coordinateD (fun w => coordChristoffelOf g₂ w a c b) (φ y₀) d * J d ν * J c μ * J b σ
          = ∑ b, ∑ c, ∑ d, coordinateD (fun w => coordChristoffelOf g₂ w a c b) (φ y₀) d * J d ν * J c μ * J b σ :=
            Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro c _
            apply Finset.sum_congr rfl; intro d _; ring
    have hq_sw : (∑ b, ∑ d, ∑ c, (∑ e, coordChristoffelOf g₂ (φ y₀) a d e * coordChristoffelOf g₂ (φ y₀) e c b) *
          J b σ * J d ν * J c μ) =
        ∑ b, ∑ c, ∑ d, (∑ e, coordChristoffelOf g₂ (φ y₀) a d e * coordChristoffelOf g₂ (φ y₀) e c b) *
          J b σ * J c μ * J d ν := by
      apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro d _; ring
    have h1' : (∑ lam, coordinateD (fun z => Jf z a lam) y₀ μ * coordChristoffelOf g₁ y₀ lam ν σ) +
        (∑ lam, J a lam * coordinateD (fun z => coordChristoffelOf g₁ z lam ν σ) y₀ μ) =
        (∑ b, ∑ c, ∑ d, coordinateD (fun w => coordChristoffelOf g₂ w a d b) (φ y₀) c * J b σ * J c μ * J d ν) +
        (∑ b, ∑ c, coordChristoffelOf g₂ (φ y₀) a b c * coordinateD (fun z => Jf z b ν) y₀ μ * J c σ) +
        (∑ b, ∑ c, coordChristoffelOf g₂ (φ y₀) a b c * J b ν * coordinateD (fun z => Jf z c σ) y₀ μ) +
        coordinateD (fun y => coordinateD (fun z => Jf z a σ) y ν) y₀ μ := by
      rw [← Finset.sum_add_distrib, h1]
      simp_rw [Finset.sum_add_distrib]
      rw [hdG1]
    have h2' : (∑ lam, coordinateD (fun z => Jf z a lam) y₀ ν * coordChristoffelOf g₁ y₀ lam μ σ) +
        (∑ lam, J a lam * coordinateD (fun z => coordChristoffelOf g₁ z lam μ σ) y₀ ν) =
        (∑ b, ∑ c, ∑ d, coordinateD (fun w => coordChristoffelOf g₂ w a c b) (φ y₀) d * J b σ * J c μ * J d ν) +
        (∑ b, ∑ c, coordChristoffelOf g₂ (φ y₀) a b c * coordinateD (fun z => Jf z b μ) y₀ ν * J c σ) +
        (∑ b, ∑ c, coordChristoffelOf g₂ (φ y₀) a b c * J b μ * coordinateD (fun z => Jf z c σ) y₀ ν) +
        coordinateD (fun y => coordinateD (fun z => Jf z a σ) y μ) y₀ ν := by
      rw [← Finset.sum_add_distrib, h2]
      simp_rw [Finset.sum_add_distrib]
      rw [hdG2]
    rw [hq_sw] at hq2
    -- Assemble LHS and RHS of hR_up
    have hLHS :
        (∑ lam, J a lam * coordRiemannOf (coordChristoffelOf g₁) y₀ lam σ μ ν) =
        (∑ lam, J a lam * coordinateD (fun z => coordChristoffelOf g₁ z lam ν σ) y₀ μ) -
        (∑ lam, J a lam * coordinateD (fun z => coordChristoffelOf g₁ z lam μ σ) y₀ ν) +
        (∑ lam, J a lam * ∑ tau, coordChristoffelOf g₁ y₀ lam μ tau * coordChristoffelOf g₁ y₀ tau ν σ) -
        (∑ lam, J a lam * ∑ tau, coordChristoffelOf g₁ y₀ lam ν tau * coordChristoffelOf g₁ y₀ tau μ σ) := by
      unfold coordRiemannOf
      simp_rw [Finset.sum_sub_distrib, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    have hRHS :
        (∑ b, ∑ c, ∑ d, coordRiemannOf (coordChristoffelOf g₂) (φ y₀) a b c d * J b σ * J c μ * J d ν) =
        (∑ b, ∑ c, ∑ d, coordinateD (fun w => coordChristoffelOf g₂ w a d b) (φ y₀) c * J b σ * J c μ * J d ν) -
        (∑ b, ∑ c, ∑ d, coordinateD (fun w => coordChristoffelOf g₂ w a c b) (φ y₀) d * J b σ * J c μ * J d ν) +
        (∑ b, ∑ c, ∑ d, (∑ e, coordChristoffelOf g₂ (φ y₀) a c e * coordChristoffelOf g₂ (φ y₀) e d b) * J b σ * J c μ * J d ν) -
        (∑ b, ∑ c, ∑ d, (∑ e, coordChristoffelOf g₂ (φ y₀) a d e * coordChristoffelOf g₂ (φ y₀) e c b) * J b σ * J c μ * J d ν) := by
      unfold coordRiemannOf
      simp_rw [Finset.sum_sub_distrib, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hLHS, hRHS]
    linarith [h1', h2', hq1, hq2, hD3_comm, hcancel_mid]
  -- Step 3: Lowered Riemann tensor pullback R₁_{α β γ δ} = ∑ a b c d, R₂_{a b c d} J a α J b β J c γ J d δ
  have hR_low : ∀ α β γ δ : Fin 4,
      coordRiemannLowOf g₁ y₀ α β γ δ =
      ∑ a, ∑ b, ∑ c, ∑ d, coordRiemannLowOf g₂ (φ y₀) a b c d * J a α * J b β * J c γ * J d δ := by
    intro α β γ δ
    unfold coordRiemannLowOf
    have hg1 := hmatch.self_of_nhds α
    simp_rw [hg1, Finset.sum_mul]
    calc
      ∑ rho, ∑ a, ∑ e, g₂ (φ y₀) a e * J a α * J e rho * coordRiemannOf (coordChristoffelOf g₁) y₀ rho β γ δ
        = ∑ a, ∑ rho, ∑ e, g₂ (φ y₀) a e * J a α * J e rho * coordRiemannOf (coordChristoffelOf g₁) y₀ rho β γ δ :=
          Finset.sum_comm
      _ = ∑ a, ∑ e, ∑ rho, g₂ (φ y₀) a e * J a α * J e rho * coordRiemannOf (coordChristoffelOf g₁) y₀ rho β γ δ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ e, g₂ (φ y₀) a e * J a α * (∑ rho, J e rho * coordRiemannOf (coordChristoffelOf g₁) y₀ rho β γ δ) := by
          apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro e _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro rho _; ring
      _ = ∑ a, ∑ e, g₂ (φ y₀) a e * J a α *
            (∑ b, ∑ c, ∑ d, coordRiemannOf (coordChristoffelOf g₂) (φ y₀) e b c d * J b β * J c γ * J d δ) := by
          simp_rw [hR_up]
      _ = _ := by
          apply Finset.sum_congr rfl; intro a _
          simp_rw [Finset.mul_sum]
          calc
            ∑ e, ∑ b, ∑ c, ∑ d, g₂ (φ y₀) a e * J a α *
                (coordRiemannOf (coordChristoffelOf g₂) (φ y₀) e b c d * J b β * J c γ * J d δ)
              = ∑ b, ∑ e, ∑ c, ∑ d, g₂ (φ y₀) a e * J a α *
                  (coordRiemannOf (coordChristoffelOf g₂) (φ y₀) e b c d * J b β * J c γ * J d δ) :=
                Finset.sum_comm
            _ = ∑ b, ∑ c, ∑ e, ∑ d, g₂ (φ y₀) a e * J a α *
                  (coordRiemannOf (coordChristoffelOf g₂) (φ y₀) e b c d * J b β * J c γ * J d δ) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ b, ∑ c, ∑ d, ∑ e, g₂ (φ y₀) a e * J a α *
                  (coordRiemannOf (coordChristoffelOf g₂) (φ y₀) e b c d * J b β * J c γ * J d δ) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro c _
                apply Finset.sum_congr rfl; intro d _
                apply Finset.sum_congr rfl; intro e _; ring
  -- Step 4: Inverse metric pullback ∑ α α', g₁^{α α'} J a α J a' α' = g₂^{a a'}
  have hinv_push : ∀ a a' : Fin 4,
      ∑ α, ∑ α', mat4Inv (g₁ y₀) α α' * J a α * J a' α' = mat4Inv (g₂ (φ y₀)) a a' := by
    have hprod : Matrix.of (g₁ y₀) = (Matrix.of J).transpose * Matrix.of (g₂ (φ y₀)) * Matrix.of J := by
      ext σ lam; rw [Matrix.of_apply, hmatch.self_of_nhds σ lam]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, J, Finset.sum_mul]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring
    have hM_inv : Matrix.of J * (Matrix.of (g₁ y₀))⁻¹ * (Matrix.of J).transpose = (Matrix.of (g₂ (φ y₀)))⁻¹ := by
      have h1 : Matrix.of (g₂ (φ y₀)) * (Matrix.of J * (Matrix.of (g₁ y₀))⁻¹ * (Matrix.of J).transpose) = 1 := by
        have hJt : IsUnit ((Matrix.of J).transpose).det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdetJ
        have hg1_u : IsUnit (Matrix.of (g₁ y₀)).det := isUnit_iff_ne_zero.mpr hdet₁
        calc
          Matrix.of (g₂ (φ y₀)) * (Matrix.of J * (Matrix.of (g₁ y₀))⁻¹ * (Matrix.of J).transpose)
            = ((Matrix.of J).transpose)⁻¹ * ((Matrix.of J).transpose * Matrix.of (g₂ (φ y₀)) * Matrix.of J) *
                (Matrix.of (g₁ y₀))⁻¹ * (Matrix.of J).transpose := by
                simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc ((Matrix.of J).transpose)⁻¹,
                  Matrix.nonsing_inv_mul _ hJt, Matrix.one_mul]
          _ = ((Matrix.of J).transpose)⁻¹ * (Matrix.of (g₁ y₀) * (Matrix.of (g₁ y₀))⁻¹) * (Matrix.of J).transpose := by
                rw [← hprod]; simp only [Matrix.mul_assoc]
          _ = 1 := by
                rw [Matrix.mul_nonsing_inv _ hg1_u, Matrix.mul_one, Matrix.nonsing_inv_mul _ hJt]
      calc
        Matrix.of J * (Matrix.of (g₁ y₀))⁻¹ * (Matrix.of J).transpose
          = (Matrix.of (g₂ (φ y₀)))⁻¹ * (Matrix.of (g₂ (φ y₀)) * (Matrix.of J * (Matrix.of (g₁ y₀))⁻¹ * (Matrix.of J).transpose)) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet₂), Matrix.one_mul]
        _ = (Matrix.of (g₂ (φ y₀)))⁻¹ := by rw [h1, Matrix.mul_one]
    intro a a'
    have h := congrFun (congrFun hM_inv a) a'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul] at h
    unfold mat4Inv; rw [← h]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro α' _; ring
  exact ⟨hdetJ, hinv_push, hR_up, hR_low⟩

private lemma kretschmann_contract4 (M₁ M₂ J : Fin 4 → Fin 4 → ℝ) (A : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hinv : ∀ a a' : Fin 4, ∑ α, ∑ α', M₁ α α' * J a α * J a' α' = M₂ a a') :
    (∑ α, ∑ β, ∑ γ, ∑ δ, ∑ α', ∑ β', ∑ γ', ∑ δ',
      M₁ α α' * M₁ β β' * M₁ γ γ' * M₁ δ δ' *
      (∑ a, ∑ b, ∑ c, ∑ d, A a b c d * J a α * J b β * J c γ * J d δ) *
      (∑ a', ∑ b', ∑ c', ∑ d', A a' b' c' d' * J a' α' * J b' β' * J c' γ' * J d' δ')) =
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ a', ∑ b', ∑ c', ∑ d',
      M₂ a a' * M₂ b b' * M₂ c c' * M₂ d d' * A a b c d * A a' b' c' d' := by
  have hR1 : ∀ α β γ δ, (∑ a, ∑ b, ∑ c, ∑ d, A a b c d * J a α * J b β * J c γ * J d δ) =
      ∑ a, (∑ b, (∑ c, (∑ d, A a b c d * J d δ) * J c γ) * J b β) * J a α := by
    intro α β γ δ
    apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro d _; ring
  have step0 :
      (∑ α, ∑ β, ∑ γ, ∑ δ, ∑ α', ∑ β', ∑ γ', ∑ δ',
        M₁ α α' * M₁ β β' * M₁ γ γ' * M₁ δ δ' *
        (∑ a, ∑ b, ∑ c, ∑ d, A a b c d * J a α * J b β * J c γ * J d δ) *
        (∑ a', ∑ b', ∑ c', ∑ d', A a' b' c' d' * J a' α' * J b' β' * J c' γ' * J d' δ')) =
      ∑ α, ∑ β, ∑ γ, ∑ δ, ∑ α', ∑ β', ∑ γ', ∑ δ',
        M₁ α α' * M₁ β β' * M₁ γ γ' * M₁ δ δ' *
        (∑ a, (∑ b, (∑ c, (∑ d, A a b c d * J d δ) * J c γ) * J b β) * J a α) *
        (∑ a', (∑ b', (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') * J b' β') * J a' α') := by
    apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
    apply Finset.sum_congr rfl; intro γ _; apply Finset.sum_congr rfl; intro δ _
    apply Finset.sum_congr rfl; intro α' _; apply Finset.sum_congr rfl; intro β' _
    apply Finset.sum_congr rfl; intro γ' _; apply Finset.sum_congr rfl; intro δ' _
    rw [hR1 α β γ δ, hR1 α' β' γ' δ']
  rw [step0]
  have step1 :
      (∑ α, ∑ β, ∑ γ, ∑ δ, ∑ α', ∑ β', ∑ γ', ∑ δ',
        M₁ α α' * M₁ β β' * M₁ γ γ' * M₁ δ δ' *
        (∑ a, (∑ b, (∑ c, (∑ d, A a b c d * J d δ) * J c γ) * J b β) * J a α) *
        (∑ a', (∑ b', (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') * J b' β') * J a' α')) =
      ∑ β, ∑ γ, ∑ δ, ∑ β', ∑ γ', ∑ δ', ∑ a, ∑ a',
        M₁ β β' * M₁ γ γ' * M₁ δ δ' * (M₂ a a' *
          (∑ b, (∑ c, (∑ d, A a b c d * J d δ) * J c γ) * J b β) *
          (∑ b', (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') * J b' β')) := by
    rw [sum_pull_1_of_4 (fun α β γ δ => ∑ α', ∑ β', ∑ γ', ∑ δ',
        M₁ α α' * M₁ β β' * M₁ γ γ' * M₁ δ δ' *
        (∑ a, (∑ b, (∑ c, (∑ d, A a b c d * J d δ) * J c γ) * J b β) * J a α) *
        (∑ a', (∑ b', (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') * J b' β') * J a' α'))]
    apply Finset.sum_congr rfl; intro β _; apply Finset.sum_congr rfl; intro γ _
    apply Finset.sum_congr rfl; intro δ _
    have hsw : ∀ α, (∑ α', ∑ β', ∑ γ', ∑ δ',
        M₁ α α' * M₁ β β' * M₁ γ γ' * M₁ δ δ' *
        (∑ a, (∑ b, (∑ c, (∑ d, A a b c d * J d δ) * J c γ) * J b β) * J a α) *
        (∑ a', (∑ b', (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') * J b' β') * J a' α')) =
        ∑ β', ∑ γ', ∑ δ', ∑ α',
        M₁ α α' * M₁ β β' * M₁ γ γ' * M₁ δ δ' *
        (∑ a, (∑ b, (∑ c, (∑ d, A a b c d * J d δ) * J c γ) * J b β) * J a α) *
        (∑ a', (∑ b', (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') * J b' β') * J a' α') :=
      fun α => sum_pull_1_of_4 _
    simp_rw [hsw]
    rw [sum_pull_1_of_4 (fun α β' γ' δ' => ∑ α',
        M₁ α α' * M₁ β β' * M₁ γ γ' * M₁ δ δ' *
        (∑ a, (∑ b, (∑ c, (∑ d, A a b c d * J d δ) * J c γ) * J b β) * J a α) *
        (∑ a', (∑ b', (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') * J b' β') * J a' α'))]
    apply Finset.sum_congr rfl; intro β' _; apply Finset.sum_congr rfl; intro γ' _
    apply Finset.sum_congr rfl; intro δ' _
    have hinner := sum_contract2 M₁ J
      (fun a => ∑ b, (∑ c, (∑ d, A a b c d * J d δ) * J c γ) * J b β)
      (fun a' => ∑ b', (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') * J b' β')
    simp_rw [hinv] at hinner
    have hpull : (∑ α, ∑ α', M₁ α α' * M₁ β β' * M₁ γ γ' * M₁ δ δ' *
        (∑ a, (∑ b, (∑ c, (∑ d, A a b c d * J d δ) * J c γ) * J b β) * J a α) *
        (∑ a', (∑ b', (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') * J b' β') * J a' α')) =
        (M₁ β β' * M₁ γ γ' * M₁ δ δ') *
        ∑ α, ∑ α', M₁ α α' *
          (∑ a, (∑ b, (∑ c, (∑ d, A a b c d * J d δ) * J c γ) * J b β) * J a α) *
          (∑ a', (∑ b', (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') * J b' β') * J a' α') := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro α _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro α' _; ring
    rw [hpull, hinner, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
  have step2 :
      (∑ β, ∑ γ, ∑ δ, ∑ β', ∑ γ', ∑ δ', ∑ a, ∑ a',
        M₁ β β' * M₁ γ γ' * M₁ δ δ' * (M₂ a a' *
          (∑ b, (∑ c, (∑ d, A a b c d * J d δ) * J c γ) * J b β) *
          (∑ b', (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') * J b' β'))) =
      ∑ a, ∑ a', ∑ γ, ∑ δ, ∑ γ', ∑ δ', ∑ b, ∑ b',
        M₂ a a' * M₂ b b' * (M₁ γ γ' * M₁ δ δ') *
          (∑ c, (∑ d, A a b c d * J d δ) * J c γ) *
          (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') := by
    rw [sum_pull_last_of_7]; apply Finset.sum_congr rfl; intro a _
    rw [sum_pull_last_of_7]; apply Finset.sum_congr rfl; intro a' _
    rw [sum_pull_1_of_3 (fun β γ δ => ∑ β', ∑ γ', ∑ δ',
        M₁ β β' * M₁ γ γ' * M₁ δ δ' * (M₂ a a' *
          (∑ b, (∑ c, (∑ d, A a b c d * J d δ) * J c γ) * J b β) *
          (∑ b', (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') * J b' β')))]
    apply Finset.sum_congr rfl; intro γ _; apply Finset.sum_congr rfl; intro δ _
    have hsw : ∀ β, (∑ β', ∑ γ', ∑ δ',
        M₁ β β' * M₁ γ γ' * M₁ δ δ' * (M₂ a a' *
          (∑ b, (∑ c, (∑ d, A a b c d * J d δ) * J c γ) * J b β) *
          (∑ b', (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') * J b' β'))) =
        ∑ γ', ∑ δ', ∑ β',
        M₁ β β' * M₁ γ γ' * M₁ δ δ' * (M₂ a a' *
          (∑ b, (∑ c, (∑ d, A a b c d * J d δ) * J c γ) * J b β) *
          (∑ b', (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') * J b' β')) :=
      fun β => sum_pull_1_of_3 _
    simp_rw [hsw]
    rw [sum_pull_1_of_3 (fun β γ' δ' => ∑ β',
        M₁ β β' * M₁ γ γ' * M₁ δ δ' * (M₂ a a' *
          (∑ b, (∑ c, (∑ d, A a b c d * J d δ) * J c γ) * J b β) *
          (∑ b', (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') * J b' β')))]
    apply Finset.sum_congr rfl; intro γ' _; apply Finset.sum_congr rfl; intro δ' _
    have hinner := sum_contract2 M₁ J
      (fun b => ∑ c, (∑ d, A a b c d * J d δ) * J c γ)
      (fun b' => ∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ')
    simp_rw [hinv] at hinner
    have hpull : (∑ β, ∑ β', M₁ β β' * M₁ γ γ' * M₁ δ δ' * (M₂ a a' *
        (∑ b, (∑ c, (∑ d, A a b c d * J d δ) * J c γ) * J b β) *
        (∑ b', (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') * J b' β'))) =
        (M₂ a a' * (M₁ γ γ' * M₁ δ δ')) *
        ∑ β, ∑ β', M₁ β β' *
          (∑ b, (∑ c, (∑ d, A a b c d * J d δ) * J c γ) * J b β) *
          (∑ b', (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') * J b' β') := by
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro β _
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro β' _; ring
    rw [hpull, hinner, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b' _; ring
  have step3 : ∀ a a',
      (∑ γ, ∑ δ, ∑ γ', ∑ δ', ∑ b, ∑ b',
        M₂ a a' * M₂ b b' * (M₁ γ γ' * M₁ δ δ') *
          (∑ c, (∑ d, A a b c d * J d δ) * J c γ) *
          (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ')) =
      ∑ b, ∑ b', ∑ c, ∑ c', ∑ d, ∑ d',
        M₂ a a' * M₂ b b' * M₂ c c' * M₂ d d' * A a b c d * A a' b' c' d' := by
    intro a a'
    rw [sum_pull_last_of_5]; apply Finset.sum_congr rfl; intro b _
    rw [sum_pull_last_of_5]; apply Finset.sum_congr rfl; intro b' _
    have hγ : ∀ δ δ',
        (∑ γ, ∑ γ', M₂ a a' * M₂ b b' * (M₁ γ γ' * M₁ δ δ') *
          (∑ c, (∑ d, A a b c d * J d δ) * J c γ) *
          (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ')) =
        ∑ c, ∑ c', M₂ a a' * M₂ b b' * M₂ c c' * M₁ δ δ' *
          (∑ d, A a b c d * J d δ) * (∑ d', A a' b' c' d' * J d' δ') := by
      intro δ δ'
      have hinner := sum_contract2 M₁ J (fun c => ∑ d, A a b c d * J d δ) (fun c' => ∑ d', A a' b' c' d' * J d' δ')
      simp_rw [hinv] at hinner
      have hpull : (∑ γ, ∑ γ', M₂ a a' * M₂ b b' * (M₁ γ γ' * M₁ δ δ') *
          (∑ c, (∑ d, A a b c d * J d δ) * J c γ) *
          (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ')) =
          (M₂ a a' * M₂ b b' * M₁ δ δ') *
          ∑ γ, ∑ γ', M₁ γ γ' * (∑ c, (∑ d, A a b c d * J d δ) * J c γ) *
            (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro γ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro γ' _; ring
      rw [hpull, hinner, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c' _; ring
    have hsw1 :
        (∑ γ, ∑ δ, ∑ γ', ∑ δ', M₂ a a' * M₂ b b' * (M₁ γ γ' * M₁ δ δ') *
          (∑ c, (∑ d, A a b c d * J d δ) * J c γ) *
          (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ')) =
        ∑ δ, ∑ δ', ∑ γ, ∑ γ', M₂ a a' * M₂ b b' * (M₁ γ γ' * M₁ δ δ') *
          (∑ c, (∑ d, A a b c d * J d δ) * J c γ) *
          (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro δ _
      have hs : ∀ γ, (∑ γ', ∑ δ', M₂ a a' * M₂ b b' * (M₁ γ γ' * M₁ δ δ') *
          (∑ c, (∑ d, A a b c d * J d δ) * J c γ) *
          (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ')) =
          ∑ δ', ∑ γ', M₂ a a' * M₂ b b' * (M₁ γ γ' * M₁ δ δ') *
          (∑ c, (∑ d, A a b c d * J d δ) * J c γ) *
          (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ') := fun _ => Finset.sum_comm
      simp_rw [hs]; exact Finset.sum_comm
    rw [hsw1]
    have hstepγ :
        (∑ δ, ∑ δ', ∑ γ, ∑ γ', M₂ a a' * M₂ b b' * (M₁ γ γ' * M₁ δ δ') *
          (∑ c, (∑ d, A a b c d * J d δ) * J c γ) *
          (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ')) =
        ∑ δ, ∑ δ', ∑ c, ∑ c', M₂ a a' * M₂ b b' * M₂ c c' * M₁ δ δ' *
          (∑ d, A a b c d * J d δ) * (∑ d', A a' b' c' d' * J d' δ') := by
      apply Finset.sum_congr rfl; intro δ _; apply Finset.sum_congr rfl; intro δ' _; exact hγ δ δ'
    rw [hstepγ]
    have hsw2 :
        (∑ δ, ∑ δ', ∑ c, ∑ c', M₂ a a' * M₂ b b' * M₂ c c' * M₁ δ δ' *
          (∑ d, A a b c d * J d δ) * (∑ d', A a' b' c' d' * J d' δ')) =
        ∑ c, ∑ c', ∑ δ, ∑ δ', M₂ a a' * M₂ b b' * M₂ c c' * M₁ δ δ' *
          (∑ d, A a b c d * J d δ) * (∑ d', A a' b' c' d' * J d' δ') := by
      calc
        _ = ∑ δ, ∑ c, ∑ δ', ∑ c', M₂ a a' * M₂ b b' * M₂ c c' * M₁ δ δ' *
              (∑ d, A a b c d * J d δ) * (∑ d', A a' b' c' d' * J d' δ') := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ c, ∑ δ, ∑ δ', ∑ c', M₂ a a' * M₂ b b' * M₂ c c' * M₁ δ δ' *
              (∑ d, A a b c d * J d δ) * (∑ d', A a' b' c' d' * J d' δ') := Finset.sum_comm
        _ = ∑ c, ∑ δ, ∑ c', ∑ δ', M₂ a a' * M₂ b b' * M₂ c c' * M₁ δ δ' *
              (∑ d, A a b c d * J d δ) * (∑ d', A a' b' c' d' * J d' δ') := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw2]
    apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro c' _
    have hinner := sum_contract2 M₁ J (fun d => A a b c d) (fun d' => A a' b' c' d')
    simp_rw [hinv] at hinner
    have hpull : (∑ δ, ∑ δ', M₂ a a' * M₂ b b' * M₂ c c' * M₁ δ δ' *
        (∑ d, A a b c d * J d δ) * (∑ d', A a' b' c' d' * J d' δ')) =
        (M₂ a a' * M₂ b b' * M₂ c c') *
        ∑ δ, ∑ δ', M₁ δ δ' * (∑ d, A a b c d * J d δ) * (∑ d', A a' b' c' d' * J d' δ') := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro δ _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro δ' _; ring
    rw [hpull, hinner, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d' _; ring
  rw [step1, step2]
  have hst : (∑ a, ∑ a', ∑ γ, ∑ δ, ∑ γ', ∑ δ', ∑ b, ∑ b',
        M₂ a a' * M₂ b b' * (M₁ γ γ' * M₁ δ δ') *
          (∑ c, (∑ d, A a b c d * J d δ) * J c γ) *
          (∑ c', (∑ d', A a' b' c' d' * J d' δ') * J c' γ')) =
      ∑ a, ∑ a', ∑ b, ∑ b', ∑ c, ∑ c', ∑ d, ∑ d',
        M₂ a a' * M₂ b b' * M₂ c c' * M₂ d d' * A a b c d * A a' b' c' d' := by
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro a' _; exact step3 a a'
  rw [hst]
  exact sum8_interleave (fun a a' b b' c c' d d' => M₂ a a' * M₂ b b' * M₂ c c' * M₂ d d' * A a b c d * A a' b' c' d')

private lemma dual_kretschmann_contract4 (M₁ M₂ J : Fin 4 → Fin 4 → ℝ) (A : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hinv : ∀ a a' : Fin 4, ∑ α, ∑ α', M₁ α α' * J a α * J a' α' = M₂ a a') :
    (∑ α, ∑ β, ∑ γ, ∑ δ, ∑ α', ∑ β', ∑ ρ, ∑ σ,
      leviCivita4 γ δ ρ σ * M₁ α α' * M₁ β β' *
      (∑ a, ∑ b, ∑ c, ∑ d, A a b c d * J a α * J b β * J c γ * J d δ) *
      (∑ a', ∑ b', ∑ r, ∑ s, A a' b' r s * J a' α' * J b' β' * J r ρ * J s σ)) =
    (Matrix.of J).det *
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ a', ∑ b', ∑ r, ∑ s,
      leviCivita4 c d r s * M₂ a a' * M₂ b b' * A a b c d * A a' b' r s := by
  have hR1 : ∀ α β γ δ, (∑ a, ∑ b, ∑ c, ∑ d, A a b c d * J a α * J b β * J c γ * J d δ) =
      ∑ a, (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) * J a α := by
    intro α β γ δ
    apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro d _; ring
  have dstep0 :
      (∑ α, ∑ β, ∑ γ, ∑ δ, ∑ α', ∑ β', ∑ ρ, ∑ σ,
        leviCivita4 γ δ ρ σ * M₁ α α' * M₁ β β' *
        (∑ a, ∑ b, ∑ c, ∑ d, A a b c d * J a α * J b β * J c γ * J d δ) *
        (∑ a', ∑ b', ∑ r, ∑ s, A a' b' r s * J a' α' * J b' β' * J r ρ * J s σ)) =
      ∑ α, ∑ β, ∑ γ, ∑ δ, ∑ α', ∑ β', ∑ ρ, ∑ σ,
        leviCivita4 γ δ ρ σ * M₁ α α' * M₁ β β' *
        (∑ a, (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) * J a α) *
        (∑ a', (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β') * J a' α') := by
    apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
    apply Finset.sum_congr rfl; intro γ _; apply Finset.sum_congr rfl; intro δ _
    apply Finset.sum_congr rfl; intro α' _; apply Finset.sum_congr rfl; intro β' _
    apply Finset.sum_congr rfl; intro ρ _; apply Finset.sum_congr rfl; intro σ _
    rw [hR1 α β γ δ, hR1 α' β' ρ σ]
  rw [dstep0]
  have hlc : ∀ c d r s : Fin 4,
      (∑ γ, ∑ δ, ∑ ρ, ∑ σ, leviCivita4 γ δ ρ σ * J c γ * J d δ * J r ρ * J s σ) =
      (Matrix.of J).det * leviCivita4 c d r s := by
    intro c d r s
    have h := sum_leviCivita4_mul_matrix (Matrix.of J).transpose c d r s
    rw [Matrix.det_transpose] at h; rw [← h]
    apply Finset.sum_congr rfl; intro γ _; apply Finset.sum_congr rfl; intro δ _
    apply Finset.sum_congr rfl; intro ρ _; apply Finset.sum_congr rfl; intro σ _
    simp only [Matrix.transpose_apply, Matrix.of_apply]
  have dstep1 :
      (∑ α, ∑ β, ∑ γ, ∑ δ, ∑ α', ∑ β', ∑ ρ, ∑ σ,
        leviCivita4 γ δ ρ σ * M₁ α α' * M₁ β β' *
        (∑ a, (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) * J a α) *
        (∑ a', (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β') * J a' α')) =
      ∑ β, ∑ γ, ∑ δ, ∑ β', ∑ ρ, ∑ σ, ∑ a, ∑ a',
        leviCivita4 γ δ ρ σ * M₁ β β' * (M₂ a a' *
          (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) *
          (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β')) := by
    rw [sum_pull_1_of_4 (fun α β γ δ => ∑ α', ∑ β', ∑ ρ, ∑ σ,
        leviCivita4 γ δ ρ σ * M₁ α α' * M₁ β β' *
        (∑ a, (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) * J a α) *
        (∑ a', (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β') * J a' α'))]
    apply Finset.sum_congr rfl; intro β _; apply Finset.sum_congr rfl; intro γ _
    apply Finset.sum_congr rfl; intro δ _
    have hsw : ∀ α, (∑ α', ∑ β', ∑ ρ, ∑ σ,
        leviCivita4 γ δ ρ σ * M₁ α α' * M₁ β β' *
        (∑ a, (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) * J a α) *
        (∑ a', (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β') * J a' α')) =
        ∑ β', ∑ ρ, ∑ σ, ∑ α',
        leviCivita4 γ δ ρ σ * M₁ α α' * M₁ β β' *
        (∑ a, (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) * J a α) *
        (∑ a', (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β') * J a' α') :=
      fun α => sum_pull_1_of_4 _
    simp_rw [hsw]
    rw [sum_pull_1_of_4 (fun α β' ρ σ => ∑ α',
        leviCivita4 γ δ ρ σ * M₁ α α' * M₁ β β' *
        (∑ a, (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) * J a α) *
        (∑ a', (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β') * J a' α'))]
    apply Finset.sum_congr rfl; intro β' _; apply Finset.sum_congr rfl; intro ρ _
    apply Finset.sum_congr rfl; intro σ _
    have hinner := sum_contract2 M₁ J
      (fun a => ∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β)
      (fun a' => ∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β')
    simp_rw [hinv] at hinner
    have hpull : (∑ α, ∑ α', leviCivita4 γ δ ρ σ * M₁ α α' * M₁ β β' *
        (∑ a, (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) * J a α) *
        (∑ a', (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β') * J a' α')) =
        (leviCivita4 γ δ ρ σ * M₁ β β') *
        ∑ α, ∑ α', M₁ α α' *
          (∑ a, (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) * J a α) *
          (∑ a', (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β') * J a' α') := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro α _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro α' _; ring
    rw [hpull, hinner, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
  have dstep2 :
      (∑ β, ∑ γ, ∑ δ, ∑ β', ∑ ρ, ∑ σ, ∑ a, ∑ a',
        leviCivita4 γ δ ρ σ * M₁ β β' * (M₂ a a' *
          (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) *
          (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β'))) =
      ∑ a, ∑ a', ∑ b, ∑ b', M₂ a a' * M₂ b b' *
        ∑ γ, ∑ δ, ∑ ρ, ∑ σ, leviCivita4 γ δ ρ σ *
          (∑ c, ∑ d, A a b c d * J c γ * J d δ) *
          (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) := by
    rw [sum_pull_last_of_7]; apply Finset.sum_congr rfl; intro a _
    rw [sum_pull_last_of_7]; apply Finset.sum_congr rfl; intro a' _
    have hβ : ∀ γ δ ρ σ,
        (∑ β, ∑ β', leviCivita4 γ δ ρ σ * M₁ β β' * (M₂ a a' *
          (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) *
          (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β'))) =
        ∑ b, ∑ b', M₂ a a' * M₂ b b' *
          (leviCivita4 γ δ ρ σ * (∑ c, ∑ d, A a b c d * J c γ * J d δ) *
            (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ)) := by
      intro γ δ ρ σ
      have hinner := sum_contract2 M₁ J
        (fun b => ∑ c, ∑ d, A a b c d * J c γ * J d δ)
        (fun b' => ∑ r, ∑ s, A a' b' r s * J r ρ * J s σ)
      simp_rw [hinv] at hinner
      have hpull : (∑ β, ∑ β', leviCivita4 γ δ ρ σ * M₁ β β' * (M₂ a a' *
          (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) *
          (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β'))) =
          (M₂ a a' * leviCivita4 γ δ ρ σ) *
          ∑ β, ∑ β', M₁ β β' *
            (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) *
            (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β') := by
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro β _
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro β' _; ring
      rw [hpull, hinner, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b' _; ring
    rw [sum_pull_1_of_3 (fun β γ δ => ∑ β', ∑ ρ, ∑ σ,
        leviCivita4 γ δ ρ σ * M₁ β β' * (M₂ a a' *
          (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) *
          (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β')))]
    have hsw : ∀ γ δ,
        (∑ β, ∑ β', ∑ ρ, ∑ σ, leviCivita4 γ δ ρ σ * M₁ β β' * (M₂ a a' *
          (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) *
          (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β'))) =
        ∑ ρ, ∑ σ, ∑ β, ∑ β', leviCivita4 γ δ ρ σ * M₁ β β' * (M₂ a a' *
          (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) *
          (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β')) := by
      intro γ δ
      have h1 : ∀ β, (∑ β', ∑ ρ, ∑ σ, leviCivita4 γ δ ρ σ * M₁ β β' * (M₂ a a' *
          (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) *
          (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β'))) =
          ∑ ρ, ∑ σ, ∑ β', leviCivita4 γ δ ρ σ * M₁ β β' * (M₂ a a' *
          (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) *
          (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β')) := fun β => sum_pull_1_of_3 _
      simp_rw [h1]; exact sum_pull_1_of_3 _
    have hstepβ :
        (∑ γ, ∑ δ, ∑ β, ∑ β', ∑ ρ, ∑ σ, leviCivita4 γ δ ρ σ * M₁ β β' * (M₂ a a' *
          (∑ b, (∑ c, ∑ d, A a b c d * J c γ * J d δ) * J b β) *
          (∑ b', (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ) * J b' β'))) =
        ∑ γ, ∑ δ, ∑ ρ, ∑ σ, ∑ b, ∑ b', M₂ a a' * M₂ b b' *
          (leviCivita4 γ δ ρ σ * (∑ c, ∑ d, A a b c d * J c γ * J d δ) *
            (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ)) := by
      apply Finset.sum_congr rfl; intro γ _; apply Finset.sum_congr rfl; intro δ _
      rw [hsw γ δ]
      apply Finset.sum_congr rfl; intro ρ _; apply Finset.sum_congr rfl; intro σ _; exact hβ γ δ ρ σ
    rw [hstepβ]
    rw [sum_pull_last_of_5]; apply Finset.sum_congr rfl; intro b _
    rw [sum_pull_last_of_5]; apply Finset.sum_congr rfl; intro b' _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro γ _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro δ _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ρ _
    rw [Finset.mul_sum]
  rw [dstep1, dstep2]
  have hinner3 : ∀ a a' b b',
      M₂ a a' * M₂ b b' *
        (∑ γ, ∑ δ, ∑ ρ, ∑ σ, leviCivita4 γ δ ρ σ *
          (∑ c, ∑ d, A a b c d * J c γ * J d δ) *
          (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ)) =
      ∑ c, ∑ d, ∑ r, ∑ s, (Matrix.of J).det * (leviCivita4 c d r s * M₂ a a' * M₂ b b' * A a b c d * A a' b' r s) := by
    intro a a' b b'
    rw [sum_contract_lc4]; simp_rw [hlc]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
  have hst : (∑ a, ∑ a', ∑ b, ∑ b', M₂ a a' * M₂ b b' *
        ∑ γ, ∑ δ, ∑ ρ, ∑ σ, leviCivita4 γ δ ρ σ *
          (∑ c, ∑ d, A a b c d * J c γ * J d δ) *
          (∑ r, ∑ s, A a' b' r s * J r ρ * J s σ)) =
      (Matrix.of J).det * ∑ a, ∑ a', ∑ b, ∑ b', ∑ c, ∑ d, ∑ r, ∑ s,
        leviCivita4 c d r s * M₂ a a' * M₂ b b' * A a b c d * A a' b' r s := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a' _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b' _
    rw [hinner3 a a' b b', Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
    rw [Finset.mul_sum]
  refine hst.trans ?_
  apply congrArg ((Matrix.of J).det * ·)
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
  calc
    ∑ a', ∑ b', ∑ c, ∑ d, ∑ r, ∑ s, leviCivita4 c d r s * M₂ a a' * M₂ b b' * A a b c d * A a' b' r s
      = ∑ a', ∑ c, ∑ b', ∑ d, ∑ r, ∑ s, leviCivita4 c d r s * M₂ a a' * M₂ b b' * A a b c d * A a' b' r s := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a', ∑ b', ∑ d, ∑ r, ∑ s, leviCivita4 c d r s * M₂ a a' * M₂ b b' * A a b c d * A a' b' r s := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a', ∑ b', ∑ r, ∑ s, leviCivita4 c d r s * M₂ a a' * M₂ b b' * A a b c d * A a' b' r s := by
        apply Finset.sum_congr rfl; intro c _
        calc
          _ = ∑ a', ∑ d, ∑ b', ∑ r, ∑ s, leviCivita4 c d r s * M₂ a a' * M₂ b b' * A a b c d * A a' b' r s := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm

private lemma riemann_and_contractions_pullback_of_isometry
    {g₁ g₂ : E4 → Fin 4 → Fin 4 → ℝ} {φ : E4 → E4} {y₀ : E4}
    (hsym₁ : ∀ y i j, g₁ y i j = g₁ y j i) (hsym₂ : ∀ z a b, g₂ z a b = g₂ z b a)
    (hg₁ : ∀ i j, ContDiffAt ℝ 3 (fun y => g₁ y i j) y₀)
    (hg₂ : ∀ a b, ContDiffAt ℝ 3 (fun z => g₂ z a b) (φ y₀))
    (hdet₁ : (Matrix.of (g₁ y₀)).det ≠ 0) (hdet₂ : (Matrix.of (g₂ (φ y₀))).det ≠ 0)
    (hφ : ContDiffAt ℝ 4 φ y₀)
    (hmatch : ∀ᶠ y in 𝓝 y₀, ∀ μ ν : Fin 4,
      g₁ y μ ν = ∑ a, ∑ b, g₂ (φ y) a b *
        (fderiv ℝ φ y (coordinateVector μ)) a * (fderiv ℝ φ y (coordinateVector ν)) b) :
    let J : Fin 4 → Fin 4 → ℝ := fun a μ => (fderiv ℝ φ y₀ (coordinateVector μ)) a
    (∀ σ ν : Fin 4, coordRicciOf g₁ y₀ σ ν = ∑ b, ∑ d, coordRicciOf g₂ (φ y₀) b d * J b σ * J d ν) ∧
    coordKretschmannOf g₁ y₀ = coordKretschmannOf g₂ (φ y₀) ∧
    coordDualKretschmannOf g₁ y₀ =
      (if 0 < (Matrix.of J).det then (1 : ℝ) else -1) * coordDualKretschmannOf g₂ (φ y₀) := by
  intro J
  obtain ⟨hdetJ, hinv_push, hR_up, hR_low⟩ :=
    riemann_pullback_of_isometry hsym₁ hsym₂ hg₁ hg₂ hdet₁ hdet₂ hφ hmatch
  refine ⟨?_, ?_, ?_⟩
  · intro σ ν
    unfold coordRicciOf
    have h1 : (∑ μ, coordRiemannOf (coordChristoffelOf g₁) y₀ μ σ μ ν) =
        ∑ μ, ∑ a, mat4Inv J μ a * (∑ lam, J a lam * coordRiemannOf (coordChristoffelOf g₁) y₀ lam σ μ ν) := by
      apply Finset.sum_congr rfl; intro μ _
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hs : ∀ lam : Fin 4,
          (∑ a, mat4Inv J μ a * (J a lam * coordRiemannOf (coordChristoffelOf g₁) y₀ lam σ μ ν)) =
          (if μ = lam then 1 else 0) * coordRiemannOf (coordChristoffelOf g₁) y₀ lam σ μ ν := by
        intro lam; rw [← mat4Inv_mul hdetJ μ lam, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _; ring
      simp_rw [hs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h1]
    have hR_up' : ∀ a σ μ ν,
        (∑ lam, J a lam * coordRiemannOf (coordChristoffelOf g₁) y₀ lam σ μ ν) =
        ∑ b, ∑ c, ∑ d, coordRiemannOf (coordChristoffelOf g₂) (φ y₀) a b c d * J b σ * J c μ * J d ν := hR_up
    simp_rw [hR_up', Finset.mul_sum]
    calc
      ∑ μ, ∑ a, ∑ b, ∑ c, ∑ d, mat4Inv J μ a * (coordRiemannOf (coordChristoffelOf g₂) (φ y₀) a b c d * J b σ * J c μ * J d ν)
        = ∑ a, ∑ b, ∑ c, ∑ d, (∑ μ, J c μ * mat4Inv J μ a) *
            coordRiemannOf (coordChristoffelOf g₂) (φ y₀) a b c d * J b σ * J d ν := by
          calc
            ∑ μ, ∑ a, ∑ b, ∑ c, ∑ d, mat4Inv J μ a * (coordRiemannOf (coordChristoffelOf g₂) (φ y₀) a b c d * J b σ * J c μ * J d ν)
              = ∑ a, ∑ μ, ∑ b, ∑ c, ∑ d, mat4Inv J μ a * (coordRiemannOf (coordChristoffelOf g₂) (φ y₀) a b c d * J b σ * J c μ * J d ν) :=
                Finset.sum_comm
            _ = ∑ a, ∑ b, ∑ μ, ∑ c, ∑ d, mat4Inv J μ a * (coordRiemannOf (coordChristoffelOf g₂) (φ y₀) a b c d * J b σ * J c μ * J d ν) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ a, ∑ b, ∑ c, ∑ μ, ∑ d, mat4Inv J μ a * (coordRiemannOf (coordChristoffelOf g₂) (φ y₀) a b c d * J b σ * J c μ * J d ν) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ μ, mat4Inv J μ a * (coordRiemannOf (coordChristoffelOf g₂) (φ y₀) a b c d * J b σ * J c μ * J d ν) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
                apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro d _
                rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro μ _; ring
      _ = ∑ a, ∑ b, ∑ d, coordRiemannOf (coordChristoffelOf g₂) (φ y₀) a b a d * J b σ * J d ν := by
          apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro d _
          have hs : ∀ c, (∑ μ, J c μ * mat4Inv J μ a) * coordRiemannOf (coordChristoffelOf g₂) (φ y₀) a b c d * J b σ * J d ν =
              if c = a then coordRiemannOf (coordChristoffelOf g₂) (φ y₀) a b c d * J b σ * J d ν else 0 := by
            intro c; rw [mul_mat4Inv hdetJ c a]; split_ifs <;> ring
          simp_rw [hs, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      _ = ∑ b, ∑ d, (∑ a, coordRiemannOf (coordChristoffelOf g₂) (φ y₀) a b a d) * J b σ * J d ν := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro d _
          rw [Finset.sum_mul, Finset.sum_mul]
  · unfold coordKretschmannOf
    rw [← kretschmann_contract4 (mat4Inv (g₁ y₀)) (mat4Inv (g₂ (φ y₀))) J (coordRiemannLowOf g₂ (φ y₀)) hinv_push]
    apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
    apply Finset.sum_congr rfl; intro γ _; apply Finset.sum_congr rfl; intro δ _
    apply Finset.sum_congr rfl; intro α' _; apply Finset.sum_congr rfl; intro β' _
    apply Finset.sum_congr rfl; intro γ' _; apply Finset.sum_congr rfl; intro δ' _
    rw [hR_low α β γ δ, hR_low α' β' γ' δ']
  · unfold coordDualKretschmannOf
    have hdet_rel : (Matrix.of (g₁ y₀)).det = (Matrix.of J).det ^ 2 * (Matrix.of (g₂ (φ y₀))).det := by
      have hprod : Matrix.of (g₁ y₀) = (Matrix.of J).transpose * Matrix.of (g₂ (φ y₀)) * Matrix.of J := by
        ext σ lam; rw [Matrix.of_apply, hmatch.self_of_nhds σ lam]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, J, Finset.sum_mul]
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
      rw [hprod, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
    have hsqrt_rel : √|(Matrix.of (g₁ y₀)).det| = |(Matrix.of J).det| * √|(Matrix.of (g₂ (φ y₀))).det| := by
      rw [hdet_rel, abs_mul, abs_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
    have hsum_rel :
        (∑ α, ∑ β, ∑ γ, ∑ δ, ∑ α', ∑ β', ∑ ρ, ∑ σ,
          leviCivita4 γ δ ρ σ * mat4Inv (g₁ y₀) α α' * mat4Inv (g₁ y₀) β β' *
          coordRiemannLowOf g₁ y₀ α β γ δ * coordRiemannLowOf g₁ y₀ α' β' ρ σ) =
        (Matrix.of J).det *
        (∑ a, ∑ b, ∑ c, ∑ d, ∑ a', ∑ b', ∑ r, ∑ s,
          leviCivita4 c d r s * mat4Inv (g₂ (φ y₀)) a a' * mat4Inv (g₂ (φ y₀)) b b' *
          coordRiemannLowOf g₂ (φ y₀) a b c d * coordRiemannLowOf g₂ (φ y₀) a' b' r s) := by
      rw [← dual_kretschmann_contract4 (mat4Inv (g₁ y₀)) (mat4Inv (g₂ (φ y₀))) J (coordRiemannLowOf g₂ (φ y₀)) hinv_push]
      apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
      apply Finset.sum_congr rfl; intro γ _; apply Finset.sum_congr rfl; intro δ _
      apply Finset.sum_congr rfl; intro α' _; apply Finset.sum_congr rfl; intro β' _
      apply Finset.sum_congr rfl; intro ρ _; apply Finset.sum_congr rfl; intro σ _
      rw [hR_low α β γ δ, hR_low α' β' ρ σ]
    rw [hsqrt_rel, hsum_rel]
    have hsign : (Matrix.of J).det / |(Matrix.of J).det| = if 0 < (Matrix.of J).det then (1 : ℝ) else -1 := by
      split_ifs with hpos
      · rw [abs_of_pos hpos, div_self (ne_of_gt hpos)]
      · have hneg : (Matrix.of J).det < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hdetJ
        rw [abs_of_neg hneg]; field_simp [ne_of_lt hneg]
    have hJne : |(Matrix.of J).det| ≠ 0 := abs_ne_zero.mpr hdetJ
    rw [← hsign]; field_simp [hJne]

private lemma covDeriv_pullback_of_isometry
    {g₁ g₂ : E4 → Fin 4 → Fin 4 → ℝ} {φ : E4 → E4} {y₀ : E4}
    (hsym₁ : ∀ y i j, g₁ y i j = g₁ y j i) (hsym₂ : ∀ z a b, g₂ z a b = g₂ z b a)
    (hg₁ : ∀ i j, ContDiffAt ℝ 2 (fun y => g₁ y i j) y₀)
    (hg₂ : ∀ a b, ContDiffAt ℝ 2 (fun z => g₂ z a b) (φ y₀))
    (hdet₁ : (Matrix.of (g₁ y₀)).det ≠ 0) (hdet₂ : (Matrix.of (g₂ (φ y₀))).det ≠ 0)
    (hφ : ContDiffAt ℝ 3 φ y₀)
    (hmatch : ∀ᶠ y in 𝓝 y₀, ∀ μ ν : Fin 4,
      g₁ y μ ν = ∑ a, ∑ b, g₂ (φ y) a b *
        (fderiv ℝ φ y (coordinateVector μ)) a * (fderiv ℝ φ y (coordinateVector ν)) b) :
    let J : Fin 4 → Fin 4 → ℝ := fun a μ => (fderiv ℝ φ y₀ (coordinateVector μ)) a
    (∀ (ξ₁ ξ₂ : E4 → Fin 4 → ℝ),
      (∀ a, DifferentiableAt ℝ (fun z => ξ₂ z a) (φ y₀)) →
      (∀ᶠ y in 𝓝 y₀, ∀ μ, ξ₁ y μ = ∑ a, ξ₂ (φ y) a * (fderiv ℝ φ y (coordinateVector μ)) a) →
      ∀ ρ μ : Fin 4,
        (coordinateD (fun y => ξ₁ y μ) y₀ ρ - ∑ lam, coordChristoffelOf g₁ y₀ lam ρ μ * ξ₁ y₀ lam) =
        ∑ a, ∑ b, (coordinateD (fun z => ξ₂ z b) (φ y₀) a -
          ∑ c, coordChristoffelOf g₂ (φ y₀) c a b * ξ₂ (φ y₀) c) * J a ρ * J b μ) ∧
    (∀ (K₁ K₂ : E4 → Fin 4 → Fin 4 → ℝ),
      (∀ a b, DifferentiableAt ℝ (fun z => K₂ z a b) (φ y₀)) →
      (∀ᶠ y in 𝓝 y₀, ∀ μ ν, K₁ y μ ν = ∑ a, ∑ b, K₂ (φ y) a b *
        (fderiv ℝ φ y (coordinateVector μ)) a * (fderiv ℝ φ y (coordinateVector ν)) b) →
      ∀ ρ μ ν : Fin 4,
        (coordinateD (fun y => K₁ y μ ν) y₀ ρ -
          ∑ lam, coordChristoffelOf g₁ y₀ lam ρ μ * K₁ y₀ lam ν -
          ∑ lam, coordChristoffelOf g₁ y₀ lam ρ ν * K₁ y₀ μ lam) =
        ∑ a, ∑ b, ∑ c, (coordinateD (fun z => K₂ z b c) (φ y₀) a -
          ∑ d, coordChristoffelOf g₂ (φ y₀) d a b * K₂ (φ y₀) d c -
          ∑ d, coordChristoffelOf g₂ (φ y₀) d a c * K₂ (φ y₀) b d) * J a ρ * J b μ * J c ν) := by
  intro J
  let Jf : E4 → Fin 4 → Fin 4 → ℝ := fun z a μ => (fderiv ℝ φ z (coordinateVector μ)) a
  have hchr : ∀ c ρ μ : Fin 4,
      (∑ lam, J c lam * coordChristoffelOf g₁ y₀ lam ρ μ) =
      (∑ a, ∑ b, coordChristoffelOf g₂ (φ y₀) c a b * J a ρ * J b μ) +
        coordinateD (fun z => Jf z c μ) y₀ ρ :=
    (christoffel_pullback_of_isometry hsym₁ hsym₂ hg₁ hg₂ hdet₁ hdet₂ hφ hmatch).self_of_nhds
  have hJ_diff : ∀ a μ : Fin 4, DifferentiableAt ℝ (fun z => Jf z a μ) y₀ := fun a μ =>
    (proj4 a).differentiableAt.comp y₀
      (((hφ.fderiv_right (m := 2) (by norm_num)).differentiableAt (by simp)).clm_apply (differentiableAt_const _))
  constructor
  · intro ξ₁ ξ₂ hξ₂ hξm ρ μ
    have hev_t : (fun t => ξ₁ (Function.update y₀ ρ t) μ) =ᶠ[𝓝 (y₀ ρ)]
        fun t => ∑ b, ξ₂ (φ (Function.update y₀ ρ t)) b * Jf (Function.update y₀ ρ t) b μ := by
      filter_upwards [eventually_update_of_nhds hξm ρ] with t ht; exact ht μ
    have hR : HasDerivAt (fun t => ∑ b, ξ₂ (φ (Function.update y₀ ρ t)) b * Jf (Function.update y₀ ρ t) b μ)
        (∑ b, ((∑ a, coordinateD (fun z => ξ₂ z b) (φ y₀) a * J a ρ) * J b μ +
               ξ₂ (φ y₀) b * coordinateD (fun z => Jf z b μ) y₀ ρ)) (y₀ ρ) := by
      refine HasDerivAt.fun_sum fun b _ => ?_
      have h1 : HasDerivAt (fun t => ξ₂ (φ (Function.update y₀ ρ t)) b)
          (∑ a, coordinateD (fun z => ξ₂ z b) (φ y₀) a * J a ρ) (y₀ ρ) :=
        (hasDerivAt_update_of_differentiableAt ((hξ₂ b).comp y₀ (hφ.differentiableAt (by simp))) ρ).congr_deriv
          (coordinateD_chain_rule (hξ₂ b) (hφ.differentiableAt (by simp)) ρ)
      have h2 := hasDerivAt_update_of_differentiableAt (hJ_diff b μ) ρ
      simpa only [Function.update_eq_self] using h1.fun_mul h2
    have hcd : coordinateD (fun y => ξ₁ y μ) y₀ ρ =
        ∑ b, ((∑ a, coordinateD (fun z => ξ₂ z b) (φ y₀) a * J a ρ) * J b μ +
              ξ₂ (φ y₀) b * coordinateD (fun z => Jf z b μ) y₀ ρ) := by
      change deriv (fun t => ξ₁ (Function.update y₀ ρ t) μ) (y₀ ρ) = _
      rw [hev_t.deriv_eq, hR.deriv]
    rw [hcd]
    have hξ0 := hξm.self_of_nhds
    have hG : (∑ lam, coordChristoffelOf g₁ y₀ lam ρ μ * ξ₁ y₀ lam) =
        ∑ c, ξ₂ (φ y₀) c * (∑ lam, J c lam * coordChristoffelOf g₁ y₀ lam ρ μ) := by
      simp_rw [hξ0, Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro lam _; ring
    rw [hG]; simp_rw [hchr _ ρ μ, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    have hs1 : (∑ b, ∑ a, coordinateD (fun z => ξ₂ z b) (φ y₀) a * J a ρ * J b μ) =
        ∑ a, ∑ b, coordinateD (fun z => ξ₂ z b) (φ y₀) a * J a ρ * J b μ := Finset.sum_comm
    have hs2 : (∑ c, ∑ a, ∑ b, ξ₂ (φ y₀) c * (coordChristoffelOf g₂ (φ y₀) c a b * J a ρ * J b μ)) =
        ∑ a, ∑ b, ∑ c, coordChristoffelOf g₂ (φ y₀) c a b * ξ₂ (φ y₀) c * J a ρ * J b μ := by
      calc
        ∑ c, ∑ a, ∑ b, ξ₂ (φ y₀) c * (coordChristoffelOf g₂ (φ y₀) c a b * J a ρ * J b μ)
          = ∑ a, ∑ c, ∑ b, ξ₂ (φ y₀) c * (coordChristoffelOf g₂ (φ y₀) c a b * J a ρ * J b μ) := Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ c, ξ₂ (φ y₀) c * (coordChristoffelOf g₂ (φ y₀) c a b * J a ρ * J b μ) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro c _; ring
    rw [hs1, hs2]
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    ring
  · intro K₁ K₂ hK₂ hKm ρ μ ν
    have hev_t : (fun t => K₁ (Function.update y₀ ρ t) μ ν) =ᶠ[𝓝 (y₀ ρ)]
        fun t => ∑ b, ∑ c, K₂ (φ (Function.update y₀ ρ t)) b c *
          Jf (Function.update y₀ ρ t) b μ * Jf (Function.update y₀ ρ t) c ν := by
      filter_upwards [eventually_update_of_nhds hKm ρ] with t ht; exact ht μ ν
    have hR : HasDerivAt (fun t => ∑ b, ∑ c, K₂ (φ (Function.update y₀ ρ t)) b c *
          Jf (Function.update y₀ ρ t) b μ * Jf (Function.update y₀ ρ t) c ν)
        (∑ b, ∑ c, (((∑ a, coordinateD (fun z => K₂ z b c) (φ y₀) a * J a ρ) * J b μ +
                     K₂ (φ y₀) b c * coordinateD (fun z => Jf z b μ) y₀ ρ) * J c ν +
                    K₂ (φ y₀) b c * J b μ * coordinateD (fun z => Jf z c ν) y₀ ρ)) (y₀ ρ) := by
      refine HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun c _ => ?_
      have h1 : HasDerivAt (fun t => K₂ (φ (Function.update y₀ ρ t)) b c)
          (∑ a, coordinateD (fun z => K₂ z b c) (φ y₀) a * J a ρ) (y₀ ρ) :=
        (hasDerivAt_update_of_differentiableAt ((hK₂ b c).comp y₀ (hφ.differentiableAt (by simp))) ρ).congr_deriv
          (coordinateD_chain_rule (hK₂ b c) (hφ.differentiableAt (by simp)) ρ)
      have h2 := hasDerivAt_update_of_differentiableAt (hJ_diff b μ) ρ
      have h3 := hasDerivAt_update_of_differentiableAt (hJ_diff c ν) ρ
      simpa only [Function.update_eq_self] using (h1.fun_mul h2).fun_mul h3
    have hcd : coordinateD (fun y => K₁ y μ ν) y₀ ρ =
        ∑ b, ∑ c, (((∑ a, coordinateD (fun z => K₂ z b c) (φ y₀) a * J a ρ) * J b μ +
                    K₂ (φ y₀) b c * coordinateD (fun z => Jf z b μ) y₀ ρ) * J c ν +
                   K₂ (φ y₀) b c * J b μ * coordinateD (fun z => Jf z c ν) y₀ ρ) := by
      change deriv (fun t => K₁ (Function.update y₀ ρ t) μ ν) (y₀ ρ) = _
      rw [hev_t.deriv_eq, hR.deriv]
    rw [hcd]
    have hK0 := hKm.self_of_nhds
    have hG1 : (∑ lam, coordChristoffelOf g₁ y₀ lam ρ μ * K₁ y₀ lam ν) =
        ∑ d, ∑ c, K₂ (φ y₀) d c * (∑ lam, J d lam * coordChristoffelOf g₁ y₀ lam ρ μ) * J c ν := by
      simp_rw [hK0 _ ν, Finset.mul_sum]
      calc
        ∑ lam, ∑ d, ∑ c, coordChristoffelOf g₁ y₀ lam ρ μ * (K₂ (φ y₀) d c * J d lam * J c ν)
          = ∑ d, ∑ lam, ∑ c, coordChristoffelOf g₁ y₀ lam ρ μ * (K₂ (φ y₀) d c * J d lam * J c ν) := Finset.sum_comm
        _ = ∑ d, ∑ c, ∑ lam, coordChristoffelOf g₁ y₀ lam ρ μ * (K₂ (φ y₀) d c * J d lam * J c ν) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro d _; apply Finset.sum_congr rfl; intro c _
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro lam _; ring
    have hG2 : (∑ lam, coordChristoffelOf g₁ y₀ lam ρ ν * K₁ y₀ μ lam) =
        ∑ b, ∑ d, K₂ (φ y₀) b d * J b μ * (∑ lam, J d lam * coordChristoffelOf g₁ y₀ lam ρ ν) := by
      simp_rw [hK0 μ, Finset.mul_sum]
      calc
        ∑ lam, ∑ b, ∑ d, coordChristoffelOf g₁ y₀ lam ρ ν * (K₂ (φ y₀) b d * J b μ * J d lam)
          = ∑ b, ∑ lam, ∑ d, coordChristoffelOf g₁ y₀ lam ρ ν * (K₂ (φ y₀) b d * J b μ * J d lam) := Finset.sum_comm
        _ = ∑ b, ∑ d, ∑ lam, coordChristoffelOf g₁ y₀ lam ρ ν * (K₂ (φ y₀) b d * J b μ * J d lam) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro d _
            apply Finset.sum_congr rfl; intro lam _; ring
    rw [hG1, hG2]
    simp_rw [hchr _ ρ μ, hchr _ ρ ν, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    have hs0 : (∑ b, ∑ c, ∑ a, coordinateD (fun z => K₂ z b c) (φ y₀) a * J a ρ * J b μ * J c ν) =
        ∑ a, ∑ b, ∑ c, coordinateD (fun z => K₂ z b c) (φ y₀) a * J a ρ * J b μ * J c ν := by
      calc
        ∑ b, ∑ c, ∑ a, coordinateD (fun z => K₂ z b c) (φ y₀) a * J a ρ * J b μ * J c ν
          = ∑ b, ∑ a, ∑ c, coordinateD (fun z => K₂ z b c) (φ y₀) a * J a ρ * J b μ * J c ν :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ c, coordinateD (fun z => K₂ z b c) (φ y₀) a * J a ρ * J b μ * J c ν := Finset.sum_comm
    have hs1 : (∑ d, ∑ c, ∑ a, ∑ b, K₂ (φ y₀) d c * (coordChristoffelOf g₂ (φ y₀) d a b * J a ρ * J b μ) * J c ν) =
        ∑ a, ∑ b, ∑ c, ∑ d, coordChristoffelOf g₂ (φ y₀) d a b * K₂ (φ y₀) d c * J a ρ * J b μ * J c ν := by
      calc
        ∑ d, ∑ c, ∑ a, ∑ b, K₂ (φ y₀) d c * (coordChristoffelOf g₂ (φ y₀) d a b * J a ρ * J b μ) * J c ν
          = ∑ d, ∑ a, ∑ c, ∑ b, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a, ∑ d, ∑ c, ∑ b, _ := Finset.sum_comm
        _ = ∑ a, ∑ d, ∑ b, ∑ c, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ d, ∑ c, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ c, ∑ d, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro d _; ring
    have hs2 : (∑ b, ∑ d, ∑ a, ∑ c, K₂ (φ y₀) b d * J b μ * (coordChristoffelOf g₂ (φ y₀) d a c * J a ρ * J c ν)) =
        ∑ a, ∑ b, ∑ c, ∑ d, coordChristoffelOf g₂ (φ y₀) d a c * K₂ (φ y₀) b d * J a ρ * J b μ * J c ν := by
      calc
        ∑ b, ∑ d, ∑ a, ∑ c, K₂ (φ y₀) b d * J b μ * (coordChristoffelOf g₂ (φ y₀) d a c * J a ρ * J c ν)
          = ∑ b, ∑ a, ∑ d, ∑ c, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ d, ∑ c, _ := Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ c, ∑ d, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro d _; ring
    rw [hs0, hs1, hs2]
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    ring

/-! #### Section 6.3: All-Chart Intrinsic 4D Curvature Contractions on ALL of `Attached P` (Poles + Corners Included) -/

/-- All-chart inverse metric `g^{i j}` of `C2KerrAllChartLocalConnection.entry P a p u`. -/
def allInverseEntry (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    (u : E4) (i j : Fin 4) : ℝ :=
  mat4Inv (entry P a p u) i j

/-- All-chart Levi-Civita Christoffel symbols `Γ^lam_{μ ν}` of `entry P a p` on `(allChart P a p).target`
(covering every EF chart, both poles, and all outer/inner corner bifurcation spheres). -/
def allChristoffel (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    (u : E4) (lam μ ν : Fin 4) : ℝ :=
  coordChristoffelOf (entry P a p) u lam μ ν

/-- All-chart 4D coordinate Riemann tensor `R^rho_{σ μ ν}` on `(allChart P a p).target`. -/
def allCoordRiemann (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    (u : E4) (rho σ μ ν : Fin 4) : ℝ :=
  coordRiemannOf (allChristoffel P a p) u rho σ μ ν

/-- All-chart 4D lowered coordinate Riemann tensor `R_{α β μ ν}` on `(allChart P a p).target`. -/
def allCoordRiemannLow (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    (u : E4) (α β μ ν : Fin 4) : ℝ :=
  coordRiemannLowOf (entry P a p) u α β μ ν

/-- All-chart 4D coordinate Ricci tensor `R_{σ ν}` on `(allChart P a p).target`. -/
def allCoordRicci (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    (u : E4) (σ ν : Fin 4) : ℝ :=
  coordRicciOf (entry P a p) u σ ν

/-- All-chart 4D coordinate Kretschmann scalar `R_{α β γ δ} R^{α β γ δ}` on `(allChart P a p).target`. -/
def allCoordKretschmann (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    (u : E4) : ℝ :=
  coordKretschmannOf (entry P a p) u

/-- All-chart 4D coordinate oriented dual Weyl contraction `R_{α β γ δ} (*R)^{α β γ δ}`
on `(allChart P a p).target`. -/
def allCoordDualKretschmann (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    (u : E4) : ℝ :=
  coordDualKretschmannOf (entry P a p) u

private lemma entry_det_ne_zero (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    (u : E4) (hu : u ∈ (allChart P a p).target) : (Matrix.of (entry P a p u)).det ≠ 0 := by
  obtain ⟨L, hL⟩ := lowering_isInvertible P a p u hu
  intro h0
  obtain ⟨v, hv0, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hLv : lowering P a p u v = 0 := by
    ext i; rw [lowering_apply]
    simpa [Matrix.mulVec, dotProduct] using congrFun hmv i
  have hLv' : L v = 0 := by change (L : E4 →L[ℝ] E4) v = 0; rw [hL]; exact hLv
  exact hv0 (L.injective (hLv'.trans (map_zero L).symm))

private lemma fullMetric_det_formula (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) :
    (Matrix.of (fullMetric s M a x)).det = -((kerrSigmaVal a x * Real.sin (x 2)) ^ 2) := by
  have hη_det : (Matrix.of kerrEta).det = -1 := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue]
    have h00 : (0 : Fin 4).succAbove 0 = 1 := by decide
    have h01 : (0 : Fin 4).succAbove 1 = 2 := by decide
    have h02 : (0 : Fin 4).succAbove 2 = 3 := by decide
    have h10 : (1 : Fin 4).succAbove 0 = 0 := by decide
    have h11 : (1 : Fin 4).succAbove 1 = 2 := by decide
    have h12 : (1 : Fin 4).succAbove 2 = 3 := by decide
    have h20 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have h21 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have h22 : (2 : Fin 4).succAbove 2 = 3 := by decide
    have h30 : (3 : Fin 4).succAbove 0 = 0 := by decide
    have h31 : (3 : Fin 4).succAbove 1 = 1 := by decide
    have h32 : (3 : Fin 4).succAbove 2 = 2 := by decide
    have hs2 : Fin.succ (2 : Fin 3) = 3 := by decide
    simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, hs2,
      Matrix.of_apply, kerrEta]
    norm_num
  have hprod : Matrix.of (fullMetric s M a x) =
      (Matrix.of (kerrCoframe s M a x)).transpose * Matrix.of kerrEta * Matrix.of (kerrCoframe s M a x) := by
    ext μ ν
    rw [Matrix.of_apply, ← kerrCoframe_metric_entry s M a x hS μ ν]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  rw [hprod, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hη_det]
  have hcd := kerrCoframe_det s M a x hS
  change (Matrix.of (kerrCoframe s M a x)).det = s * kerrSigmaVal a x * Real.sin (x 2) at hcd
  rw [hcd]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring

private lemma leviCivita4_swap_pairs (a b c d : Fin 4) :
    leviCivita4 a b c d = leviCivita4 c d a b := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hsign : Equiv.Perm.sign σ = 1 := by
    simp [σ, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)]
  have hsub : (Matrix.of (fun i j : Fin 4 => if i = ![c, d, a, b] j then (1 : ℝ) else 0)) =
      (Matrix.of (fun i j : Fin 4 => if i = ![a, b, c, d] j then (1 : ℝ) else 0)).submatrix id σ := by
    ext i j
    have hv : ![c, d, a, b] j = ![a, b, c, d] (σ j) := by
      fin_cases j <;> simp [σ, Equiv.swap_apply_def]
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, hv]
  unfold leviCivita4
  rw [hsub, Matrix.det_permute', hsign]; simp

private lemma fullMetric_coord_invariants_match (s M a : ℝ) (x : E4) (hs : s ^ 2 = 1)
    (hS : 0 < kerrSigmaVal a x) (hsn : Real.sin (x 2) ≠ 0) :
    (∀ σ ν, coordRicciOf (fullMetric s M a) x σ ν = coordRicci s M a x σ ν) ∧
    coordKretschmannOf (fullMetric s M a) x = coordKretschmann s M a x ∧
    (coordDualKretschmannOf (fullMetric s M a) x) ^ 2 = (coordDualKretschmann s M a x) ^ 2 := by
  have hopen : ∀ᶠ y in 𝓝 x, 0 < kerrSigmaVal a y ∧ Real.sin (y 2) ≠ 0 := by
    have h1 := ((kerrSigmaVal_contDiffAt a x).continuousAt).eventually (isOpen_Ioi.mem_nhds hS)
    have h2 : ContinuousAt (fun y : E4 => Real.sin (y 2)) x :=
      Real.continuous_sin.continuousAt.comp ((continuous_apply 2).continuousAt)
    exact h1.and (h2.eventually (isOpen_ne.mem_nhds hsn))
  have hinv_eq : ∀ y, 0 < kerrSigmaVal a y → Real.sin (y 2) ≠ 0 →
      ∀ i j, mat4Inv (fullMetric s M a y) i j = kerrFullInverse s M a y i j := by
    intro y hSy hsny
    have hmul : Matrix.of (fullMetric s M a y) * Matrix.of (kerrFullInverse s M a y) = 1 :=
      fullMetric_mul_kerrFullInverse s M a y hs hSy hsny
    have hdet : (Matrix.of (fullMetric s M a y)).det ≠ 0 := by
      rw [fullMetric_det_formula s M a y hs hSy]
      exact neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero (ne_of_gt hSy) hsny))
    have heq : (Matrix.of (fullMetric s M a y))⁻¹ = Matrix.of (kerrFullInverse s M a y) := by
      calc
        (Matrix.of (fullMetric s M a y))⁻¹
          = (Matrix.of (fullMetric s M a y))⁻¹ * (Matrix.of (fullMetric s M a y) * Matrix.of (kerrFullInverse s M a y)) := by
              rw [hmul, Matrix.mul_one]
        _ = Matrix.of (kerrFullInverse s M a y) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
    intro i j; exact congrFun (congrFun heq i) j
  have hchr_ev : ∀ᶠ y in 𝓝 x, ∀ lam μ ν,
      coordChristoffelOf (fullMetric s M a) y lam μ ν = kerrChristoffel s M a y lam μ ν := by
    filter_upwards [hopen] with y ⟨hSy, hsny⟩ lam μ ν
    unfold coordChristoffelOf
    rw [kerrChristoffel_eq_raised_actualFirstKind s M a y hs hSy hsny lam μ ν]
    apply Finset.sum_congr rfl; intro σ _
    rw [hinv_eq y hSy hsny lam σ]; rfl
  have hR_eq : ∀ rho σ μ ν,
      coordRiemannOf (coordChristoffelOf (fullMetric s M a)) x rho σ μ ν =
      coordRiemann s M a x rho σ μ ν := by
    intro rho σ μ ν
    unfold coordRiemannOf coordRiemann
    have hcd : ∀ α β γ : Fin 4,
        coordinateD (fun y => coordChristoffelOf (fullMetric s M a) y rho β γ) x α =
        coordinateD (fun y => kerrChristoffel s M a y rho β γ) x α := by
      intro α β γ; unfold coordinateD
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [eventually_update_of_nhds hchr_ev α] with t ht; exact ht rho β γ
    rw [hcd μ ν σ, hcd ν μ σ]
    simp_rw [hchr_ev.self_of_nhds]
  have hRlow_eq : ∀ α β μ ν,
      coordRiemannLowOf (fullMetric s M a) x α β μ ν = coordRiemannLow s M a x α β μ ν := by
    intro α β μ ν; unfold coordRiemannLowOf coordRiemannLow
    apply Finset.sum_congr rfl; intro rho _; rw [hR_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro σ ν; unfold coordRicciOf coordRicci
    apply Finset.sum_congr rfl; intro μ _; exact hR_eq μ σ μ ν
  · unfold coordKretschmannOf coordKretschmann coordRiemannUp
    simp_rw [hinv_eq x hS hsn, hRlow_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro σ _; apply Finset.sum_congr rfl; intro ρ _
    apply Finset.sum_congr rfl; intro μ _; apply Finset.sum_congr rfl; intro ν _
    apply Finset.sum_congr rfl; intro σ' _; apply Finset.sum_congr rfl; intro ρ' _
    apply Finset.sum_congr rfl; intro μ' _; apply Finset.sum_congr rfl; intro ν' _; ring
  · have hdet_g : (Matrix.of (fullMetric s M a x)).det = -((kerrSigmaVal a x * Real.sin (x 2)) ^ 2) :=
      fullMetric_det_formula s M a x hs hS
    have hdet_ne : (Matrix.of (fullMetric s M a x)).det ≠ 0 := by
      rw [hdet_g]; exact neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero (ne_of_gt hS) hsn))
    have hdet_inv : (Matrix.of (kerrFullInverse s M a x)).det =
        -((kerrSigmaVal a x * Real.sin (x 2)) ^ 2)⁻¹ := by
      have hmul := fullMetric_mul_kerrFullInverse s M a x hs hS hsn
      have hd := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_one] at hd
      change (Matrix.of (fullMetric s M a x)).det * (Matrix.of (kerrFullInverse s M a x)).det = 1 at hd
      rw [hdet_g] at hd
      have hne : (kerrSigmaVal a x * Real.sin (x 2)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (mul_ne_zero (ne_of_gt hS) hsn)
      field_simp [hne]; linarith
    have hdual_rel : coordDualKretschmann s M a x =
        -(if 0 < Real.sin (x 2) then (1 : ℝ) else -1) * coordDualKretschmannOf (fullMetric s M a) x := by
      unfold coordDualKretschmann coordDualKretschmannOf coordRiemannMix coordRiemannUp
      simp_rw [hinv_eq x hS hsn, hRlow_eq]
      let gI := kerrFullInverse s M a x
      let R := coordRiemannLow s M a x
      have hsum_eq :
          (∑ σ, ∑ ρ, ∑ μ, ∑ ν, ∑ α, ∑ β,
            (kerrSigmaVal a x * Real.sin (x 2) * leviCivita4 μ ν α β) *
            (∑ α', ∑ β', gI α α' * gI β β' * R σ ρ α' β') *
            (∑ σ', ∑ ρ', ∑ μ', ∑ ν', gI σ σ' * gI ρ ρ' * gI μ μ' * gI ν ν' * R σ' ρ' μ' ν')) =
          (kerrSigmaVal a x * Real.sin (x 2) * (Matrix.of gI).det) *
            ∑ σ, ∑ ρ, ∑ α', ∑ β', ∑ σ', ∑ ρ', ∑ μ', ∑ ν',
              leviCivita4 α' β' μ' ν' * gI σ σ' * gI ρ ρ' * R σ ρ α' β' * R σ' ρ' μ' ν' := by
        have hstep : ∀ σ ρ,
            (∑ μ, ∑ ν, ∑ α, ∑ β,
              (kerrSigmaVal a x * Real.sin (x 2) * leviCivita4 μ ν α β) *
              (∑ α', ∑ β', gI α α' * gI β β' * R σ ρ α' β') *
              (∑ σ', ∑ ρ', ∑ μ', ∑ ν', gI σ σ' * gI ρ ρ' * gI μ μ' * gI ν ν' * R σ' ρ' μ' ν')) =
            (kerrSigmaVal a x * Real.sin (x 2) * (Matrix.of gI).det) *
              ∑ α', ∑ β', ∑ σ', ∑ ρ', ∑ μ', ∑ ν',
                leviCivita4 α' β' μ' ν' * gI σ σ' * gI ρ ρ' * R σ ρ α' β' * R σ' ρ' μ' ν' := by
          intro σ ρ
          have hrew : ∀ μ ν α β,
              (kerrSigmaVal a x * Real.sin (x 2) * leviCivita4 μ ν α β) *
              (∑ α', ∑ β', gI α α' * gI β β' * R σ ρ α' β') *
              (∑ σ', ∑ ρ', ∑ μ', ∑ ν', gI σ σ' * gI ρ ρ' * gI μ μ' * gI ν ν' * R σ' ρ' μ' ν') =
              (kerrSigmaVal a x * Real.sin (x 2)) *
              (leviCivita4 μ ν α β *
                (∑ μ', ∑ ν', (∑ σ', ∑ ρ', gI σ σ' * gI ρ ρ' * R σ' ρ' μ' ν') * gI μ μ' * gI ν ν') *
                (∑ α', ∑ β', R σ ρ α' β' * gI α α' * gI β β')) := by
            intro μ ν α β
            have hA : (∑ α', ∑ β', gI α α' * gI β β' * R σ ρ α' β') =
                ∑ α', ∑ β', R σ ρ α' β' * gI α α' * gI β β' := by
              apply Finset.sum_congr rfl; intro α' _; apply Finset.sum_congr rfl; intro β' _; ring
            have hB : (∑ σ', ∑ ρ', ∑ μ', ∑ ν', gI σ σ' * gI ρ ρ' * gI μ μ' * gI ν ν' * R σ' ρ' μ' ν') =
                ∑ μ', ∑ ν', (∑ σ', ∑ ρ', gI σ σ' * gI ρ ρ' * R σ' ρ' μ' ν') * gI μ μ' * gI ν ν' := by
              calc
                _ = ∑ σ', ∑ μ', ∑ ρ', ∑ ν', gI σ σ' * gI ρ ρ' * gI μ μ' * gI ν ν' * R σ' ρ' μ' ν' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ μ', ∑ σ', ∑ ρ', ∑ ν', gI σ σ' * gI ρ ρ' * gI μ μ' * gI ν ν' * R σ' ρ' μ' ν' := Finset.sum_comm
                _ = ∑ μ', ∑ σ', ∑ ν', ∑ ρ', gI σ σ' * gI ρ ρ' * gI μ μ' * gI ν ν' * R σ' ρ' μ' ν' := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ μ', ∑ ν', ∑ σ', ∑ ρ', gI σ σ' * gI ρ ρ' * gI μ μ' * gI ν ν' * R σ' ρ' μ' ν' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = _ := by
                    apply Finset.sum_congr rfl; intro μ' _; apply Finset.sum_congr rfl; intro ν' _
                    rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro σ' _
                    rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro ρ' _; ring
            rw [hA, hB]; ring
          have hpull :
              (∑ μ, ∑ ν, ∑ α, ∑ β,
                (kerrSigmaVal a x * Real.sin (x 2) * leviCivita4 μ ν α β) *
                (∑ α', ∑ β', gI α α' * gI β β' * R σ ρ α' β') *
                (∑ σ', ∑ ρ', ∑ μ', ∑ ν', gI σ σ' * gI ρ ρ' * gI μ μ' * gI ν ν' * R σ' ρ' μ' ν')) =
              (kerrSigmaVal a x * Real.sin (x 2)) *
              ∑ μ, ∑ ν, ∑ α, ∑ β, leviCivita4 μ ν α β *
                (∑ μ', ∑ ν', (∑ σ', ∑ ρ', gI σ σ' * gI ρ ρ' * R σ' ρ' μ' ν') * gI μ μ' * gI ν ν') *
                (∑ α', ∑ β', R σ ρ α' β' * gI α α' * gI β β') := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro μ _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ν _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro α _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro β _; exact hrew μ ν α β
          rw [hpull, sum_contract_lc4 (fun i j => gI j i)]
          have hlc : ∀ μ' ν' α' β',
              (∑ μ, ∑ ν, ∑ α, ∑ β, leviCivita4 μ ν α β * gI μ μ' * gI ν ν' * gI α α' * gI β β') =
              (Matrix.of gI).det * leviCivita4 α' β' μ' ν' := by
            intro μ' ν' α' β'
            rw [← leviCivita4_swap_pairs μ' ν' α' β', ← sum_leviCivita4_mul_matrix (Matrix.of gI) μ' ν' α' β']
            apply Finset.sum_congr rfl; intro μ _; apply Finset.sum_congr rfl; intro ν _
            apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
            simp only [Matrix.of_apply]
          have hexp :
              (kerrSigmaVal a x * Real.sin (x 2)) *
                (∑ μ', ∑ ν', ∑ α', ∑ β',
                  (∑ μ, ∑ ν, ∑ α, ∑ β, leviCivita4 μ ν α β * gI μ μ' * gI ν ν' * gI α α' * gI β β') *
                  (∑ σ', ∑ ρ', gI σ σ' * gI ρ ρ' * R σ' ρ' μ' ν') * R σ ρ α' β') =
              (kerrSigmaVal a x * Real.sin (x 2) * (Matrix.of gI).det) *
                ∑ μ', ∑ ν', ∑ α', ∑ β', ∑ σ', ∑ ρ',
                  leviCivita4 α' β' μ' ν' * gI σ σ' * gI ρ ρ' * R σ ρ α' β' * R σ' ρ' μ' ν' := by
            rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro μ' _
            rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro ν' _
            rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro α' _
            rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro β' _
            rw [hlc μ' ν' α' β']
            have h1 : (Matrix.of gI).det * leviCivita4 α' β' μ' ν' *
                (∑ σ', ∑ ρ', gI σ σ' * gI ρ ρ' * R σ' ρ' μ' ν') * R σ ρ α' β' =
                ∑ σ', ∑ ρ', (Matrix.of gI).det * leviCivita4 α' β' μ' ν' *
                  (gI σ σ' * gI ρ ρ' * R σ' ρ' μ' ν') * R σ ρ α' β' := by
              conv_lhs => arg 1; rw [Finset.mul_sum]
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro σ' _
              conv_lhs => arg 1; rw [Finset.mul_sum]
              rw [Finset.sum_mul]
            rw [h1, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro σ' _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro ρ' _; ring
          refine hexp.trans ?_
          apply congrArg ((kerrSigmaVal a x * Real.sin (x 2) * (Matrix.of gI).det) * ·)
          calc
            ∑ μ', ∑ ν', ∑ α', ∑ β', ∑ σ', ∑ ρ', leviCivita4 α' β' μ' ν' * gI σ σ' * gI ρ ρ' * R σ ρ α' β' * R σ' ρ' μ' ν'
              = ∑ μ', ∑ α', ∑ ν', ∑ β', ∑ σ', ∑ ρ', leviCivita4 α' β' μ' ν' * gI σ σ' * gI ρ ρ' * R σ ρ α' β' * R σ' ρ' μ' ν' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ α', ∑ μ', ∑ ν', ∑ β', ∑ σ', ∑ ρ', leviCivita4 α' β' μ' ν' * gI σ σ' * gI ρ ρ' * R σ ρ α' β' * R σ' ρ' μ' ν' := Finset.sum_comm
            _ = ∑ α', ∑ μ', ∑ β', ∑ ν', ∑ σ', ∑ ρ', leviCivita4 α' β' μ' ν' * gI σ σ' * gI ρ ρ' * R σ ρ α' β' * R σ' ρ' μ' ν' := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ α', ∑ β', ∑ μ', ∑ ν', ∑ σ', ∑ ρ', leviCivita4 α' β' μ' ν' * gI σ σ' * gI ρ ρ' * R σ ρ α' β' * R σ' ρ' μ' ν' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ α', ∑ β', ∑ μ', ∑ σ', ∑ ν', ∑ ρ', leviCivita4 α' β' μ' ν' * gI σ σ' * gI ρ ρ' * R σ ρ α' β' * R σ' ρ' μ' ν' := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ α', ∑ β', ∑ σ', ∑ μ', ∑ ν', ∑ ρ', leviCivita4 α' β' μ' ν' * gI σ σ' * gI ρ ρ' * R σ ρ α' β' * R σ' ρ' μ' ν' := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ α', ∑ β', ∑ σ', ∑ μ', ∑ ρ', ∑ ν', leviCivita4 α' β' μ' ν' * gI σ σ' * gI ρ ρ' * R σ ρ α' β' * R σ' ρ' μ' ν' := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ρ _; exact hstep σ ρ
      rw [hsum_eq, hdet_inv]
      have hsq : √|(Matrix.of (fullMetric s M a x)).det| = kerrSigmaVal a x * |Real.sin (x 2)| := by
        rw [hdet_g, abs_neg, abs_pow, Real.sqrt_sq (abs_nonneg _), abs_mul, abs_of_pos hS]
      rw [hsq]
      have hcoeff : (1 / 2 : ℝ) * (kerrSigmaVal a x * Real.sin (x 2) * -((kerrSigmaVal a x * Real.sin (x 2)) ^ 2)⁻¹) =
          -(if 0 < Real.sin (x 2) then (1 : ℝ) else -1) * (1 / (2 * (kerrSigmaVal a x * |Real.sin (x 2)|))) := by
        have hSne : kerrSigmaVal a x ≠ 0 := ne_of_gt hS
        split_ifs with hp
        · rw [abs_of_pos hp]; field_simp [hSne, hsn]
        · have hneg : Real.sin (x 2) < 0 := lt_of_le_of_ne (le_of_not_gt hp) hsn
          rw [abs_of_neg hneg]; field_simp [hSne, hsn]
      rw [← mul_assoc, hcoeff, mul_assoc]
    rw [hdual_rel]; split_ifs <;> ring

private lemma allChart_nonpolar_ef_isometry (P : C2KerrCornerAttachment.Parameters)
    (a : Piece) (p : Sphere) (u : E4) (c' : Chart) (y : E4)
    (hu : u ∈ (allChart P a p).target) (hy : y ∈ eulerRegularSet P) (_hsn : Real.sin (y 2) ≠ 0)
    (heq : allParameter P a p u = attachedEuler P c' y) :
    let φ : E4 → E4 := allChart P a p ∘ attachedEuler P c'
    φ y = u ∧ ContDiffAt ℝ ω φ y ∧
    (∀ᶠ z in 𝓝 y, allParameter P a p (φ z) = attachedEuler P c' z) ∧
    (∀ᶠ z in 𝓝 y, ∀ μ ν : Fin 4,
      fullMetric (chartSign c') P.M P.a z μ ν =
        ∑ i, ∑ j, entry P a p (φ z) i j *
          (fderiv ℝ φ z (coordinateVector μ)) i * (fderiv ℝ φ z (coordinateVector ν)) j) := by
  intro φ
  have hsrc : attachedEuler P c' y ∈ (allChart P a p).source := by
    rw [← heq]; simpa only [allChart_inverse] using (allChart P a p).map_target hu
  have hφy : φ y = u := by
    change allChart P a p (attachedEuler P c' y) = u
    rw [← heq]; simpa only [allChart_inverse] using (allChart P a p).right_inv hu
  have hφ_ω : ContDiffAt ℝ ω φ y :=
    ((allChart_analyticAt P a p (attachedEuler P c' y) hsrc).comp y
      (attachedEuler_analyticAt P c' y hy)).contDiffAt
  have hreg_ev : ∀ᶠ z in 𝓝 y, z ∈ eulerRegularSet P :=
    (eulerRegularSet_open P).mem_nhds hy
  have hsrc_ev : ∀ᶠ z in 𝓝 y, attachedEuler P c' z ∈ (allChart P a p).source :=
    ((attachedEuler_analyticAt P c' y hy).continuousAt).eventually
      ((allChart P a p).open_source.mem_nhds hsrc)
  have hcomp_ev : ∀ᶠ z in 𝓝 y, allParameter P a p (φ z) = attachedEuler P c' z := by
    filter_upwards [hsrc_ev] with z hz
    simpa only [allChart_inverse] using (allChart P a p).left_inv hz
  refine ⟨hφy, hφ_ω, hcomp_ev, ?_⟩
  filter_upwards [hreg_ev, hsrc_ev, hcomp_ev.eventually_nhds] with z hz hzsrc hcev
  have hztgt : φ z ∈ (allChart P a p).target := (allChart P a p).map_source hzsrc
  have hinv : allParameter P a p (φ z) = attachedEuler P c' z := hcev.self_of_nhds
  have hmd_φ : MDifferentiableAt CoordinateModel CoordinateModel φ z :=
    (((allChart_analyticAt P a p (attachedEuler P c' z) hzsrc).comp z
      (attachedEuler_analyticAt P c' z hz)).mdifferentiableAt (by simp))
  have hmd_p : MDifferentiableAt CoordinateModel ProductModel (allParameter P a p) (φ z) :=
    (allParameter_analyticAt P a p (φ z) hztgt).mdifferentiableAt (by simp)
  have hcev' : (allParameter P a p ∘ φ) =ᶠ[𝓝 z] attachedEuler P c' := hcev
  have hmf := Filter.EventuallyEq.mfderiv_eq (I := CoordinateModel) (I' := ProductModel) hcev'
  have heq_f : ∀ dir : E4,
      allDerivativeEquiv P a p (φ z) hztgt (fderiv ℝ φ z dir) =
        mfderiv CoordinateModel ProductModel (allParameter P a p ∘ φ) z dir := by
    intro dir
    rw [allDerivativeEquiv_apply, mfderiv_comp_apply z hmd_p hmd_φ dir, mfderiv_eq_fderiv]; rfl
  intro μ ν
  have hret := actual_metric_return P a p (φ z) hztgt
    (fderiv ℝ φ z (coordinateVector μ)) (fderiv ℝ φ z (coordinateVector ν))
  rw [← hret, heq_f, heq_f]
  have hmet := attachedEuler_fullMetric_return P c' z (coordinateVector μ) (coordinateVector ν) hz
  have hpair : (∑ i, ∑ j, fullMetric (chartSign c') P.M P.a z i j *
      coordinateVector μ i * coordinateVector ν j) = fullMetric (chartSign c') P.M P.a z μ ν := by
    have h1 : ∀ i, (∑ j, fullMetric (chartSign c') P.M P.a z i j * coordinateVector μ i * coordinateVector ν j) =
        fullMetric (chartSign c') P.M P.a z i ν * coordinateVector μ i := fun i => by
      simp [coordinateVector]
    simp_rw [h1]; simp [coordinateVector]
  rw [← hpair, ← hmet]
  calc
    metric P (attachedEuler P c' z)
        (mfderiv CoordinateModel NativeModel (attachedEuler P c') z (coordinateVector μ))
        (mfderiv CoordinateModel NativeModel (attachedEuler P c') z (coordinateVector ν))
      = metric P (allParameter P a p (φ z))
          (mfderiv CoordinateModel NativeModel (attachedEuler P c') z (coordinateVector μ))
          (mfderiv CoordinateModel NativeModel (attachedEuler P c') z (coordinateVector ν)) :=
        metric_congr_point P hinv.symm _ _
    _ = metric P (allParameter P a p (φ z))
          (mfderiv CoordinateModel ProductModel (allParameter P a p ∘ φ) z (coordinateVector μ))
          (mfderiv CoordinateModel ProductModel (allParameter P a p ∘ φ) z (coordinateVector ν)) := by
        rw [hmf]; rfl

private lemma continuousAt_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → E4 → ℝ} {x : E4}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun y => ∑ i ∈ s, f i y) x :=
  tendsto_finset_sum s fun i hi => hf i hi

private lemma allCoord_curvature_continuousAt (P : C2KerrCornerAttachment.Parameters)
    (a : Piece) (p : Sphere) (u : E4) (hu : u ∈ (allChart P a p).target) :
    (∀ σ ν, ContinuousAt (fun v => allCoordRicci P a p v σ ν) u) ∧
    ContinuousAt (fun v => allCoordKretschmann P a p v) u ∧
    ContinuousAt (fun v => allCoordDualKretschmann P a p v) u := by
  have hg : ∀ i j, ContDiffAt ℝ 3 (fun v => entry P a p v i j) u :=
    fun i j => ((entry_analyticAt P a p u hu i j).contDiffAt (n := ω)).of_le (by simp)
  have hdet := entry_det_ne_zero P a p u hu
  have hinv_c : ∀ i j, ContDiffAt ℝ 2 (fun v => mat4Inv (entry P a p v) i j) u :=
    fun i j => mat4Inv_contDiffAt (fun r c => (hg r c).of_le (by norm_num)) hdet i j
  have hchr_c : ∀ lam μ ν, ContDiffAt ℝ 2 (fun v => allChristoffel P a p v lam μ ν) u := by
    intro lam μ ν; unfold allChristoffel coordChristoffelOf
    refine ContDiffAt.sum fun σ _ => (hinv_c lam σ).mul ?_
    exact (((coordinateD_contDiffAt_of_contDiffAt (k := 2) (hg σ ν) μ).add
      (coordinateD_contDiffAt_of_contDiffAt (k := 2) (hg σ μ) ν)).sub
      (coordinateD_contDiffAt_of_contDiffAt (k := 2) (hg μ ν) σ)).div_const 2
  have hR_c : ∀ rho σ μ ν, ContinuousAt (fun v => allCoordRiemann P a p v rho σ μ ν) u := by
    intro rho σ μ ν; unfold allCoordRiemann coordRiemannOf
    exact (((coordinateD_contDiffAt_of_contDiffAt (k := 1) (hchr_c rho ν σ) μ).continuousAt).sub
      ((coordinateD_contDiffAt_of_contDiffAt (k := 1) (hchr_c rho μ σ) ν).continuousAt)).add
      (continuousAt_finset_sum' _ fun lam _ =>
        (((hchr_c rho μ lam).continuousAt).mul ((hchr_c lam ν σ).continuousAt)).sub
        (((hchr_c rho ν lam).continuousAt).mul ((hchr_c lam μ σ).continuousAt)))
  have hRlow_c : ∀ α β μ ν, ContinuousAt (fun v => allCoordRiemannLow P a p v α β μ ν) u := by
    intro α β μ ν; unfold allCoordRiemannLow coordRiemannLowOf
    exact continuousAt_finset_sum' _ fun rho _ => ((hg α rho).continuousAt).mul (hR_c rho β μ ν)
  refine ⟨?_, ?_, ?_⟩
  · intro σ ν; unfold allCoordRicci coordRicciOf
    exact continuousAt_finset_sum' _ fun μ _ => hR_c μ σ μ ν
  · unfold allCoordKretschmann coordKretschmannOf
    exact continuousAt_finset_sum' _ fun α _ => continuousAt_finset_sum' _ fun β _ =>
      continuousAt_finset_sum' _ fun γ _ => continuousAt_finset_sum' _ fun δ _ =>
      continuousAt_finset_sum' _ fun α' _ => continuousAt_finset_sum' _ fun β' _ =>
      continuousAt_finset_sum' _ fun γ' _ => continuousAt_finset_sum' _ fun δ' _ =>
        ((((((hinv_c α α').continuousAt.mul (hinv_c β β').continuousAt).mul
          (hinv_c γ γ').continuousAt).mul (hinv_c δ δ').continuousAt).mul
          (hRlow_c α β γ δ)).mul (hRlow_c α' β' γ' δ'))
  · unfold allCoordDualKretschmann coordDualKretschmannOf
    have hsqrt_c : ContinuousAt (fun v => √|(Matrix.of (entry P a p v)).det|) u :=
      Real.continuous_sqrt.continuousAt.comp
        (continuous_abs.continuousAt.comp (mat4_det_contDiffAt hg).continuousAt)
    have hsqrt_ne : 2 * √|(Matrix.of (entry P a p u)).det| ≠ 0 :=
      mul_ne_zero (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hdet)))
    exact (continuousAt_const.div (continuousAt_const.mul hsqrt_c) hsqrt_ne).mul
      (continuousAt_finset_sum' _ fun α _ => continuousAt_finset_sum' _ fun β _ =>
        continuousAt_finset_sum' _ fun γ _ => continuousAt_finset_sum' _ fun δ _ =>
        continuousAt_finset_sum' _ fun α' _ => continuousAt_finset_sum' _ fun β' _ =>
        continuousAt_finset_sum' _ fun ρ _ => continuousAt_finset_sum' _ fun σ _ =>
          ((((continuousAt_const.mul (hinv_c α α').continuousAt).mul (hinv_c β β').continuousAt).mul
            (hRlow_c α β γ δ)).mul (hRlow_c α' β' ρ σ)))

private lemma kerrCoframe_contDiffAt3 (s M a : ℝ) (y : E4) (hS : 0 < kerrSigmaVal a y) (r k : Fin 4) :
    ContDiffAt ℝ 3 (fun z => kerrCoframe s M a z r k) y := by
  have hS3 : ContDiffAt ℝ 3 (fun z : E4 => kerrSigmaVal a z) y := by
    unfold kerrSigmaVal
    exact ((contDiff_apply ℝ ℝ 1).contDiffAt.pow 2).add
      (contDiffAt_const.mul ((Real.contDiff_cos.contDiffAt.comp y (contDiff_apply ℝ ℝ 2).contDiffAt).pow 2))
  have hρ3 : ContDiffAt ℝ 3 (fun z : E4 => kerrRho a z) y :=
    (Real.contDiffAt_sqrt (ne_of_gt hS)).comp y hS3
  have hD3 : ContDiffAt ℝ 3 (fun z : E4 => Delta M a (z 1)) y := by
    unfold Delta
    exact (((contDiff_apply ℝ ℝ 1).contDiffAt.pow 2).sub
      (contDiffAt_const.mul (contDiff_apply ℝ ℝ 1).contDiffAt)).add contDiffAt_const
  have hsn3 : ContDiffAt ℝ 3 (fun z : E4 => Real.sin (z 2)) y :=
    Real.contDiff_sin.contDiffAt.comp y (contDiff_apply ℝ ℝ 2).contDiffAt
  have h2S : (2 : ℝ) * kerrSigmaVal a y ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hS)
  fin_cases r <;> fin_cases k <;> dsimp only [kerrCoframe]
  all_goals try exact contDiffAt_const
  · exact (contDiffAt_const (c := -a)).mul (hsn3.pow 2)
  · exact hD3.neg.div ((contDiffAt_const (c := (2 : ℝ))).mul hS3) h2S
  · exact (((contDiffAt_const (c := a)).mul hD3).mul (hsn3.pow 2)).div
      ((contDiffAt_const (c := (2 : ℝ))).mul hS3) h2S
  · exact hρ3
  · exact ((contDiffAt_const (c := -a)).mul hsn3).div hρ3 (kerrRho_ne_zero hS)
  · exact ((((contDiff_apply ℝ ℝ 1).contDiffAt.pow 2).add contDiffAt_const).mul hsn3).div hρ3 (kerrRho_ne_zero hS)

private lemma invert_J2 {J : Fin 4 → Fin 4 → ℝ} (hdetJ : (Matrix.of J).det ≠ 0)
    (T : Fin 4 → Fin 4 → ℝ) (hT : ∀ ρ μ, ∑ i, ∑ j, T i j * J i ρ * J j μ = 0) :
    ∀ i' j', T i' j' = 0 := by
  intro i' j'
  have hstep : ∑ ρ, ∑ μ, ∑ i, ∑ j, mat4Inv J ρ i' * mat4Inv J μ j' * (T i j * J i ρ * J j μ) = 0 := by
    refine Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun μ _ => ?_
    have h1 : (∑ i, ∑ j, mat4Inv J ρ i' * mat4Inv J μ j' * (T i j * J i ρ * J j μ)) =
        mat4Inv J ρ i' * mat4Inv J μ j' * ∑ i, ∑ j, T i j * J i ρ * J j μ := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
    rw [h1, hT ρ μ, mul_zero]
  have hre : (∑ ρ, ∑ μ, ∑ i, ∑ j, mat4Inv J ρ i' * mat4Inv J μ j' * (T i j * J i ρ * J j μ)) =
      ∑ i, ∑ j, (∑ ρ, J i ρ * mat4Inv J ρ i') * (∑ μ, J j μ * mat4Inv J μ j') * T i j := by
    calc
      ∑ ρ, ∑ μ, ∑ i, ∑ j, mat4Inv J ρ i' * mat4Inv J μ j' * (T i j * J i ρ * J j μ)
        = ∑ ρ, ∑ i, ∑ μ, ∑ j, mat4Inv J ρ i' * mat4Inv J μ j' * (T i j * J i ρ * J j μ) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ ρ, ∑ μ, ∑ j, mat4Inv J ρ i' * mat4Inv J μ j' * (T i j * J i ρ * J j μ) := Finset.sum_comm
      _ = ∑ i, ∑ ρ, ∑ j, ∑ μ, mat4Inv J ρ i' * mat4Inv J μ j' * (T i j * J i ρ * J j μ) := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ ρ, ∑ μ, mat4Inv J ρ i' * mat4Inv J μ j' * (T i j * J i ρ * J j μ) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro ρ _
          rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro μ _; ring
  rw [hre] at hstep
  have hred : (∑ i, ∑ j, (∑ ρ, J i ρ * mat4Inv J ρ i') * (∑ μ, J j μ * mat4Inv J μ j') * T i j) = T i' j' := by
    have h1 : ∀ i, (∑ j, (∑ ρ, J i ρ * mat4Inv J ρ i') * (∑ μ, J j μ * mat4Inv J μ j') * T i j) =
        if i = i' then T i j' else 0 := by
      intro i
      have h2 : ∀ j, (∑ ρ, J i ρ * mat4Inv J ρ i') * (∑ μ, J j μ * mat4Inv J μ j') * T i j =
          if j = j' then (if i = i' then T i j else 0) else 0 := by
        intro j; rw [mul_mat4Inv hdetJ i i', mul_mat4Inv hdetJ j j']; split_ifs <;> ring
      simp_rw [h2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rwa [hred] at hstep

private lemma invert_J3 {J : Fin 4 → Fin 4 → ℝ} (hdetJ : (Matrix.of J).det ≠ 0)
    (T : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hT : ∀ ρ μ ν, ∑ i, ∑ j, ∑ k, T i j k * J i ρ * J j μ * J k ν = 0) :
    ∀ i' j' k', T i' j' k' = 0 := by
  intro i' j' k'
  have hstep1 : ∀ ρ j' k', ∑ i, T i j' k' * J i ρ = 0 := by
    intro ρ
    refine invert_J2 hdetJ (fun j k => ∑ i, T i j k * J i ρ) ?_
    intro μ ν
    have hrew : (∑ j, ∑ k, (∑ i, T i j k * J i ρ) * J j μ * J k ν) =
        ∑ i, ∑ j, ∑ k, T i j k * J i ρ * J j μ * J k ν := by
      have hs : ∀ j k, (∑ i, T i j k * J i ρ) * J j μ * J k ν = ∑ i, T i j k * J i ρ * J j μ * J k ν := by
        intro j k; rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [hs]
      calc
        ∑ j, ∑ k, ∑ i, T i j k * J i ρ * J j μ * J k ν
          = ∑ j, ∑ i, ∑ k, T i j k * J i ρ * J j μ * J k ν := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k, T i j k * J i ρ * J j μ * J k ν := Finset.sum_comm
    rw [hrew, hT ρ μ ν]
  have hstep2 : ∑ ρ, ∑ i, mat4Inv J ρ i' * (T i j' k' * J i ρ) = 0 := by
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [← Finset.mul_sum, hstep1 ρ j' k', mul_zero]
  rw [Finset.sum_comm] at hstep2
  have hred : ∀ i, (∑ ρ, mat4Inv J ρ i' * (T i j' k' * J i ρ)) = if i = i' then T i j' k' else 0 := by
    intro i
    have hq : (∑ ρ, mat4Inv J ρ i' * (T i j' k' * J i ρ)) = (∑ ρ, J i ρ * mat4Inv J ρ i') * T i j' k' := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ρ _; ring
    rw [hq, mul_mat4Inv hdetJ i i']; split_ifs <;> ring
  simp_rw [hred, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hstep2
  exact hstep2

private lemma allCoord_curvature_at_nonpolar_ef (P : C2KerrCornerAttachment.Parameters)
    (a : Piece) (p : Sphere) (u : E4) (c' : Chart) (y : E4)
    (hu : u ∈ (allChart P a p).target) (hy : y ∈ eulerRegularSet P) (hsn : Real.sin (y 2) ≠ 0)
    (heq : allParameter P a p u = attachedEuler P c' y) :
    (∀ σ ν, allCoordRicci P a p u σ ν = 0) ∧
    allCoordKretschmann P a p u = attachedKretschmann P (allParameter P a p u) ∧
    (allCoordDualKretschmann P a p u) ^ 2 = (attachedDualKretschmann P (allParameter P a p u)) ^ 2 := by
  have hS : 0 < kerrSigmaVal P.a y := (eulerRegularSet_formula P y).mp hy
  have hs := chartSign_square c'
  obtain ⟨hφy, hφ_ω, _, hmatch⟩ := allChart_nonpolar_ef_isometry P a p u c' y hu hy hsn heq
  have hg₁ : ∀ i j, ContDiffAt ℝ 3 (fun z => fullMetric (chartSign c') P.M P.a z i j) y := by
    intro i j
    have hev : (fun z : E4 => fullMetric (chartSign c') P.M P.a z i j) =ᶠ[𝓝 y]
        fun z => ∑ r, ∑ q, kerrEta r q * kerrCoframe (chartSign c') P.M P.a z r i *
          kerrCoframe (chartSign c') P.M P.a z q j := by
      filter_upwards [((kerrSigmaVal_contDiffAt P.a y).continuousAt).eventually (isOpen_Ioi.mem_nhds hS)]
        with z hz
      exact (kerrCoframe_metric_entry (chartSign c') P.M P.a z hz i j).symm
    exact (ContDiffAt.sum fun r _ => ContDiffAt.sum fun q _ =>
      (contDiffAt_const.mul (kerrCoframe_contDiffAt3 (chartSign c') P.M P.a y hS r i)).mul
        (kerrCoframe_contDiffAt3 (chartSign c') P.M P.a y hS q j)).congr_of_eventuallyEq hev
  have hg₂ : ∀ i j, ContDiffAt ℝ 3 (fun v => entry P a p v i j) ((allChart P a p ∘ attachedEuler P c') y) := by
    rw [hφy]; exact fun i j => ((entry_analyticAt P a p u hu i j).contDiffAt (n := ω)).of_le (by simp)
  have hdet₁ : (Matrix.of (fullMetric (chartSign c') P.M P.a y)).det ≠ 0 := by
    rw [fullMetric_det_formula (chartSign c') P.M P.a y hs hS]
    exact neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero (ne_of_gt hS) hsn))
  have hdet₂ : (Matrix.of (entry P a p ((allChart P a p ∘ attachedEuler P c') y))).det ≠ 0 := by
    rw [hφy]; exact entry_det_ne_zero P a p u hu
  obtain ⟨hRic_pb, hK_pb, hD_pb⟩ := riemann_and_contractions_pullback_of_isometry
    (fullMetric_symmetric (chartSign c') P.M P.a) (entry_symmetric P a p)
    hg₁ hg₂ hdet₁ hdet₂ (hφ_ω.of_le (by simp)) hmatch
  obtain ⟨hRic_m, hK_m, hD_m⟩ := fullMetric_coord_invariants_match (chartSign c') P.M P.a y hs hS hsn
  obtain ⟨hK_att, hD_att, _⟩ := attachedEuler_curvature_contractions_match_global P c' y hy hsn
  rw [hφy] at hRic_pb hK_pb hD_pb
  -- Invert J on hRic_pb to get allCoordRicci P a p u = 0!
  let J : Fin 4 → Fin 4 → ℝ := fun i μ => (fderiv ℝ (allChart P a p ∘ attachedEuler P c') y (coordinateVector μ)) i
  have hdetJ : (Matrix.of J).det ≠ 0 := by
    have hprod : Matrix.of (fullMetric (chartSign c') P.M P.a y) =
        (Matrix.of J).transpose * Matrix.of (entry P a p u) * Matrix.of J := by
      ext σ lam; rw [Matrix.of_apply, hmatch.self_of_nhds σ lam, hφy]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, J, Finset.sum_mul]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    intro h0; apply hdet₁
    rw [hprod, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · refine invert_J2 hdetJ (allCoordRicci P a p u) ?_
    intro σ ν; unfold allCoordRicci
    rw [← hRic_pb σ ν, hRic_m σ ν]
    exact coordRicci_eq_zero (chartSign c') P.M P.a y hs hS hsn σ ν
  · rw [heq, ← hK_att, ← hK_m, hK_pb]; rfl
  · rw [heq, ← hD_att, ← hD_m, hD_pb]
    change (allCoordDualKretschmann P a p u) ^ 2 =
      ((if 0 < (Matrix.of J).det then (1 : ℝ) else -1) * allCoordDualKretschmann P a p u) ^ 2
    split_ifs <;> ring

/-- **All-Chart Intrinsic 4D Ricci-Flatness on ALL of `Attached P` (Poles and Corner Spheres Included):**
At EVERY point `u ∈ (allChart P a p).target` of EVERY piece `a : Piece` (both EF charts and both
outer/inner Kruskal bifurcation corner collars) and BOTH stereographic sphere charts `p : Sphere`
(including BOTH poles and ALL bifurcation corner spheres!), the exact 4D coordinate Ricci tensor
of `entry P a p` vanishes identically: `allCoordRicci P a p u σ ν = 0`. -/
theorem allCoordRicci_eq_zero (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    (u : E4) (hu : u ∈ (allChart P a p).target) (σ ν : Fin 4) :
    allCoordRicci P a p u σ ν = 0 := by
  obtain ⟨useq, c', y, hlim, htgt, hnp⟩ := exists_seq_nonpolar_ef_in_allChart P a p u hu
  have hcont := ((allCoord_curvature_continuousAt P a p u hu).1 σ ν).tendsto.comp hlim
  have hzero : ∀ n, allCoordRicci P a p (useq n) σ ν = 0 := fun n =>
    (allCoord_curvature_at_nonpolar_ef P a p (useq n) c' (y n) (htgt n)
      (hnp n).1 (hnp n).2.1 (hnp n).2.2).1 σ ν
  have hconst : Tendsto (fun n => allCoordRicci P a p (useq n) σ ν) atTop (𝓝 0) := by
    simp_rw [hzero]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hcont hconst

/-- **All-Chart Intrinsic 4D Kretschmann Scalar on ALL of `Attached P` (Poles and Corner Spheres Included):**
At EVERY point `u ∈ (allChart P a p).target` of EVERY chart `(allChart P a p)` (including BOTH
poles and ALL outer/inner bifurcation corner spheres; ZERO `sin θ ≠ 0` hypothesis!), the exact
4D coordinate Kretschmann contraction `allCoordKretschmann P a p u` equals
`GlobalCausalBridges.attachedKretschmann P (allParameter P a p u)`. -/
theorem allCoordKretschmann_eq_attached (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    (u : E4) (hu : u ∈ (allChart P a p).target) :
    allCoordKretschmann P a p u = attachedKretschmann P (allParameter P a p u) := by
  obtain ⟨useq, c', y, hlim, htgt, hnp⟩ := exists_seq_nonpolar_ef_in_allChart P a p u hu
  have hcontL := (allCoord_curvature_continuousAt P a p u hu).2.1.tendsto.comp hlim
  have hpar_cont : ContinuousAt (allParameter P a p) u :=
    (allParameter_analyticAt P a p u hu).continuousAt
  have hrad_c : ContinuousAt (fun v => attachedRadius P (allParameter P a p v)) u :=
    (attachedRadius_continuous P).continuousAt.comp hpar_cont
  have hcos_c : ContinuousAt (fun v => attachedCosTheta P (allParameter P a p v)) u :=
    (attachedCosTheta_continuous P).continuousAt.comp hpar_cont
  have hSig_c : ContinuousAt (fun v => attachedSigma P (allParameter P a p v)) u := by
    unfold attachedSigma kerrSigmaCoord
    exact (hrad_c.pow 2).add (continuousAt_const.mul (hcos_c.pow 2))
  have hy_c : ContinuousAt (fun v => P.a * attachedCosTheta P (allParameter P a p v)) u :=
    continuousAt_const.mul hcos_c
  have hKatt_c : ContinuousAt (fun v => attachedKretschmann P (allParameter P a p v)) u := by
    unfold attachedKretschmann kerrKretschmannCoord
    have hden : (attachedSigma P (allParameter P a p u)) ^ 6 ≠ 0 :=
      pow_ne_zero 6 (ne_of_gt (attachedSigma_pos P _))
    refine ContinuousAt.div ?_ (hSig_c.pow 6) hden
    exact continuousAt_const.mul
      ((((hrad_c.pow 6).sub ((continuousAt_const.mul (hrad_c.pow 4)).mul (hy_c.pow 2))).add
        ((continuousAt_const.mul (hrad_c.pow 2)).mul (hy_c.pow 4))).sub (hy_c.pow 6))
  have hcontR := hKatt_c.tendsto.comp hlim
  have heq : ∀ n, allCoordKretschmann P a p (useq n) = attachedKretschmann P (allParameter P a p (useq n)) :=
    fun n => (allCoord_curvature_at_nonpolar_ef P a p (useq n) c' (y n) (htgt n)
      (hnp n).1 (hnp n).2.1 (hnp n).2.2).2.1
  exact tendsto_nhds_unique hcontL (hcontR.congr fun n => (heq n).symm)

/-- **All-Chart Intrinsic 4D Dual Weyl Contraction on ALL of `Attached P` (Poles and Corner Spheres Included):**
At EVERY point `u ∈ (allChart P a p).target` (including BOTH poles and ALL outer/inner corner
bifurcation spheres), `(allCoordDualKretschmann P a p u)² = (attachedDualKretschmann P (allParameter P a p u))²`,
and hence `allCoordDualKretschmann P a p u = ± attachedDualKretschmann P (allParameter P a p u)`
(where the sign `±1` reflects the orientation of the chart `(a, p)`). -/
theorem allCoordDualKretschmann_sq_eq_attached (P : C2KerrCornerAttachment.Parameters)
    (a : Piece) (p : Sphere) (u : E4) (hu : u ∈ (allChart P a p).target) :
    (allCoordDualKretschmann P a p u) ^ 2 = (attachedDualKretschmann P (allParameter P a p u)) ^ 2 ∧
    (allCoordDualKretschmann P a p u = attachedDualKretschmann P (allParameter P a p u) ∨
     allCoordDualKretschmann P a p u = -attachedDualKretschmann P (allParameter P a p u)) := by
  obtain ⟨useq, c', y, hlim, htgt, hnp⟩ := exists_seq_nonpolar_ef_in_allChart P a p u hu
  have hcontL := ((allCoord_curvature_continuousAt P a p u hu).2.2.pow 2).tendsto.comp hlim
  have hpar_cont : ContinuousAt (allParameter P a p) u :=
    (allParameter_analyticAt P a p u hu).continuousAt
  have hrad_c : ContinuousAt (fun v => attachedRadius P (allParameter P a p v)) u :=
    (attachedRadius_continuous P).continuousAt.comp hpar_cont
  have hcos_c : ContinuousAt (fun v => attachedCosTheta P (allParameter P a p v)) u :=
    (attachedCosTheta_continuous P).continuousAt.comp hpar_cont
  have hSig_c : ContinuousAt (fun v => attachedSigma P (allParameter P a p v)) u := by
    unfold attachedSigma kerrSigmaCoord
    exact (hrad_c.pow 2).add (continuousAt_const.mul (hcos_c.pow 2))
  have hy_c : ContinuousAt (fun v => P.a * attachedCosTheta P (allParameter P a p v)) u :=
    continuousAt_const.mul hcos_c
  have hDatt_c : ContinuousAt (fun v => (attachedDualKretschmann P (allParameter P a p v)) ^ 2) u := by
    unfold attachedDualKretschmann kerrDualKretschmannCoord
    have hden : (attachedSigma P (allParameter P a p u)) ^ 6 ≠ 0 :=
      pow_ne_zero 6 (ne_of_gt (attachedSigma_pos P _))
    refine ContinuousAt.pow (ContinuousAt.neg (ContinuousAt.div ?_ (hSig_c.pow 6) hden)) 2
    exact continuousAt_const.mul
      ((((continuousAt_const.mul (hrad_c.pow 5)).mul hy_c).sub
        ((continuousAt_const.mul (hrad_c.pow 3)).mul (hy_c.pow 3))).add
        ((continuousAt_const.mul hrad_c).mul (hy_c.pow 5)))
  have hcontR := hDatt_c.tendsto.comp hlim
  have heq : ∀ n, (allCoordDualKretschmann P a p (useq n)) ^ 2 =
      (attachedDualKretschmann P (allParameter P a p (useq n))) ^ 2 :=
    fun n => (allCoord_curvature_at_nonpolar_ef P a p (useq n) c' (y n) (htgt n)
      (hnp n).1 (hnp n).2.1 (hnp n).2.2).2.2
  have hsq : (allCoordDualKretschmann P a p u) ^ 2 =
      (attachedDualKretschmann P (allParameter P a p u)) ^ 2 :=
    tendsto_nhds_unique hcontL (hcontR.congr fun n => (heq n).symm)
  exact ⟨hsq, sq_eq_sq_iff_eq_or_eq_neg.mp hsq⟩

/-- **All-Chart Two-Invariant Curvature Identity on ALL of `Attached P` (Poles and Corner Spheres Included):**
At EVERY point `u ∈ (allChart P a p).target` (every EF chart, both poles, and all outer/inner
corner bifurcation spheres):
`(allCoordKretschmann P a p u)² + (allCoordDualKretschmann P a p u)² = (48 M²)² / (attachedSigma P (allParameter P a p u))⁶`. -/
theorem allCoord_two_invariant_identity (P : C2KerrCornerAttachment.Parameters)
    (a : Piece) (p : Sphere) (u : E4) (hu : u ∈ (allChart P a p).target) :
    (allCoordKretschmann P a p u) ^ 2 + (allCoordDualKretschmann P a p u) ^ 2 =
      (48 * P.M ^ 2) ^ 2 / (attachedSigma P (allParameter P a p u)) ^ 6 := by
  rw [allCoordKretschmann_eq_attached P a p u hu,
    (allCoordDualKretschmann_sq_eq_attached P a p u hu).1]
  exact kerr_two_invariant_identity_coord P.M P.a
    (attachedRadius P (allParameter P a p u)) (attachedCosTheta P (allParameter P a p u))
    (attachedSigma_pos P (allParameter P a p u))

/-! #### Section 6.4: Global Intrinsic Killing Fields, Carter Tensor, All-Chart 5-Invariant Conservation, Global Carter Radial Law, & Unconditional `hFirstExit` Return -/

/-- Regular analytic Carter Killing tensor on the full outer Kruskal bifurcation collar
(smooth across `U = 0`, `V = 0`, `U = V = 0`, and both poles). -/
def outerCornerCarterFiber (P : C2KerrCornerAttachment.Parameters) (x : Space) (u v : Fiber x) : ℝ :=
  let r := C2KerrOuterBifurcation.rr P x
  let S := C2KerrOuterBifurcation.Sigma P r x.2
  let Rr := C2KerrOuterBifurcation.R P r
  let b1 := C2KerrOuterBifurcation.b1 P r
  let kap := C2KerrOuterBifurcation.kappa P
  let Er := C2KerrOuterBifurcation.E P r
  let e1 := C2KerrOuterBifurcation.eta x u
  let e2 := C2KerrOuterBifurcation.eta x v
  let a1 := axial x.2 u.2
  let a2 := axial x.2 v.2
  (-(P.a ^ 2 * ((x.2 : E3) 2) ^ 2)) * C2KerrOuterBifurcation.metric P x u v +
    S ^ 2 * C2GlobalSphere.round x.2 u.2 v.2 +
    P.a ^ 2 * (Rr + S) * a1 * a2 -
    (b1 * Rr / (2 * kap * Er)) * (e1 * a2 + a1 * e2) +
    (b1 ^ 2 * q x.2 / (4 * kap ^ 2 * Er ^ 2)) * e1 * e2

/-- Regular analytic Carter Killing tensor on the full inner Kruskal bifurcation collar
(smooth across `U = 0`, `V = 0`, `U = V = 0`, and both poles). -/
def innerCornerCarterFiber (P : C2KerrCornerAttachment.Parameters) (x : Space) (u v : Fiber x) : ℝ :=
  let r := C2KerrInnerBifurcation.rr P x
  let S := C2KerrInnerBifurcation.Sigma P r x.2
  let Rr := C2KerrInnerBifurcation.R P r
  let b1 := C2KerrInnerBifurcation.b1 P r
  let kap := C2KerrInnerBifurcation.kappa P
  let Er := C2KerrInnerBifurcation.E P r
  let e1 := C2KerrInnerBifurcation.eta x u
  let e2 := C2KerrInnerBifurcation.eta x v
  let a1 := axial x.2 u.2
  let a2 := axial x.2 v.2
  (-(P.a ^ 2 * ((x.2 : E3) 2) ^ 2)) * C2KerrInnerBifurcation.metric P x u v +
    S ^ 2 * C2GlobalSphere.round x.2 u.2 v.2 +
    P.a ^ 2 * (Rr + S) * a1 * a2 -
    (b1 * Rr / (2 * kap * Er)) * (e1 * a2 + a1 * e2) +
    (b1 ^ 2 * q x.2 / (4 * kap ^ 2 * Er ^ 2)) * e1 * e2

/-- Stationary Killing vector `ξ` on every piece (`∂_v` on EF, `boostGenerator - Ω_H ∂_φ` on corners). -/
def pieceStationaryFiber (P : C2KerrCornerAttachment.Parameters) (a : Piece) (x : Space) : Fiber x :=
  match a with
  | .ef _ => (angles 1 0, 0)
  | .corner t =>
      if t.1 then
        (angles (-C2KerrInnerBifurcation.kappa P * x.1 0) (C2KerrInnerBifurcation.kappa P * x.1 1),
         (-C2KerrInnerBifurcation.omega P) • axialVector x.2)
      else
        (angles (-C2KerrOuterBifurcation.kappa P * x.1 0) (C2KerrOuterBifurcation.kappa P * x.1 1),
         (-C2KerrOuterBifurcation.omega P) • axialVector x.2)

/-- Axial Killing vector `ψ = ∂_φ` on every piece (pole-free on all of `Space = E2 × S²`). -/
def pieceAxialFiber (x : Space) : Fiber x := (0, axialVector x.2)

/-- Piece-local Carter Killing tensor on every EF chart and every outer/inner corner collar. -/
def pieceCarterFiber (P : C2KerrCornerAttachment.Parameters) (a : Piece) (x : Space)
    (u v : Fiber x) : ℝ :=
  match a with
  | .ef c => carterFiberTensor (chartSign c) P.M P.a x u v
  | .corner t => if t.1 then innerCornerCarterFiber P x u v else outerCornerCarterFiber P x u v

private lemma tangentRotate_zero (t : ℝ) (p : Sphere) :
    tangentRotate t p 0 = 0 := by
  apply Subtype.ext; ext i
  fin_cases i <;> simp [tangentRotate, rotate, vec3]

private lemma tangentRotate_axialVector (t : ℝ) (p : Sphere) :
    tangentRotate t p (axialVector p) = axialVector (sphereRotate t p) := by
  apply Subtype.ext; ext i
  fin_cases i <;>
    (change (rotate t (vec3 (-(p : E3) 1) ((p : E3) 0) 0)) _ =
       (vec3 (-(rotate t (p : E3)) 1) ((rotate t (p : E3)) 0) 0) _
     simp [rotate, vec3]; try ring)

private def cornerCarterDiff (rc ro M a r z U V Er : ℝ) (incoming : Bool)
    (dU1 dV1 ax1 dU2 dV2 ax2 : ℝ) : ℝ :=
  let s : ℝ := if incoming then 1 else -1
  let Rr := r ^ 2 + a ^ 2
  let Rc := rc ^ 2 + a ^ 2
  let kap := (rc - ro) / (2 * Rc)
  let om := a / Rc
  let q := 1 - z ^ 2
  let S := r ^ 2 + a ^ 2 * z ^ 2
  let D := r ^ 2 - 2 * M * r + a ^ 2
  let b1 := -om * (r + rc)
  let L := 1 - a * om * q
  let W1 := (a * (r - ro) * L - Rr * b1) / S
  let J2 := q / S * (b1 ^ 2 - a * b1 * (r - ro) * (S + Rr * L) / Rr ^ 2)
  let c0 := S * (r - ro) / (2 * kap ^ 2 * Rr ^ 2 * Er)
  let aa := J2 / (4 * kap ^ 2 * Er ^ 2)
  let cc := W1 / (2 * kap * Er)
  let HH := 2 * M * r / S
  let e1 := V * dU1 - U * dV1
  let e2 := V * dU2 - U * dV2
  let dr1 := -(r - ro) * (V * dU1 + U * dV1) / (2 * kap * Rr * Er)
  let dr2 := -(r - ro) * (V * dU2 + U * dV2) / (2 * kap * Rr * Er)
  let dt1 := s * (if incoming then dV1 else dU1) / (kap * (if incoming then V else U))
  let dt2 := s * (if incoming then dV2 else dU2) / (kap * (if incoming then V else U))
  let dph1 := om * dt1 + s * b1 / (r - ro) * dr1
  let dph2 := om * dt2 + s * b1 / (r - ro) * dr2
  let th0_1 := dt1 - a * (ax1 + dph1 * q)
  let th0_2 := dt2 - a * (ax2 + dph2 * q)
  let th1_1 := -(D / (2 * S)) * th0_1 + s * dr1
  let th1_2 := -(D / (2 * S)) * th0_2 + s * dr2
  S * (-c0 * (dU1 * dV2 + dV1 * dU2) + aa * e1 * e2 + cc * (e1 * ax2 + ax1 * e2) +
        a ^ 2 * (1 + HH) * ax1 * ax2) -
    S * (th0_1 * th1_2 + th1_1 * th0_2) -
  (a ^ 2 * (Rr + S) * ax1 * ax2 - (b1 * Rr / (2 * kap * Er)) * (e1 * ax2 + ax1 * e2) +
    (b1 ^ 2 * q / (4 * kap ^ 2 * Er ^ 2)) * e1 * e2)

private lemma cornerCarterDiff_symm (rc ro M a r z U V Er : ℝ) (incoming : Bool)
    (dU1 dV1 ax1 dU2 dV2 ax2 : ℝ) :
    cornerCarterDiff rc ro M a r z U V Er incoming dU1 dV1 ax1 dU2 dV2 ax2 =
    cornerCarterDiff rc ro M a r z U V Er incoming dU2 dV2 ax2 dU1 dV1 ax1 := by
  unfold cornerCarterDiff; cases incoming <;> simp only [if_true, if_false, Bool.false_eq_true] <;> ring

private lemma cornerCarterDiff_bil (rc ro M a r z U V Er : ℝ) (incoming : Bool)
    (dU1 dV1 ax1 dU2 dV2 ax2 : ℝ) :
    cornerCarterDiff rc ro M a r z U V Er incoming dU1 dV1 ax1 dU2 dV2 ax2 =
      dU1 * dU2 * cornerCarterDiff rc ro M a r z U V Er incoming 1 0 0 1 0 0 +
      (dU1 * dV2 + dV1 * dU2) * cornerCarterDiff rc ro M a r z U V Er incoming 1 0 0 0 1 0 +
      (dU1 * ax2 + ax1 * dU2) * cornerCarterDiff rc ro M a r z U V Er incoming 1 0 0 0 0 1 +
      dV1 * dV2 * cornerCarterDiff rc ro M a r z U V Er incoming 0 1 0 0 1 0 +
      (dV1 * ax2 + ax1 * dV2) * cornerCarterDiff rc ro M a r z U V Er incoming 0 1 0 0 0 1 +
      ax1 * ax2 * cornerCarterDiff rc ro M a r z U V Er incoming 0 0 1 0 0 1 := by
  unfold cornerCarterDiff; cases incoming <;> simp only [if_true, if_false, Bool.false_eq_true] <;> ring

private lemma cornerCarterDiff_false_11 (rc ro M a r z U V Er : ℝ)
    (hrc : rc ≠ 0) (hord : rc - ro ≠ 0) (hsub : r - ro ≠ 0) (hEr : Er ≠ 0)
    (hRr : r ^ 2 + a ^ 2 ≠ 0) (hRc : rc ^ 2 + a ^ 2 ≠ 0) (hS : r ^ 2 + a ^ 2 * z ^ 2 ≠ 0)
    (h2M : 2 * M = rc + ro) (ha2 : a ^ 2 = rc * ro) (hrad : (r - rc) * Er = -(U * V))
    (hU : U ≠ 0) : cornerCarterDiff rc ro M a r z U V Er false 1 0 0 1 0 0 = 0 := by
  have hro : ro = a ^ 2 / rc := by field_simp [hrc]; linarith
  have hM : M = (rc + ro) / 2 := by linarith
  have hV : V = -(r - rc) * Er / U := by field_simp [hU]; linarith
  have hrc2 : rc ^ 2 - a ^ 2 ≠ 0 := by
    intro h; apply hord; exact (mul_eq_zero.mp (by nlinarith : rc * (rc - ro) = 0)).resolve_left hrc
  have hrrc : r * rc - a ^ 2 ≠ 0 := by
    intro h; apply hsub; exact (mul_eq_zero.mp (by nlinarith : rc * (r - ro) = 0)).resolve_left hrc
  rw [hro] at hord hsub
  unfold cornerCarterDiff; simp only [if_false, Bool.false_eq_true]
  rw [hV, hM, hro]; field_simp [hrc, hord, hsub, hrc2, hrrc, hEr, hRr, hRc, hS, hU]; ring

private lemma cornerCarterDiff_false_12 (rc ro M a r z U V Er : ℝ)
    (hrc : rc ≠ 0) (hord : rc - ro ≠ 0) (hsub : r - ro ≠ 0) (hEr : Er ≠ 0)
    (hRr : r ^ 2 + a ^ 2 ≠ 0) (hRc : rc ^ 2 + a ^ 2 ≠ 0) (hS : r ^ 2 + a ^ 2 * z ^ 2 ≠ 0)
    (h2M : 2 * M = rc + ro) (ha2 : a ^ 2 = rc * ro) (hrad : (r - rc) * Er = -(U * V))
    (hU : U ≠ 0) : cornerCarterDiff rc ro M a r z U V Er false 1 0 0 0 1 0 = 0 := by
  have hro : ro = a ^ 2 / rc := by field_simp [hrc]; linarith
  have hM : M = (rc + ro) / 2 := by linarith
  have hV : V = -(r - rc) * Er / U := by field_simp [hU]; linarith
  have hrc2 : rc ^ 2 - a ^ 2 ≠ 0 := by
    intro h; apply hord; exact (mul_eq_zero.mp (by nlinarith : rc * (rc - ro) = 0)).resolve_left hrc
  have hrrc : r * rc - a ^ 2 ≠ 0 := by
    intro h; apply hsub; exact (mul_eq_zero.mp (by nlinarith : rc * (r - ro) = 0)).resolve_left hrc
  rw [hro] at hord hsub
  unfold cornerCarterDiff; simp only [if_false, Bool.false_eq_true]
  rw [hV, hM, hro]; field_simp [hrc, hord, hsub, hrc2, hrrc, hEr, hRr, hRc, hS, hU]; ring

private lemma cornerCarterDiff_false_13 (rc ro M a r z U V Er : ℝ)
    (hrc : rc ≠ 0) (hord : rc - ro ≠ 0) (hsub : r - ro ≠ 0) (hEr : Er ≠ 0)
    (hRr : r ^ 2 + a ^ 2 ≠ 0) (hRc : rc ^ 2 + a ^ 2 ≠ 0) (hS : r ^ 2 + a ^ 2 * z ^ 2 ≠ 0)
    (h2M : 2 * M = rc + ro) (ha2 : a ^ 2 = rc * ro) (hrad : (r - rc) * Er = -(U * V))
    (hU : U ≠ 0) : cornerCarterDiff rc ro M a r z U V Er false 1 0 0 0 0 1 = 0 := by
  have hro : ro = a ^ 2 / rc := by field_simp [hrc]; linarith
  have hM : M = (rc + ro) / 2 := by linarith
  have hV : V = -(r - rc) * Er / U := by field_simp [hU]; linarith
  have hrc2 : rc ^ 2 - a ^ 2 ≠ 0 := by
    intro h; apply hord; exact (mul_eq_zero.mp (by nlinarith : rc * (rc - ro) = 0)).resolve_left hrc
  have hrrc : r * rc - a ^ 2 ≠ 0 := by
    intro h; apply hsub; exact (mul_eq_zero.mp (by nlinarith : rc * (r - ro) = 0)).resolve_left hrc
  rw [hro] at hord hsub
  unfold cornerCarterDiff; simp only [if_false, Bool.false_eq_true]
  rw [hV, hM, hro]; field_simp [hrc, hord, hsub, hrc2, hrrc, hEr, hRr, hRc, hS, hU]; ring

private lemma cornerCarterDiff_false_22 (rc ro M a r z U V Er : ℝ)
    (hrc : rc ≠ 0) (hord : rc - ro ≠ 0) (hsub : r - ro ≠ 0) (hEr : Er ≠ 0)
    (hRr : r ^ 2 + a ^ 2 ≠ 0) (hRc : rc ^ 2 + a ^ 2 ≠ 0) (hS : r ^ 2 + a ^ 2 * z ^ 2 ≠ 0)
    (h2M : 2 * M = rc + ro) (ha2 : a ^ 2 = rc * ro) (hrad : (r - rc) * Er = -(U * V))
    (hU : U ≠ 0) : cornerCarterDiff rc ro M a r z U V Er false 0 1 0 0 1 0 = 0 := by
  have hro : ro = a ^ 2 / rc := by field_simp [hrc]; linarith
  have hM : M = (rc + ro) / 2 := by linarith
  have hV : V = -(r - rc) * Er / U := by field_simp [hU]; linarith
  have hrc2 : rc ^ 2 - a ^ 2 ≠ 0 := by
    intro h; apply hord; exact (mul_eq_zero.mp (by nlinarith : rc * (rc - ro) = 0)).resolve_left hrc
  have hrrc : r * rc - a ^ 2 ≠ 0 := by
    intro h; apply hsub; exact (mul_eq_zero.mp (by nlinarith : rc * (r - ro) = 0)).resolve_left hrc
  rw [hro] at hord hsub
  unfold cornerCarterDiff; simp only [if_false, Bool.false_eq_true]
  rw [hV, hM, hro]; field_simp [hrc, hord, hsub, hrc2, hrrc, hEr, hRr, hRc, hS, hU]; ring

private lemma cornerCarterDiff_false_23 (rc ro M a r z U V Er : ℝ)
    (hrc : rc ≠ 0) (hord : rc - ro ≠ 0) (hsub : r - ro ≠ 0) (hEr : Er ≠ 0)
    (hRr : r ^ 2 + a ^ 2 ≠ 0) (hRc : rc ^ 2 + a ^ 2 ≠ 0) (hS : r ^ 2 + a ^ 2 * z ^ 2 ≠ 0)
    (h2M : 2 * M = rc + ro) (ha2 : a ^ 2 = rc * ro) (hrad : (r - rc) * Er = -(U * V))
    (hU : U ≠ 0) : cornerCarterDiff rc ro M a r z U V Er false 0 1 0 0 0 1 = 0 := by
  have hro : ro = a ^ 2 / rc := by field_simp [hrc]; linarith
  have hM : M = (rc + ro) / 2 := by linarith
  have hV : V = -(r - rc) * Er / U := by field_simp [hU]; linarith
  have hrc2 : rc ^ 2 - a ^ 2 ≠ 0 := by
    intro h; apply hord; exact (mul_eq_zero.mp (by nlinarith : rc * (rc - ro) = 0)).resolve_left hrc
  have hrrc : r * rc - a ^ 2 ≠ 0 := by
    intro h; apply hsub; exact (mul_eq_zero.mp (by nlinarith : rc * (r - ro) = 0)).resolve_left hrc
  rw [hro] at hord hsub
  unfold cornerCarterDiff; simp only [if_false, Bool.false_eq_true]
  rw [hV, hM, hro]; field_simp [hrc, hord, hsub, hrc2, hrrc, hEr, hRr, hRc, hS, hU]; ring

private lemma cornerCarterDiff_false_33 (rc ro M a r z U V Er : ℝ)
    (hrc : rc ≠ 0) (hord : rc - ro ≠ 0) (hsub : r - ro ≠ 0) (hEr : Er ≠ 0)
    (hRr : r ^ 2 + a ^ 2 ≠ 0) (hRc : rc ^ 2 + a ^ 2 ≠ 0) (hS : r ^ 2 + a ^ 2 * z ^ 2 ≠ 0)
    (h2M : 2 * M = rc + ro) (ha2 : a ^ 2 = rc * ro) (hrad : (r - rc) * Er = -(U * V))
    (hU : U ≠ 0) : cornerCarterDiff rc ro M a r z U V Er false 0 0 1 0 0 1 = 0 := by
  have hro : ro = a ^ 2 / rc := by field_simp [hrc]; linarith
  have hM : M = (rc + ro) / 2 := by linarith
  have hV : V = -(r - rc) * Er / U := by field_simp [hU]; linarith
  have hrc2 : rc ^ 2 - a ^ 2 ≠ 0 := by
    intro h; apply hord; exact (mul_eq_zero.mp (by nlinarith : rc * (rc - ro) = 0)).resolve_left hrc
  have hrrc : r * rc - a ^ 2 ≠ 0 := by
    intro h; apply hsub; exact (mul_eq_zero.mp (by nlinarith : rc * (r - ro) = 0)).resolve_left hrc
  rw [hro] at hord hsub
  unfold cornerCarterDiff; simp only [if_false, Bool.false_eq_true]
  rw [hV, hM, hro]; field_simp [hrc, hord, hsub, hrc2, hrrc, hEr, hRr, hRc, hS, hU]; ring

private lemma cornerCarterDiff_true_11 (rc ro M a r z U V Er : ℝ)
    (hrc : rc ≠ 0) (hord : rc - ro ≠ 0) (hsub : r - ro ≠ 0) (hEr : Er ≠ 0)
    (hRr : r ^ 2 + a ^ 2 ≠ 0) (hRc : rc ^ 2 + a ^ 2 ≠ 0) (hS : r ^ 2 + a ^ 2 * z ^ 2 ≠ 0)
    (h2M : 2 * M = rc + ro) (ha2 : a ^ 2 = rc * ro) (hrad : (r - rc) * Er = -(U * V))
    (hV : V ≠ 0) : cornerCarterDiff rc ro M a r z U V Er true 1 0 0 1 0 0 = 0 := by
  have hro : ro = a ^ 2 / rc := by field_simp [hrc]; linarith
  have hM : M = (rc + ro) / 2 := by linarith
  have hU : U = -(r - rc) * Er / V := by field_simp [hV]; linarith
  have hrc2 : rc ^ 2 - a ^ 2 ≠ 0 := by
    intro h; apply hord; exact (mul_eq_zero.mp (by nlinarith : rc * (rc - ro) = 0)).resolve_left hrc
  have hrrc : r * rc - a ^ 2 ≠ 0 := by
    intro h; apply hsub; exact (mul_eq_zero.mp (by nlinarith : rc * (r - ro) = 0)).resolve_left hrc
  rw [hro] at hord hsub
  unfold cornerCarterDiff; simp only [if_true]
  rw [hU, hM, hro]; field_simp [hrc, hord, hsub, hrc2, hrrc, hEr, hRr, hRc, hS, hV]; ring

private lemma cornerCarterDiff_true_12 (rc ro M a r z U V Er : ℝ)
    (hrc : rc ≠ 0) (hord : rc - ro ≠ 0) (hsub : r - ro ≠ 0) (hEr : Er ≠ 0)
    (hRr : r ^ 2 + a ^ 2 ≠ 0) (hRc : rc ^ 2 + a ^ 2 ≠ 0) (hS : r ^ 2 + a ^ 2 * z ^ 2 ≠ 0)
    (h2M : 2 * M = rc + ro) (ha2 : a ^ 2 = rc * ro) (hrad : (r - rc) * Er = -(U * V))
    (hV : V ≠ 0) : cornerCarterDiff rc ro M a r z U V Er true 1 0 0 0 1 0 = 0 := by
  have hro : ro = a ^ 2 / rc := by field_simp [hrc]; linarith
  have hM : M = (rc + ro) / 2 := by linarith
  have hU : U = -(r - rc) * Er / V := by field_simp [hV]; linarith
  have hrc2 : rc ^ 2 - a ^ 2 ≠ 0 := by
    intro h; apply hord; exact (mul_eq_zero.mp (by nlinarith : rc * (rc - ro) = 0)).resolve_left hrc
  have hrrc : r * rc - a ^ 2 ≠ 0 := by
    intro h; apply hsub; exact (mul_eq_zero.mp (by nlinarith : rc * (r - ro) = 0)).resolve_left hrc
  rw [hro] at hord hsub
  unfold cornerCarterDiff; simp only [if_true]
  rw [hU, hM, hro]; field_simp [hrc, hord, hsub, hrc2, hrrc, hEr, hRr, hRc, hS, hV]; ring

private lemma cornerCarterDiff_true_13 (rc ro M a r z U V Er : ℝ)
    (hrc : rc ≠ 0) (hord : rc - ro ≠ 0) (hsub : r - ro ≠ 0) (hEr : Er ≠ 0)
    (hRr : r ^ 2 + a ^ 2 ≠ 0) (hRc : rc ^ 2 + a ^ 2 ≠ 0) (hS : r ^ 2 + a ^ 2 * z ^ 2 ≠ 0)
    (h2M : 2 * M = rc + ro) (ha2 : a ^ 2 = rc * ro) (hrad : (r - rc) * Er = -(U * V))
    (hV : V ≠ 0) : cornerCarterDiff rc ro M a r z U V Er true 1 0 0 0 0 1 = 0 := by
  have hro : ro = a ^ 2 / rc := by field_simp [hrc]; linarith
  have hM : M = (rc + ro) / 2 := by linarith
  have hU : U = -(r - rc) * Er / V := by field_simp [hV]; linarith
  have hrc2 : rc ^ 2 - a ^ 2 ≠ 0 := by
    intro h; apply hord; exact (mul_eq_zero.mp (by nlinarith : rc * (rc - ro) = 0)).resolve_left hrc
  have hrrc : r * rc - a ^ 2 ≠ 0 := by
    intro h; apply hsub; exact (mul_eq_zero.mp (by nlinarith : rc * (r - ro) = 0)).resolve_left hrc
  rw [hro] at hord hsub
  unfold cornerCarterDiff; simp only [if_true]
  rw [hU, hM, hro]; field_simp [hrc, hord, hsub, hrc2, hrrc, hEr, hRr, hRc, hS, hV]; ring

private lemma cornerCarterDiff_true_22 (rc ro M a r z U V Er : ℝ)
    (hrc : rc ≠ 0) (hord : rc - ro ≠ 0) (hsub : r - ro ≠ 0) (hEr : Er ≠ 0)
    (hRr : r ^ 2 + a ^ 2 ≠ 0) (hRc : rc ^ 2 + a ^ 2 ≠ 0) (hS : r ^ 2 + a ^ 2 * z ^ 2 ≠ 0)
    (h2M : 2 * M = rc + ro) (ha2 : a ^ 2 = rc * ro) (hrad : (r - rc) * Er = -(U * V))
    (hV : V ≠ 0) : cornerCarterDiff rc ro M a r z U V Er true 0 1 0 0 1 0 = 0 := by
  have hro : ro = a ^ 2 / rc := by field_simp [hrc]; linarith
  have hM : M = (rc + ro) / 2 := by linarith
  have hU : U = -(r - rc) * Er / V := by field_simp [hV]; linarith
  have hrc2 : rc ^ 2 - a ^ 2 ≠ 0 := by
    intro h; apply hord; exact (mul_eq_zero.mp (by nlinarith : rc * (rc - ro) = 0)).resolve_left hrc
  have hrrc : r * rc - a ^ 2 ≠ 0 := by
    intro h; apply hsub; exact (mul_eq_zero.mp (by nlinarith : rc * (r - ro) = 0)).resolve_left hrc
  rw [hro] at hord hsub
  unfold cornerCarterDiff; simp only [if_true]
  rw [hU, hM, hro]; field_simp [hrc, hord, hsub, hrc2, hrrc, hEr, hRr, hRc, hS, hV]; ring

private lemma cornerCarterDiff_true_23 (rc ro M a r z U V Er : ℝ)
    (hrc : rc ≠ 0) (hord : rc - ro ≠ 0) (hsub : r - ro ≠ 0) (hEr : Er ≠ 0)
    (hRr : r ^ 2 + a ^ 2 ≠ 0) (hRc : rc ^ 2 + a ^ 2 ≠ 0) (hS : r ^ 2 + a ^ 2 * z ^ 2 ≠ 0)
    (h2M : 2 * M = rc + ro) (ha2 : a ^ 2 = rc * ro) (hrad : (r - rc) * Er = -(U * V))
    (hV : V ≠ 0) : cornerCarterDiff rc ro M a r z U V Er true 0 1 0 0 0 1 = 0 := by
  have hro : ro = a ^ 2 / rc := by field_simp [hrc]; linarith
  have hM : M = (rc + ro) / 2 := by linarith
  have hU : U = -(r - rc) * Er / V := by field_simp [hV]; linarith
  have hrc2 : rc ^ 2 - a ^ 2 ≠ 0 := by
    intro h; apply hord; exact (mul_eq_zero.mp (by nlinarith : rc * (rc - ro) = 0)).resolve_left hrc
  have hrrc : r * rc - a ^ 2 ≠ 0 := by
    intro h; apply hsub; exact (mul_eq_zero.mp (by nlinarith : rc * (r - ro) = 0)).resolve_left hrc
  rw [hro] at hord hsub
  unfold cornerCarterDiff; simp only [if_true]
  rw [hU, hM, hro]; field_simp [hrc, hord, hsub, hrc2, hrrc, hEr, hRr, hRc, hS, hV]; ring

private lemma cornerCarterDiff_true_33 (rc ro M a r z U V Er : ℝ)
    (hrc : rc ≠ 0) (hord : rc - ro ≠ 0) (hsub : r - ro ≠ 0) (hEr : Er ≠ 0)
    (hRr : r ^ 2 + a ^ 2 ≠ 0) (hRc : rc ^ 2 + a ^ 2 ≠ 0) (hS : r ^ 2 + a ^ 2 * z ^ 2 ≠ 0)
    (h2M : 2 * M = rc + ro) (ha2 : a ^ 2 = rc * ro) (hrad : (r - rc) * Er = -(U * V))
    (hV : V ≠ 0) : cornerCarterDiff rc ro M a r z U V Er true 0 0 1 0 0 1 = 0 := by
  have hro : ro = a ^ 2 / rc := by field_simp [hrc]; linarith
  have hM : M = (rc + ro) / 2 := by linarith
  have hU : U = -(r - rc) * Er / V := by field_simp [hV]; linarith
  have hrc2 : rc ^ 2 - a ^ 2 ≠ 0 := by
    intro h; apply hord; exact (mul_eq_zero.mp (by nlinarith : rc * (rc - ro) = 0)).resolve_left hrc
  have hrrc : r * rc - a ^ 2 ≠ 0 := by
    intro h; apply hsub; exact (mul_eq_zero.mp (by nlinarith : rc * (r - ro) = 0)).resolve_left hrc
  rw [hro] at hord hsub
  unfold cornerCarterDiff; simp only [if_true]
  rw [hU, hM, hro]; field_simp [hrc, hord, hsub, hrc2, hrrc, hEr, hRr, hRc, hS, hV]; ring

private lemma corner_carter_alg_identity (rc ro M a r z U V Er : ℝ) (incoming : Bool)
    (hrc : rc ≠ 0) (hord : rc - ro ≠ 0) (hsub : r - ro ≠ 0) (hEr : Er ≠ 0)
    (hRr : r ^ 2 + a ^ 2 ≠ 0) (hRc : rc ^ 2 + a ^ 2 ≠ 0) (hS : r ^ 2 + a ^ 2 * z ^ 2 ≠ 0)
    (h2M : 2 * M = rc + ro) (ha2 : a ^ 2 = rc * ro) (hrad : (r - rc) * Er = -(U * V))
    (hec : (if incoming then V else U) ≠ 0)
    (dU1 dV1 ax1 dU2 dV2 ax2 : ℝ) :
    let s : ℝ := if incoming then 1 else -1
    let Rr := r ^ 2 + a ^ 2
    let Rc := rc ^ 2 + a ^ 2
    let kap := (rc - ro) / (2 * Rc)
    let om := a / Rc
    let q := 1 - z ^ 2
    let S := r ^ 2 + a ^ 2 * z ^ 2
    let D := r ^ 2 - 2 * M * r + a ^ 2
    let b1 := -om * (r + rc)
    let L := 1 - a * om * q
    let W1 := (a * (r - ro) * L - Rr * b1) / S
    let J2 := q / S * (b1 ^ 2 - a * b1 * (r - ro) * (S + Rr * L) / Rr ^ 2)
    let c0 := S * (r - ro) / (2 * kap ^ 2 * Rr ^ 2 * Er)
    let aa := J2 / (4 * kap ^ 2 * Er ^ 2)
    let cc := W1 / (2 * kap * Er)
    let HH := 2 * M * r / S
    let e1 := V * dU1 - U * dV1
    let e2 := V * dU2 - U * dV2
    let dr1 := -(r - ro) * (V * dU1 + U * dV1) / (2 * kap * Rr * Er)
    let dr2 := -(r - ro) * (V * dU2 + U * dV2) / (2 * kap * Rr * Er)
    let dt1 := s * (if incoming then dV1 else dU1) / (kap * (if incoming then V else U))
    let dt2 := s * (if incoming then dV2 else dU2) / (kap * (if incoming then V else U))
    let dph1 := om * dt1 + s * b1 / (r - ro) * dr1
    let dph2 := om * dt2 + s * b1 / (r - ro) * dr2
    let th0_1 := dt1 - a * (ax1 + dph1 * q)
    let th0_2 := dt2 - a * (ax2 + dph2 * q)
    let th1_1 := -(D / (2 * S)) * th0_1 + s * dr1
    let th1_2 := -(D / (2 * S)) * th0_2 + s * dr2
    S * (-c0 * (dU1 * dV2 + dV1 * dU2) + aa * e1 * e2 + cc * (e1 * ax2 + ax1 * e2) +
          a ^ 2 * (1 + HH) * ax1 * ax2) -
      S * (th0_1 * th1_2 + th1_1 * th0_2) =
    a ^ 2 * (Rr + S) * ax1 * ax2 - (b1 * Rr / (2 * kap * Er)) * (e1 * ax2 + ax1 * e2) +
      (b1 ^ 2 * q / (4 * kap ^ 2 * Er ^ 2)) * e1 * e2 := by
  suffices h : cornerCarterDiff rc ro M a r z U V Er incoming dU1 dV1 ax1 dU2 dV2 ax2 = 0 from
    sub_eq_zero.mp h
  rw [cornerCarterDiff_bil]
  cases incoming
  · simp only [if_false, Bool.false_eq_true] at hec
    rw [cornerCarterDiff_false_11 rc ro M a r z U V Er hrc hord hsub hEr hRr hRc hS h2M ha2 hrad hec,
        cornerCarterDiff_false_12 rc ro M a r z U V Er hrc hord hsub hEr hRr hRc hS h2M ha2 hrad hec,
        cornerCarterDiff_false_13 rc ro M a r z U V Er hrc hord hsub hEr hRr hRc hS h2M ha2 hrad hec,
        cornerCarterDiff_false_22 rc ro M a r z U V Er hrc hord hsub hEr hRr hRc hS h2M ha2 hrad hec,
        cornerCarterDiff_false_23 rc ro M a r z U V Er hrc hord hsub hEr hRr hRc hS h2M ha2 hrad hec,
        cornerCarterDiff_false_33 rc ro M a r z U V Er hrc hord hsub hEr hRr hRc hS h2M ha2 hrad hec]
    ring
  · simp only [if_true] at hec
    rw [cornerCarterDiff_true_11 rc ro M a r z U V Er hrc hord hsub hEr hRr hRc hS h2M ha2 hrad hec,
        cornerCarterDiff_true_12 rc ro M a r z U V Er hrc hord hsub hEr hRr hRc hS h2M ha2 hrad hec,
        cornerCarterDiff_true_13 rc ro M a r z U V Er hrc hord hsub hEr hRr hRc hS h2M ha2 hrad hec,
        cornerCarterDiff_true_22 rc ro M a r z U V Er hrc hord hsub hEr hRr hRc hS h2M ha2 hrad hec,
        cornerCarterDiff_true_23 rc ro M a r z U V Er hrc hord hsub hEr hRr hRc hS h2M ha2 hrad hec,
        cornerCarterDiff_true_33 rc ro M a r z U V Er hrc hord hsub hEr hRr hRc hS h2M ha2 hrad hec]
    ring

/-- **Exact Outer Corner-to-EF Compatibility of Stationary Killing Field, Axial Killing Field, & Carter Tensor:**
Under `C2KerrOuterBifurcation.efPoint` / `efTangent` (both `incoming = true` and `incoming = false`,
across the whole sphere including both poles), `pieceStationaryFiber`, `pieceAxialFiber`, and
`outerCornerCarterFiber` map identically to the EF Killing vectors and `carterFiberTensor`. -/
theorem outerCorner_invariants_ef_return (P : C2KerrCornerAttachment.Parameters)
    (incoming : Bool) (x : Space) (hx : x ∈ C2KerrOuterBifurcation.efOverlap P incoming)
    (u v : Fiber x) :
    C2KerrOuterBifurcation.efTangent P incoming x
      (angles (-C2KerrOuterBifurcation.kappa P * x.1 0) (C2KerrOuterBifurcation.kappa P * x.1 1),
       (-C2KerrOuterBifurcation.omega P) • axialVector x.2) = (angles 1 0, 0) ∧
    C2KerrOuterBifurcation.efTangent P incoming x (0, axialVector x.2) =
      (0, axialVector (C2KerrOuterBifurcation.efPoint P incoming x).2) ∧
    carterFiberTensor (C2KerrOuterBifurcation.esign incoming) P.M P.a
      (C2KerrOuterBifurcation.efPoint P incoming x)
      (C2KerrOuterBifurcation.efTangent P incoming x u)
      (C2KerrOuterBifurcation.efTangent P incoming x v) =
      outerCornerCarterFiber P x u v := by
  have hk_ne : C2KerrOuterBifurcation.kappa P ≠ 0 := ne_of_gt (C2KerrOuterBifurcation.kappa_positive P)
  have hE_ne : C2KerrOuterBifurcation.E P (C2KerrOuterBifurcation.rr P x) ≠ 0 :=
    ne_of_gt (C2KerrOuterBifurcation.E_positive P _)
  have hR_ne : C2KerrOuterBifurcation.R P (C2KerrOuterBifurcation.rr P x) ≠ 0 :=
    ne_of_gt (C2KerrOuterBifurcation.R_positive P _)
  have hrad := C2KerrOuterBifurcation.radial_relation P x hx.1
  have hr_gt := (C2KerrOuterBifurcation.radius_collar P _ hx.1).2.1
  have hS_ne : C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.rr P x) x.2 ≠ 0 :=
    ne_of_gt (C2KerrOuterBifurcation.Sigma_positive P _ (C2KerrOuterBifurcation.rr_positive P x hx.1) x.2)
  have hsub_ne : C2KerrOuterBifurcation.rr P x - C2KerrOuterBifurcation.inner P ≠ 0 :=
    ne_of_gt (sub_pos.mpr hr_gt)
  have hord_ne : C2KerrOuterBifurcation.outer P - C2KerrOuterBifurcation.inner P ≠ 0 :=
    ne_of_gt (sub_pos.mpr (C2KerrOuterBifurcation.radii_order P))
  have hrc_ne : C2KerrOuterBifurcation.outer P ≠ 0 := ne_of_gt (C2KerrOuterBifurcation.radii_positive P).2
  have hRc_ne : C2KerrOuterBifurcation.R P (C2KerrOuterBifurcation.outer P) ≠ 0 :=
    ne_of_gt (C2KerrOuterBifurcation.R_positive P _)
  have hsum := root_sum P.M P.a
  have hprod := root_product P.M P.a P.hsub
  have hec_ne : C2KerrOuterBifurcation.ecoord incoming x.1 ≠ 0 := hx.2
  refine ⟨?_, ?_, ?_⟩
  · have hdr0 : C2KerrOuterBifurcation.dr P x.1
        (angles (-C2KerrOuterBifurcation.kappa P * x.1 0) (C2KerrOuterBifurcation.kappa P * x.1 1)) = 0 := by
      unfold C2KerrOuterBifurcation.dr
      simp only [angles, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hdt1 : C2KerrOuterBifurcation.dt P incoming x.1
        (angles (-C2KerrOuterBifurcation.kappa P * x.1 0) (C2KerrOuterBifurcation.kappa P * x.1 1)) = 1 := by
      unfold C2KerrOuterBifurcation.ecoord at hec_ne
      unfold C2KerrOuterBifurcation.dt C2KerrOuterBifurcation.esign C2KerrOuterBifurcation.ecoord
      cases incoming <;> simp only [angles, Matrix.cons_val_zero, Matrix.cons_val_one, if_true, if_false,
        Bool.false_eq_true] at hec_ne ⊢ <;> field_simp [hk_ne, hec_ne]
    have hdph : C2KerrOuterBifurcation.dphase P incoming x.1
        (angles (-C2KerrOuterBifurcation.kappa P * x.1 0) (C2KerrOuterBifurcation.kappa P * x.1 1)) =
        C2KerrOuterBifurcation.omega P := by
      unfold C2KerrOuterBifurcation.dphase; rw [hdt1, hdr0]; ring
    unfold C2KerrOuterBifurcation.efTangent
    apply Prod.ext
    · dsimp only; rw [hdt1, hdr0]
    · dsimp only; rw [hdph, neg_smul, neg_add_cancel]; exact tangentRotate_zero _ x.2
  · have hdr0 : C2KerrOuterBifurcation.dr P x.1 0 = 0 := by unfold C2KerrOuterBifurcation.dr; simp
    have hdt0 : C2KerrOuterBifurcation.dt P incoming x.1 0 = 0 := by
      unfold C2KerrOuterBifurcation.dt C2KerrOuterBifurcation.ecoord; cases incoming <;> simp
    have hdph0 : C2KerrOuterBifurcation.dphase P incoming x.1 0 = 0 := by
      unfold C2KerrOuterBifurcation.dphase; rw [hdt0, hdr0]; ring
    unfold C2KerrOuterBifurcation.efTangent
    apply Prod.ext
    · dsimp only; rw [hdt0, hdr0]; ext i; fin_cases i <;> simp [angles]
    · dsimp only; rw [hdph0, zero_smul, add_zero]; exact tangentRotate_axialVector _ x.2
  · have hg := C2KerrOuterBifurcation.efPoint_metric_return P incoming x hx u v
    unfold carterFiberTensor outerCornerCarterFiber
    rw [hg]
    have hSig_eq : rhoSq P.a (C2KerrOuterBifurcation.efPoint P incoming x) =
        C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.rr P x) x.2 := rfl
    have hr_eq : (C2KerrOuterBifurcation.efPoint P incoming x).1 1 = C2KerrOuterBifurcation.rr P x := rfl
    rw [hSig_eq, hr_eq]
    have hax : ∀ w : Fiber x,
        axial (C2KerrOuterBifurcation.efPoint P incoming x).2
          (C2KerrOuterBifurcation.efTangent P incoming x w).2 =
        axial x.2 w.2 + C2KerrOuterBifurcation.dphase P incoming x.1 w.1 * q x.2 := by
      intro w
      change axial (sphereRotate _ x.2) (tangentRotate _ x.2 (w.2 + _ • axialVector x.2)) = _
      rw [tangentRotate_axial, map_add, map_smul, axial_axialVector, smul_eq_mul]
    simp only [kerrTheta1Fiber, kerrTheta0Fiber]
    rw [hSig_eq, hr_eq, hax u, hax v]
    have hsplit :
        (C2KerrOuterBifurcation.rr P x) ^ 2 * C2KerrOuterBifurcation.metric P x u v -
          (-(P.a ^ 2 * ((x.2 : E3) 2) ^ 2) * C2KerrOuterBifurcation.metric P x u v +
            (C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.rr P x) x.2) ^ 2 *
              C2GlobalSphere.round x.2 u.2 v.2) =
        C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.rr P x) x.2 *
          (C2KerrOuterBifurcation.metric P x u v -
            C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.rr P x) x.2 *
              C2GlobalSphere.round x.2 u.2 v.2) := by
      unfold C2KerrOuterBifurcation.Sigma; ring
    have halg := corner_carter_alg_identity (C2KerrOuterBifurcation.outer P) (C2KerrOuterBifurcation.inner P)
      P.M P.a (C2KerrOuterBifurcation.rr P x) ((x.2 : E3) 2) (x.1 0) (x.1 1)
      (C2KerrOuterBifurcation.E P (C2KerrOuterBifurcation.rr P x)) incoming
      hrc_ne hord_ne hsub_ne hE_ne hR_ne hRc_ne hS_ne
      (by unfold C2KerrOuterBifurcation.outer C2KerrOuterBifurcation.inner; linarith)
      hprod.symm hrad (by unfold C2KerrOuterBifurcation.ecoord at hec_ne; exact hec_ne)
      (u.1 0) (u.1 1) (axial x.2 u.2) (v.1 0) (v.1 1) (axial x.2 v.2)
    have hq_eq := q_eq x.2
    have hmetric_sub :
        C2KerrOuterBifurcation.metric P x u v -
          C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.rr P x) x.2 *
            C2GlobalSphere.round x.2 u.2 v.2 =
        -C2KerrOuterBifurcation.c0 P (C2KerrOuterBifurcation.rr P x) x.2 * (u.1 0 * v.1 1 + u.1 1 * v.1 0) +
        C2KerrOuterBifurcation.aa P (C2KerrOuterBifurcation.rr P x) x.2 *
          C2KerrOuterBifurcation.eta x u * C2KerrOuterBifurcation.eta x v +
        C2KerrOuterBifurcation.cc P (C2KerrOuterBifurcation.rr P x) x.2 *
          (C2KerrOuterBifurcation.eta x u * axial x.2 v.2 + axial x.2 u.2 * C2KerrOuterBifurcation.eta x v) +
        P.a ^ 2 * (1 + C2KerrOuterBifurcation.HH P (C2KerrOuterBifurcation.rr P x) x.2) *
          axial x.2 u.2 * axial x.2 v.2 := by
      unfold C2KerrOuterBifurcation.metric; ring
    have hdiff_eq :
        C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.rr P x) x.2 *
          (C2KerrOuterBifurcation.metric P x u v -
            C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.rr P x) x.2 *
              C2GlobalSphere.round x.2 u.2 v.2) -
        C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.rr P x) x.2 *
          (((C2KerrOuterBifurcation.efTangent P incoming x u).1 0 -
              P.a * (axial x.2 u.2 + C2KerrOuterBifurcation.dphase P incoming x.1 u.1 * q x.2)) *
            (-(Delta P.M P.a (C2KerrOuterBifurcation.rr P x) /
                (2 * C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.rr P x) x.2)) *
              ((C2KerrOuterBifurcation.efTangent P incoming x v).1 0 -
                P.a * (axial x.2 v.2 + C2KerrOuterBifurcation.dphase P incoming x.1 v.1 * q x.2)) +
              C2KerrOuterBifurcation.esign incoming * (C2KerrOuterBifurcation.efTangent P incoming x v).1 1) +
           (-(Delta P.M P.a (C2KerrOuterBifurcation.rr P x) /
                (2 * C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.rr P x) x.2)) *
              ((C2KerrOuterBifurcation.efTangent P incoming x u).1 0 -
                P.a * (axial x.2 u.2 + C2KerrOuterBifurcation.dphase P incoming x.1 u.1 * q x.2)) +
              C2KerrOuterBifurcation.esign incoming * (C2KerrOuterBifurcation.efTangent P incoming x u).1 1) *
            ((C2KerrOuterBifurcation.efTangent P incoming x v).1 0 -
              P.a * (axial x.2 v.2 + C2KerrOuterBifurcation.dphase P incoming x.1 v.1 * q x.2))) =
        P.a ^ 2 * (C2KerrOuterBifurcation.R P (C2KerrOuterBifurcation.rr P x) +
            C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.rr P x) x.2) *
            axial x.2 u.2 * axial x.2 v.2 -
          (C2KerrOuterBifurcation.b1 P (C2KerrOuterBifurcation.rr P x) *
            C2KerrOuterBifurcation.R P (C2KerrOuterBifurcation.rr P x) /
            (2 * C2KerrOuterBifurcation.kappa P *
              C2KerrOuterBifurcation.E P (C2KerrOuterBifurcation.rr P x))) *
            (C2KerrOuterBifurcation.eta x u * axial x.2 v.2 +
              axial x.2 u.2 * C2KerrOuterBifurcation.eta x v) +
          ((C2KerrOuterBifurcation.b1 P (C2KerrOuterBifurcation.rr P x)) ^ 2 * q x.2 /
            (4 * (C2KerrOuterBifurcation.kappa P) ^ 2 *
              (C2KerrOuterBifurcation.E P (C2KerrOuterBifurcation.rr P x)) ^ 2)) *
            C2KerrOuterBifurcation.eta x u * C2KerrOuterBifurcation.eta x v := by
      rw [hmetric_sub]
      simpa only [C2KerrOuterBifurcation.efTangent, angles, Matrix.cons_val_zero, Matrix.cons_val_one,
        C2KerrOuterBifurcation.dphase, C2KerrOuterBifurcation.dt, C2KerrOuterBifurcation.dr,
        C2KerrOuterBifurcation.esign, C2KerrOuterBifurcation.ecoord,
        C2KerrOuterBifurcation.c0, C2KerrOuterBifurcation.aa, C2KerrOuterBifurcation.cc,
        C2KerrOuterBifurcation.J2, C2KerrOuterBifurcation.W1, C2KerrOuterBifurcation.L,
        C2KerrOuterBifurcation.HH, C2KerrOuterBifurcation.b1, C2KerrOuterBifurcation.eta,
        C2KerrOuterBifurcation.R, C2KerrOuterBifurcation.Sigma, C2KerrOuterBifurcation.kappa,
        C2KerrOuterBifurcation.omega, C2KerrOuterBifurcation.efRadius, C2KerrOuterBifurcation.rr,
        C2KerrOuterBifurcation.sCoord, C2KerrOuterBifurcation.productS, Delta, hq_eq] using halg
    have hth1 : ∀ w : Fiber x,
        C2KerrOuterBifurcation.esign incoming * (C2KerrOuterBifurcation.efTangent P incoming x w).1 1 -
          Delta P.M P.a (C2KerrOuterBifurcation.rr P x) /
            (2 * C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.rr P x) x.2) *
          ((C2KerrOuterBifurcation.efTangent P incoming x w).1 0 -
            P.a * (axial x.2 w.2 + C2KerrOuterBifurcation.dphase P incoming x.1 w.1 * q x.2)) =
        -(Delta P.M P.a (C2KerrOuterBifurcation.rr P x) /
            (2 * C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.rr P x) x.2)) *
          ((C2KerrOuterBifurcation.efTangent P incoming x w).1 0 -
            P.a * (axial x.2 w.2 + C2KerrOuterBifurcation.dphase P incoming x.1 w.1 * q x.2)) +
          C2KerrOuterBifurcation.esign incoming * (C2KerrOuterBifurcation.efTangent P incoming x w).1 1 :=
      fun _ => by ring
    rw [hth1 u, hth1 v]
    linarith [hsplit, hdiff_eq]

/-- **Exact Inner Corner-to-EF Compatibility of Stationary Killing Field, Axial Killing Field, & Carter Tensor:**
Exact counterpart of `outerCorner_invariants_ef_return` on the inner bifurcation collar `r = r_-`. -/
theorem innerCorner_invariants_ef_return (P : C2KerrCornerAttachment.Parameters)
    (incoming : Bool) (x : Space) (hx : x ∈ C2KerrInnerBifurcation.efOverlap P incoming)
    (u v : Fiber x) :
    C2KerrInnerBifurcation.efTangent P incoming x
      (angles (-C2KerrInnerBifurcation.kappa P * x.1 0) (C2KerrInnerBifurcation.kappa P * x.1 1),
       (-C2KerrInnerBifurcation.omega P) • axialVector x.2) = (angles 1 0, 0) ∧
    C2KerrInnerBifurcation.efTangent P incoming x (0, axialVector x.2) =
      (0, axialVector (C2KerrInnerBifurcation.efPoint P incoming x).2) ∧
    carterFiberTensor (C2KerrInnerBifurcation.esign incoming) P.M P.a
      (C2KerrInnerBifurcation.efPoint P incoming x)
      (C2KerrInnerBifurcation.efTangent P incoming x u)
      (C2KerrInnerBifurcation.efTangent P incoming x v) =
      innerCornerCarterFiber P x u v := by
  have hk_ne : C2KerrInnerBifurcation.kappa P ≠ 0 := C2KerrInnerBifurcation.kappa_ne_zero P
  have hE_ne : C2KerrInnerBifurcation.E P (C2KerrInnerBifurcation.rr P x) ≠ 0 :=
    ne_of_gt (C2KerrInnerBifurcation.E_positive P _)
  have hR_ne : C2KerrInnerBifurcation.R P (C2KerrInnerBifurcation.rr P x) ≠ 0 :=
    ne_of_gt (C2KerrInnerBifurcation.R_positive P _)
  have hrad := C2KerrInnerBifurcation.radial_relation P x hx.1
  have hr_lt := (C2KerrInnerBifurcation.radius_collar P _ hx.1).2.1
  have hS_ne : C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.rr P x) x.2 ≠ 0 :=
    ne_of_gt (C2KerrInnerBifurcation.Sigma_positive P _ (C2KerrInnerBifurcation.rr_positive P x hx.1) x.2)
  have hsub_ne : C2KerrInnerBifurcation.rr P x - C2KerrInnerBifurcation.opposite P ≠ 0 :=
    ne_of_lt (sub_neg.mpr hr_lt)
  have hord_ne : C2KerrInnerBifurcation.center P - C2KerrInnerBifurcation.opposite P ≠ 0 :=
    ne_of_lt (sub_neg.mpr (C2KerrInnerBifurcation.radii_order P))
  have hrc_ne : C2KerrInnerBifurcation.center P ≠ 0 := ne_of_gt (C2KerrInnerBifurcation.radii_positive P).2
  have hRc_ne : C2KerrInnerBifurcation.R P (C2KerrInnerBifurcation.center P) ≠ 0 :=
    ne_of_gt (C2KerrInnerBifurcation.R_positive P _)
  have hsum := root_sum P.M P.a
  have hprod := root_product P.M P.a P.hsub
  have hec_ne : C2KerrInnerBifurcation.ecoord incoming x.1 ≠ 0 := hx.2
  refine ⟨?_, ?_, ?_⟩
  · have hdr0 : C2KerrInnerBifurcation.dr P x.1
        (angles (-C2KerrInnerBifurcation.kappa P * x.1 0) (C2KerrInnerBifurcation.kappa P * x.1 1)) = 0 := by
      unfold C2KerrInnerBifurcation.dr
      simp only [angles, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hdt1 : C2KerrInnerBifurcation.dt P incoming x.1
        (angles (-C2KerrInnerBifurcation.kappa P * x.1 0) (C2KerrInnerBifurcation.kappa P * x.1 1)) = 1 := by
      unfold C2KerrInnerBifurcation.ecoord at hec_ne
      unfold C2KerrInnerBifurcation.dt C2KerrInnerBifurcation.esign C2KerrInnerBifurcation.ecoord
      cases incoming <;> simp only [angles, Matrix.cons_val_zero, Matrix.cons_val_one, if_true, if_false,
        Bool.false_eq_true] at hec_ne ⊢ <;> field_simp [hk_ne, hec_ne]
    have hdph : C2KerrInnerBifurcation.dphase P incoming x.1
        (angles (-C2KerrInnerBifurcation.kappa P * x.1 0) (C2KerrInnerBifurcation.kappa P * x.1 1)) =
        C2KerrInnerBifurcation.omega P := by
      unfold C2KerrInnerBifurcation.dphase; rw [hdt1, hdr0]; ring
    unfold C2KerrInnerBifurcation.efTangent
    apply Prod.ext
    · dsimp only; rw [hdt1, hdr0]
    · dsimp only; rw [hdph, neg_smul, neg_add_cancel]; exact tangentRotate_zero _ x.2
  · have hdr0 : C2KerrInnerBifurcation.dr P x.1 0 = 0 := by unfold C2KerrInnerBifurcation.dr; simp
    have hdt0 : C2KerrInnerBifurcation.dt P incoming x.1 0 = 0 := by
      unfold C2KerrInnerBifurcation.dt C2KerrInnerBifurcation.ecoord; cases incoming <;> simp
    have hdph0 : C2KerrInnerBifurcation.dphase P incoming x.1 0 = 0 := by
      unfold C2KerrInnerBifurcation.dphase; rw [hdt0, hdr0]; ring
    unfold C2KerrInnerBifurcation.efTangent
    apply Prod.ext
    · dsimp only; rw [hdt0, hdr0]; ext i; fin_cases i <;> simp [angles]
    · dsimp only; rw [hdph0, zero_smul, add_zero]; exact tangentRotate_axialVector _ x.2
  · have hg := C2KerrInnerBifurcation.efPoint_metric_return P incoming x hx u v
    unfold carterFiberTensor innerCornerCarterFiber
    rw [hg]
    have hSig_eq : rhoSq P.a (C2KerrInnerBifurcation.efPoint P incoming x) =
        C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.rr P x) x.2 := rfl
    have hr_eq : (C2KerrInnerBifurcation.efPoint P incoming x).1 1 = C2KerrInnerBifurcation.rr P x := rfl
    rw [hSig_eq, hr_eq]
    have hax : ∀ w : Fiber x,
        axial (C2KerrInnerBifurcation.efPoint P incoming x).2
          (C2KerrInnerBifurcation.efTangent P incoming x w).2 =
        axial x.2 w.2 + C2KerrInnerBifurcation.dphase P incoming x.1 w.1 * q x.2 := by
      intro w
      change axial (sphereRotate _ x.2) (tangentRotate _ x.2 (w.2 + _ • axialVector x.2)) = _
      rw [tangentRotate_axial, map_add, map_smul, axial_axialVector, smul_eq_mul]
    simp only [kerrTheta1Fiber, kerrTheta0Fiber]
    rw [hSig_eq, hr_eq, hax u, hax v]
    have hsplit :
        (C2KerrInnerBifurcation.rr P x) ^ 2 * C2KerrInnerBifurcation.metric P x u v -
          (-(P.a ^ 2 * ((x.2 : E3) 2) ^ 2) * C2KerrInnerBifurcation.metric P x u v +
            (C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.rr P x) x.2) ^ 2 *
              C2GlobalSphere.round x.2 u.2 v.2) =
        C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.rr P x) x.2 *
          (C2KerrInnerBifurcation.metric P x u v -
            C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.rr P x) x.2 *
              C2GlobalSphere.round x.2 u.2 v.2) := by
      unfold C2KerrInnerBifurcation.Sigma; ring
    have halg := corner_carter_alg_identity (C2KerrInnerBifurcation.center P) (C2KerrInnerBifurcation.opposite P)
      P.M P.a (C2KerrInnerBifurcation.rr P x) ((x.2 : E3) 2) (x.1 0) (x.1 1)
      (C2KerrInnerBifurcation.E P (C2KerrInnerBifurcation.rr P x)) incoming
      hrc_ne hord_ne hsub_ne hE_ne hR_ne hRc_ne hS_ne
      (by unfold C2KerrInnerBifurcation.center C2KerrInnerBifurcation.opposite; linarith)
      (by unfold C2KerrInnerBifurcation.center C2KerrInnerBifurcation.opposite; linarith)
      hrad (by unfold C2KerrInnerBifurcation.ecoord at hec_ne; exact hec_ne)
      (u.1 0) (u.1 1) (axial x.2 u.2) (v.1 0) (v.1 1) (axial x.2 v.2)
    have hq_eq := q_eq x.2
    have hmetric_sub :
        C2KerrInnerBifurcation.metric P x u v -
          C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.rr P x) x.2 *
            C2GlobalSphere.round x.2 u.2 v.2 =
        -C2KerrInnerBifurcation.c0 P (C2KerrInnerBifurcation.rr P x) x.2 * (u.1 0 * v.1 1 + u.1 1 * v.1 0) +
        C2KerrInnerBifurcation.aa P (C2KerrInnerBifurcation.rr P x) x.2 *
          C2KerrInnerBifurcation.eta x u * C2KerrInnerBifurcation.eta x v +
        C2KerrInnerBifurcation.cc P (C2KerrInnerBifurcation.rr P x) x.2 *
          (C2KerrInnerBifurcation.eta x u * axial x.2 v.2 + axial x.2 u.2 * C2KerrInnerBifurcation.eta x v) +
        P.a ^ 2 * (1 + C2KerrInnerBifurcation.HH P (C2KerrInnerBifurcation.rr P x) x.2) *
          axial x.2 u.2 * axial x.2 v.2 := by
      unfold C2KerrInnerBifurcation.metric; ring
    have hdiff_eq :
        C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.rr P x) x.2 *
          (C2KerrInnerBifurcation.metric P x u v -
            C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.rr P x) x.2 *
              C2GlobalSphere.round x.2 u.2 v.2) -
        C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.rr P x) x.2 *
          (((C2KerrInnerBifurcation.efTangent P incoming x u).1 0 -
              P.a * (axial x.2 u.2 + C2KerrInnerBifurcation.dphase P incoming x.1 u.1 * q x.2)) *
            (-(Delta P.M P.a (C2KerrInnerBifurcation.rr P x) /
                (2 * C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.rr P x) x.2)) *
              ((C2KerrInnerBifurcation.efTangent P incoming x v).1 0 -
                P.a * (axial x.2 v.2 + C2KerrInnerBifurcation.dphase P incoming x.1 v.1 * q x.2)) +
              C2KerrInnerBifurcation.esign incoming * (C2KerrInnerBifurcation.efTangent P incoming x v).1 1) +
           (-(Delta P.M P.a (C2KerrInnerBifurcation.rr P x) /
                (2 * C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.rr P x) x.2)) *
              ((C2KerrInnerBifurcation.efTangent P incoming x u).1 0 -
                P.a * (axial x.2 u.2 + C2KerrInnerBifurcation.dphase P incoming x.1 u.1 * q x.2)) +
              C2KerrInnerBifurcation.esign incoming * (C2KerrInnerBifurcation.efTangent P incoming x u).1 1) *
            ((C2KerrInnerBifurcation.efTangent P incoming x v).1 0 -
              P.a * (axial x.2 v.2 + C2KerrInnerBifurcation.dphase P incoming x.1 v.1 * q x.2))) =
        P.a ^ 2 * (C2KerrInnerBifurcation.R P (C2KerrInnerBifurcation.rr P x) +
            C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.rr P x) x.2) *
            axial x.2 u.2 * axial x.2 v.2 -
          (C2KerrInnerBifurcation.b1 P (C2KerrInnerBifurcation.rr P x) *
            C2KerrInnerBifurcation.R P (C2KerrInnerBifurcation.rr P x) /
            (2 * C2KerrInnerBifurcation.kappa P *
              C2KerrInnerBifurcation.E P (C2KerrInnerBifurcation.rr P x))) *
            (C2KerrInnerBifurcation.eta x u * axial x.2 v.2 +
              axial x.2 u.2 * C2KerrInnerBifurcation.eta x v) +
          ((C2KerrInnerBifurcation.b1 P (C2KerrInnerBifurcation.rr P x)) ^ 2 * q x.2 /
            (4 * (C2KerrInnerBifurcation.kappa P) ^ 2 *
              (C2KerrInnerBifurcation.E P (C2KerrInnerBifurcation.rr P x)) ^ 2)) *
            C2KerrInnerBifurcation.eta x u * C2KerrInnerBifurcation.eta x v := by
      rw [hmetric_sub]
      simpa only [C2KerrInnerBifurcation.efTangent, angles, Matrix.cons_val_zero, Matrix.cons_val_one,
        C2KerrInnerBifurcation.dphase, C2KerrInnerBifurcation.dt, C2KerrInnerBifurcation.dr,
        C2KerrInnerBifurcation.esign, C2KerrInnerBifurcation.ecoord,
        C2KerrInnerBifurcation.c0, C2KerrInnerBifurcation.aa, C2KerrInnerBifurcation.cc,
        C2KerrInnerBifurcation.J2, C2KerrInnerBifurcation.W1, C2KerrInnerBifurcation.L,
        C2KerrInnerBifurcation.HH, C2KerrInnerBifurcation.b1, C2KerrInnerBifurcation.eta,
        C2KerrInnerBifurcation.R, C2KerrInnerBifurcation.Sigma, C2KerrOuterBifurcation.R,
        C2KerrOuterBifurcation.Sigma, C2KerrOuterBifurcation.HH,
        C2KerrInnerBifurcation.kappa, C2KerrInnerBifurcation.omega,
        C2KerrInnerBifurcation.efRadius, C2KerrInnerBifurcation.rr,
        C2KerrInnerBifurcation.sCoord, C2KerrInnerBifurcation.productS, Delta, hq_eq] using halg
    have hth1 : ∀ w : Fiber x,
        C2KerrInnerBifurcation.esign incoming * (C2KerrInnerBifurcation.efTangent P incoming x w).1 1 -
          Delta P.M P.a (C2KerrInnerBifurcation.rr P x) /
            (2 * C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.rr P x) x.2) *
          ((C2KerrInnerBifurcation.efTangent P incoming x w).1 0 -
            P.a * (axial x.2 w.2 + C2KerrInnerBifurcation.dphase P incoming x.1 w.1 * q x.2)) =
        -(Delta P.M P.a (C2KerrInnerBifurcation.rr P x) /
            (2 * C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.rr P x) x.2)) *
          ((C2KerrInnerBifurcation.efTangent P incoming x w).1 0 -
            P.a * (axial x.2 w.2 + C2KerrInnerBifurcation.dphase P incoming x.1 w.1 * q x.2)) +
          C2KerrInnerBifurcation.esign incoming * (C2KerrInnerBifurcation.efTangent P incoming x w).1 1 :=
      fun _ => by ring
    rw [hth1 u, hth1 v]
    linarith [hsplit, hdiff_eq]

/-! ##### Global Chart-Independent Intrinsic Invariants on `Attached P` -/

private def localEnergy (P : C2KerrCornerAttachment.Parameters) (a : Piece) (x : Space) (X : Native x) : ℝ :=
  -fiberMetric P a x (pieceStationaryFiber P a x) (actualProductTangentEquiv x X)

private def localAngularMomentum (P : C2KerrCornerAttachment.Parameters) (a : Piece) (x : Space) (X : Native x) : ℝ :=
  fiberMetric P a x (pieceAxialFiber x) (actualProductTangentEquiv x X)

private def localCarter (P : C2KerrCornerAttachment.Parameters) (a : Piece) (x : Space) (X Y : Native x) : ℝ :=
  pieceCarterFiber P a x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)

private def InvariantsCompatible (P : C2KerrCornerAttachment.Parameters) (a b : Piece) (x : Space) : Prop :=
  (∀ X : Native x,
    localEnergy P b (changeMap P a b x) (mfderiv ProductModel ProductModel (changeMap P a b) x X) =
      localEnergy P a x X) ∧
  (∀ X : Native x,
    localAngularMomentum P b (changeMap P a b x) (mfderiv ProductModel ProductModel (changeMap P a b) x X) =
      localAngularMomentum P a x X) ∧
  (∀ X Y : Native x,
    localCarter P b (changeMap P a b x)
      (mfderiv ProductModel ProductModel (changeMap P a b) x X)
      (mfderiv ProductModel ProductModel (changeMap P a b) x Y) =
      localCarter P a x X Y)

private lemma invariantsCompatible_reverse (P : C2KerrCornerAttachment.Parameters)
    (a b : Piece) (x : Space) (hx : x ∈ (changeMap P a b).source)
    (h : InvariantsCompatible P b a (changeMap P a b x)) : InvariantsCompatible P a b x := by
  have hi := (change_mDifferentiable P a b).symm_comp_deriv hx
  have hinv : (⇑(changeMap P b a)) = ⇑(changeMap P a b).symm := rfl
  have hpt : changeMap P b a (changeMap P a b x) = x := (changeMap P a b).left_inv hx
  have hback : ∀ X : Native x,
      mfderiv ProductModel ProductModel (changeMap P b a) (changeMap P a b x)
        (mfderiv ProductModel ProductModel (changeMap P a b) x X) = X := by
    intro X; rw [hinv]; exact congrFun (congrArg DFunLike.coe hi) X
  refine ⟨fun X => ?_, fun X => ?_, fun X Y => ?_⟩
  · have h1 := h.1 (mfderiv ProductModel ProductModel (changeMap P a b) x X)
    rw [hback X, hpt] at h1; exact h1.symm
  · have h1 := h.2.1 (mfderiv ProductModel ProductModel (changeMap P a b) x X)
    rw [hback X, hpt] at h1; exact h1.symm
  · have h1 := h.2.2 (mfderiv ProductModel ProductModel (changeMap P a b) x X)
      (mfderiv ProductModel ProductModel (changeMap P a b) x Y)
    rw [hback X, hback Y, hpt] at h1; exact h1.symm

private lemma kerr_invariants_transition_invariant_regular
    (P : C2KerrCornerAttachment.Parameters) (x : Space)
    (hx : x ∈ regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P))
    (hD : Delta P.M P.a (x.1 1) ≠ 0) (u v : Fiber x) :
    carterFiberTensor 1 P.M P.a (transition 1 P.M P.a x) (transitionTangent 1 P.M P.a x u)
      (transitionTangent 1 P.M P.a x v) = carterFiberTensor (-1) P.M P.a x u v ∧
    kerrEnergyFiber 1 P.M P.a (transition 1 P.M P.a x) (transitionTangent 1 P.M P.a x u) =
      kerrEnergyFiber (-1) P.M P.a x u ∧
    kerrAngularMomentumFiber 1 P.M P.a (transition 1 P.M P.a x) (transitionTangent 1 P.M P.a x u) =
      kerrAngularMomentumFiber (-1) P.M P.a x u := by
  have hS : rhoSq P.a x ≠ 0 := ne_of_gt (show 0 < rhoSq P.a x from hx)
  have hSig : rhoSq P.a (transition 1 P.M P.a x) = rhoSq P.a x := rfl
  have hH : kerrH P.M P.a (transition 1 P.M P.a x) = kerrH P.M P.a x := rfl
  have hq := q_eq x.2
  refine ⟨?_, ?_, ?_⟩
  · have hg : signedKerr 1 P.M P.a (transition 1 P.M P.a x) (transitionTangent 1 P.M P.a x u)
        (transitionTangent 1 P.M P.a x v) = signedKerr (-1) P.M P.a x u v := by
      rw [signedKerr_ing]
      exact metric_transition_regular (C2KerrPuncturedCollarEmbeddings.regularParameters P) x hx hD u v
    unfold carterFiberTensor
    rw [transition_r, hg, hSig]
    congr 1; congr 1
    unfold kerrTheta1Fiber kerrTheta0Fiber
    rw [transition_r, hSig, transition_axial, transition_axial]
    simp only [transitionTangent, angles, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [hq]
    unfold rhoSq at hS ⊢; unfold Delta at hD ⊢; unfold timeSlope angleSlope Delta
    generalize hSg : (x.1 1) ^ 2 + P.a ^ 2 * ((x.2 : E3) 2) ^ 2 = S at hS ⊢
    generalize hDg : (x.1 1) ^ 2 - 2 * P.M * x.1 1 + P.a ^ 2 = D at hD ⊢
    field_simp [hS, hD]; rw [← hSg, ← hDg]; ring
  · unfold kerrEnergyFiber signedKerr
    rw [hSig, hH, transition_axial]
    simp only [transitionTangent, angles, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      map_zero, zero_mul, mul_zero, add_zero, sub_zero, C2GlobalSphere.round,
      Submodule.coe_zero, inner_zero_left]
    rw [hq]
    unfold rhoSq at hS; unfold Delta at hD; unfold kerrH timeSlope angleSlope Delta rhoSq
    generalize hSg : (x.1 1) ^ 2 + P.a ^ 2 * ((x.2 : E3) 2) ^ 2 = S at hS ⊢
    generalize hDg : (x.1 1) ^ 2 - 2 * P.M * x.1 1 + P.a ^ 2 = D at hD ⊢
    field_simp [hS, hD]; rw [← hSg, ← hDg]; ring
  · unfold kerrAngularMomentumFiber signedKerr
    rw [hSig, hH, round_axialVector, round_axialVector, axial_axialVector, axial_axialVector,
      transition_axial]
    have hq' : q (transition 1 P.M P.a x).2 = q x.2 := by rw [q_eq, q_eq, transition_z]
    rw [hq', hq]
    simp only [transitionTangent, angles, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    have hz0 : ((0 : E2) 0) = 0 := rfl
    have hz1 : ((0 : E2) 1) = 0 := rfl
    rw [hz0, hz1]
    unfold rhoSq at hS; unfold Delta at hD; unfold kerrH timeSlope angleSlope Delta rhoSq
    generalize hSg : (x.1 1) ^ 2 + P.a ^ 2 * ((x.2 : E3) 2) ^ 2 = S at hS ⊢
    generalize hDg : (x.1 1) ^ 2 - 2 * P.M * x.1 1 + P.a ^ 2 = D at hD ⊢
    field_simp [hS, hD]; rw [← hSg, ← hDg]; ring

private lemma old_invariantsCompatible (P : C2KerrCornerAttachment.Parameters)
    (c d : Chart) (x : Space) (hx : x ∈ (changeMap P (.ef c) (.ef d)).source) :
    InvariantsCompatible P (.ef c) (.ef d) x := by
  by_cases hpol : c.1 = d.1
  · have he : ∀ y ∈ (changeMap P (.ef c) (.ef d)).source, changeMap P (.ef c) (.ef d) y = y := by
      intro y hy
      by_cases hcd : c = d
      · subst d; exact old_change_self P c y hy
      · have h := (old_change_nontrivial P c d hcd y hy).2
        have hz : potential d - potential c = 0 := by simp [potential, hpol]
        rw [hz, AnalyticGeometry.transition_zero_value] at h; exact h
    have hev : changeMap P (.ef c) (.ef d) =ᶠ[𝓝 x] id :=
      Filter.eventuallyEq_of_mem ((changeMap P (.ef c) (.ef d)).open_source.mem_nhds hx) he
    refine ⟨fun X => ?_, fun X => ?_, fun X Y => ?_⟩ <;>
      (rw [he x hx, hev.mfderiv_eq, mfderiv_id]
       simp only [localEnergy, localAngularMomentum, localCarter, fiberMetric, pieceCarterFiber,
         pieceStationaryFiber, chartSign, hpol, ContinuousLinearMap.id_apply])
  · have hout_in : ∀ (c' d' : Chart) (hc : c'.1 = false) (hd : d'.1 = true) (y : Space)
        (hy : y ∈ (changeMap P (.ef c') (.ef d')).source), InvariantsCompatible P (.ef c') (.ef d') y := by
      intro c' d' hc hd y hy
      have hcd : c' ≠ d' := by intro h; have := congrArg Prod.fst h; simp [hc, hd] at this
      have ht : ∀ z ∈ (changeMap P (.ef c') (.ef d')).source,
          changeMap P (.ef c') (.ef d') z = transition 1 P.M P.a z := by
        intro z hz
        have h := (old_change_nontrivial P c' d' hcd z hz).2
        have hp : potential d' - potential c' = 1 := by norm_num [potential, hc, hd]
        rwa [hp] at h
      have he : changeMap P (.ef c') (.ef d') =ᶠ[𝓝 y] transition 1 P.M P.a :=
        Filter.eventuallyEq_of_mem ((changeMap P (.ef c') (.ef d')).open_source.mem_nhds hy) ht
      have hreg : y ∈ regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P) :=
        (change_data P (.ef c') (.ef d') y hy).1
      have hD : Delta P.M P.a (y.1 1) ≠ 0 := (old_change_nontrivial P c' d' hcd y hy).1
      have hmf_tr : ∀ X : Native y,
          actualProductTangentEquiv (transition 1 P.M P.a y)
            (mfderiv ProductModel ProductModel (transition 1 P.M P.a) y X) =
          transitionTangent 1 P.M P.a y (actualProductTangentEquiv y X) :=
        fun X => transition_actual_mfderiv_regular (C2KerrPuncturedCollarEmbeddings.regularParameters P) 1 y hD X
      refine ⟨fun X => ?_, fun X => ?_, fun X Y => ?_⟩
      · rw [ht y hy, he.mfderiv_eq]
        change kerrEnergyFiber (chartSign d') P.M P.a (transition 1 P.M P.a y)
            (actualProductTangentEquiv _ (mfderiv ProductModel ProductModel (transition 1 P.M P.a) y X)) =
          kerrEnergyFiber (chartSign c') P.M P.a y (actualProductTangentEquiv y X)
        rw [hmf_tr X]; simp only [chartSign, hc, hd, if_true, if_false, Bool.false_eq_true]
        exact (kerr_invariants_transition_invariant_regular P y hreg hD _ (actualProductTangentEquiv y X)).2.1
      · rw [ht y hy, he.mfderiv_eq]
        change kerrAngularMomentumFiber (chartSign d') P.M P.a (transition 1 P.M P.a y)
            (actualProductTangentEquiv _ (mfderiv ProductModel ProductModel (transition 1 P.M P.a) y X)) =
          kerrAngularMomentumFiber (chartSign c') P.M P.a y (actualProductTangentEquiv y X)
        rw [hmf_tr X]; simp only [chartSign, hc, hd, if_true, if_false, Bool.false_eq_true]
        exact (kerr_invariants_transition_invariant_regular P y hreg hD _ (actualProductTangentEquiv y X)).2.2
      · rw [ht y hy, he.mfderiv_eq]
        change carterFiberTensor (chartSign d') P.M P.a (transition 1 P.M P.a y)
            (actualProductTangentEquiv _ (mfderiv ProductModel ProductModel (transition 1 P.M P.a) y X))
            (actualProductTangentEquiv _ (mfderiv ProductModel ProductModel (transition 1 P.M P.a) y Y)) =
          carterFiberTensor (chartSign c') P.M P.a y (actualProductTangentEquiv y X) (actualProductTangentEquiv y Y)
        rw [hmf_tr X, hmf_tr Y]; simp only [chartSign, hc, hd, if_true, if_false, Bool.false_eq_true]
        exact (kerr_invariants_transition_invariant_regular P y hreg hD _ _).1
    cases hc : c.1 <;> cases hd : d.1
    · exact False.elim (hpol (hc.trans hd.symm))
    · exact hout_in c d hc hd x hx
    · exact invariantsCompatible_reverse P (.ef c) (.ef d) x hx
        (hout_in d c hd hc _ (reverse_change_source P _ _ x hx))
    · exact False.elim (hpol (hc.trans hd.symm))

private lemma patch_invariants_return (P : C2KerrCornerAttachment.Parameters)
    (t : Tag) (incoming positive : Bool) (x : Space)
    (hx : x ∈ (C2KerrPuncturedCollarEmbeddings.patch P t.1 incoming positive).source) :
    let d := C2KerrPuncturedCollarEmbeddings.label t.1 t.2 incoming positive
    let e := C2KerrPuncturedCollarEmbeddings.patch P t.1 incoming positive
    (∀ X : Native x, localEnergy P (.ef d) (e x) (mfderiv ProductModel ProductModel e x X) =
      localEnergy P (.corner t) x X) ∧
    (∀ X : Native x, localAngularMomentum P (.ef d) (e x) (mfderiv ProductModel ProductModel e x X) =
      localAngularMomentum P (.corner t) x X) ∧
    (∀ X Y : Native x, localCarter P (.ef d) (e x)
      (mfderiv ProductModel ProductModel e x X) (mfderiv ProductModel ProductModel e x Y) =
      localCarter P (.corner t) x X Y) := by
  intro d e
  have hchart_sign : chartSign d = if incoming then 1 else -1 := by
    unfold chartSign d; rw [C2KerrPuncturedCollarEmbeddings.label_kind]
  cases hi : t.1
  · have hs : x ∈ C2KerrOuterEFCharts.source P incoming positive := by
      dsimp only [e, C2KerrPuncturedCollarEmbeddings.patch] at hx
      simpa only [hi, if_false, Bool.false_eq_true] using hx
    have hov : x ∈ C2KerrOuterBifurcation.efOverlap P incoming :=
      C2KerrOuterEFCharts.source_overlap P incoming positive x hs
    have he_eq : e =ᶠ[𝓝 x] C2KerrOuterBifurcation.efPoint P incoming := by
      filter_upwards [(C2KerrOuterEFCharts.source_open P incoming positive).mem_nhds hs] with z _
      dsimp only [e]; rw [C2KerrPuncturedCollarEmbeddings.patch_apply]
      simp [C2KerrPuncturedCollarEmbeddings.pointMap, hi]
    have hex : e x = C2KerrOuterBifurcation.efPoint P incoming x := he_eq.self_of_nhds
    refine ⟨fun X => ?_, fun X => ?_, fun X Y => ?_⟩
    · unfold localEnergy; rw [hex, he_eq.mfderiv_eq,
        C2KerrOuterBifurcation.efPoint_actual_mfderiv P incoming x hov X]
      simp only [fiberMetric, pieceStationaryFiber, hi, if_false, Bool.false_eq_true, hchart_sign]
      obtain ⟨hξ, _, _⟩ := outerCorner_invariants_ef_return P incoming x hov
        (actualProductTangentEquiv x X) (actualProductTangentEquiv x X)
      rw [← hξ]; congr 1
      exact C2KerrOuterBifurcation.efPoint_metric_return P incoming x hov _ _
    · unfold localAngularMomentum; rw [hex, he_eq.mfderiv_eq,
        C2KerrOuterBifurcation.efPoint_actual_mfderiv P incoming x hov X]
      simp only [fiberMetric, pieceAxialFiber, hi, if_false, Bool.false_eq_true, hchart_sign]
      obtain ⟨_, hψ, _⟩ := outerCorner_invariants_ef_return P incoming x hov
        (actualProductTangentEquiv x X) (actualProductTangentEquiv x X)
      rw [← hψ]
      exact C2KerrOuterBifurcation.efPoint_metric_return P incoming x hov _ _
    · unfold localCarter; rw [hex, he_eq.mfderiv_eq,
        C2KerrOuterBifurcation.efPoint_actual_mfderiv P incoming x hov X,
        C2KerrOuterBifurcation.efPoint_actual_mfderiv P incoming x hov Y]
      simp only [pieceCarterFiber, hi, if_false, Bool.false_eq_true, hchart_sign]
      exact (outerCorner_invariants_ef_return P incoming x hov
        (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)).2.2
  · have hs : x ∈ C2KerrInnerEFCharts.source P incoming positive := by
      dsimp only [e, C2KerrPuncturedCollarEmbeddings.patch] at hx
      simpa only [hi, if_true] using hx
    have hov : x ∈ C2KerrInnerBifurcation.efOverlap P incoming :=
      C2KerrInnerEFCharts.source_overlap P incoming positive x hs
    have he_eq : e =ᶠ[𝓝 x] C2KerrInnerBifurcation.efPoint P incoming := by
      filter_upwards [(C2KerrInnerEFCharts.source_open P incoming positive).mem_nhds hs] with z _
      dsimp only [e]; rw [C2KerrPuncturedCollarEmbeddings.patch_apply]
      simp [C2KerrPuncturedCollarEmbeddings.pointMap, hi]
    have hex : e x = C2KerrInnerBifurcation.efPoint P incoming x := he_eq.self_of_nhds
    refine ⟨fun X => ?_, fun X => ?_, fun X Y => ?_⟩
    · unfold localEnergy; rw [hex, he_eq.mfderiv_eq,
        C2KerrInnerBifurcation.efPoint_actual_mfderiv P incoming x hov X]
      simp only [fiberMetric, pieceStationaryFiber, hi, if_true, hchart_sign]
      obtain ⟨hξ, _, _⟩ := innerCorner_invariants_ef_return P incoming x hov
        (actualProductTangentEquiv x X) (actualProductTangentEquiv x X)
      rw [← hξ]; congr 1
      exact C2KerrInnerBifurcation.efPoint_metric_return P incoming x hov _ _
    · unfold localAngularMomentum; rw [hex, he_eq.mfderiv_eq,
        C2KerrInnerBifurcation.efPoint_actual_mfderiv P incoming x hov X]
      simp only [fiberMetric, pieceAxialFiber, hi, if_true, hchart_sign]
      obtain ⟨_, hψ, _⟩ := innerCorner_invariants_ef_return P incoming x hov
        (actualProductTangentEquiv x X) (actualProductTangentEquiv x X)
      rw [← hψ]
      exact C2KerrInnerBifurcation.efPoint_metric_return P incoming x hov _ _
    · unfold localCarter; rw [hex, he_eq.mfderiv_eq,
        C2KerrInnerBifurcation.efPoint_actual_mfderiv P incoming x hov X,
        C2KerrInnerBifurcation.efPoint_actual_mfderiv P incoming x hov Y]
      simp only [pieceCarterFiber, hi, if_true, hchart_sign]
      exact (innerCorner_invariants_ef_return P incoming x hov
        (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)).2.2

private lemma collar_old_invariantsCompatible (P : C2KerrCornerAttachment.Parameters)
    (t : Tag) (c : Chart) (x : Space) (hx : x ∈ (changeMap P (.corner t) (.ef c)).source) :
    InvariantsCompatible P (.corner t) (.ef c) x := by
  have hd := change_data P (.corner t) (.ef c) x hx
  let bx : C2KerrPuncturedCollarEmbeddings.Punctured P t.1 :=
    ⟨x, (shrink_spec P t.1 x hd.1).1, collar_old_punctured P t c x hx⟩
  let i := C2KerrPuncturedCollarEmbeddings.chosenKind x
  let s := C2KerrPuncturedCollarEmbeddings.chosenSign x
  let d := C2KerrPuncturedCollarEmbeddings.label t.1 t.2 i s
  let e := C2KerrPuncturedCollarEmbeddings.patch P t.1 i s
  have hs : x ∈ e.source := C2KerrPuncturedCollarEmbeddings.chosenSource P t.1 bx
  have hl := collar_old_leaf_source P t c i s x hx hs
  have he : changeMap P (.corner t) (.ef c) =ᶠ[𝓝 x] changeMap P (.ef d) (.ef c) ∘ e := by
    filter_upwards [(changeMap P (.corner t) (.ef c)).open_source.mem_nhds hx,
      e.open_source.mem_nhds hs] with z hz hzs
    change (parameter P (.ef c)).symm (parameter P (.corner t) z) =
      (parameter P (.ef c)).symm (parameter P (.ef d) (e z))
    rw [collar_leaf_diagram P t i s z (change_data P _ _ z hz).1 hzs]
  have hD := mfderiv_comp x
    ((changeMap_analyticAt P (.ef d) (.ef c) (e x) hl).mdifferentiableAt (by simp))
    ((ef_forward_analyticAt P t.1 i s x hs).mdifferentiableAt (by simp))
  have ho := old_invariantsCompatible P d c (e x) hl
  have hp := patch_invariants_return P t i s x hs
  refine ⟨fun X => ?_, fun X => ?_, fun X Y => ?_⟩
  · rw [he.eq_of_nhds, he.mfderiv_eq, hD]; exact (ho.1 _).trans (hp.1 X)
  · rw [he.eq_of_nhds, he.mfderiv_eq, hD]; exact (ho.2.1 _).trans (hp.2.1 X)
  · rw [he.eq_of_nhds, he.mfderiv_eq, hD]; exact (ho.2.2 _ _).trans (hp.2.2 X Y)

private lemma pieceInvariants_compatible (P : C2KerrCornerAttachment.Parameters)
    (a b : Piece) (x : Space) (hx : x ∈ (changeMap P a b).source) :
    InvariantsCompatible P a b x := by
  cases a with
  | ef c =>
    cases b with
    | ef d => exact old_invariantsCompatible P c d x hx
    | corner t =>
      exact invariantsCompatible_reverse P (.ef c) (.corner t) x hx
        (collar_old_invariantsCompatible P t c _ (reverse_change_source P _ _ x hx))
  | corner t =>
    cases b with
    | ef c => exact collar_old_invariantsCompatible P t c x hx
    | corner u =>
      by_cases ht : t = u
      · subst u
        have he : changeMap P (.corner t) (.corner t) =ᶠ[𝓝 x] id := by
          filter_upwards [(changeMap P (.corner t) (.corner t)).open_source.mem_nhds hx] with y hy
          exact (parameter P (.corner t)).left_inv hy.1
        refine ⟨fun X => ?_, fun X => ?_, fun X Y => ?_⟩ <;>
          (rw [he.eq_of_nhds, he.mfderiv_eq, mfderiv_id]; rfl)
      · have hd := change_data P (.corner t) (.corner u) x hx
        have he : fullChart P u ⟨changeMap P (.corner t) (.corner u) x, hd.2.1⟩ = fullChart P t ⟨x, hd.1⟩ :=
          (parameter_apply P (.corner u) ⟨changeMap P (.corner t) (.corner u) x, hd.2.1⟩).symm.trans
            (hd.2.2.trans (parameter_apply P (.corner t) ⟨x, hd.1⟩))
        exact False.elim (ht (fullChart_eq_implies_tag P u t _ _ he).symm)

private def transportedEnergy (P : C2KerrCornerAttachment.Parameters) (a : Piece) (z : Attached P)
    (X : GlobalNative P z) : ℝ :=
  localEnergy P a ((parameter P a).symm z) (mfderiv ProductModel ProductModel (parameter P a).symm z X)

private def transportedAngularMomentum (P : C2KerrCornerAttachment.Parameters) (a : Piece) (z : Attached P)
    (X : GlobalNative P z) : ℝ :=
  localAngularMomentum P a ((parameter P a).symm z) (mfderiv ProductModel ProductModel (parameter P a).symm z X)

private def transportedCarter (P : C2KerrCornerAttachment.Parameters) (a : Piece) (z : Attached P)
    (X Y : GlobalNative P z) : ℝ :=
  localCarter P a ((parameter P a).symm z)
    (mfderiv ProductModel ProductModel (parameter P a).symm z X)
    (mfderiv ProductModel ProductModel (parameter P a).symm z Y)

private lemma transported_invariants_independent (P : C2KerrCornerAttachment.Parameters)
    (a b : Piece) (z : Attached P) (ha : z ∈ (parameter P a).target) (hb : z ∈ (parameter P b).target)
    (X Y : GlobalNative P z) :
    transportedEnergy P a z X = transportedEnergy P b z X ∧
    transportedAngularMomentum P a z X = transportedAngularMomentum P b z X ∧
    transportedCarter P a z X Y = transportedCarter P b z X Y := by
  have hx : (parameter P b).symm z ∈ (changeMap P b a).source := by
    refine ⟨(parameter P b).map_target hb, ?_⟩
    change parameter P b ((parameter P b).symm z) ∈ (parameter P a).target
    rwa [(parameter P b).right_inv hb]
  have hc := pieceInvariants_compatible P b a _ hx
  have hpt : changeMap P b a ((parameter P b).symm z) = (parameter P a).symm z := by
    change (parameter P a).symm (parameter P b ((parameter P b).symm z)) = (parameter P a).symm z
    rw [(parameter P b).right_inv hb]
  refine ⟨?_, ?_, ?_⟩
  · have h := hc.1 (mfderiv ProductModel ProductModel (parameter P b).symm z X)
    rw [inverse_change_derivative P a b z ha hb X, hpt] at h; exact h
  · have h := hc.2.1 (mfderiv ProductModel ProductModel (parameter P b).symm z X)
    rw [inverse_change_derivative P a b z ha hb X, hpt] at h; exact h
  · have h := hc.2.2 (mfderiv ProductModel ProductModel (parameter P b).symm z X)
      (mfderiv ProductModel ProductModel (parameter P b).symm z Y)
    rw [inverse_change_derivative P a b z ha hb X, inverse_change_derivative P a b z ha hb Y, hpt] at h
    exact h

/-- Global chart-independent stationary Killing energy `E(z, X) = -g_z(ξ(z), X)` on ALL of `Attached P`. -/
def globalEnergy (P : C2KerrCornerAttachment.Parameters) (z : Attached P) (X : GlobalNative P z) : ℝ :=
  transportedEnergy P (chosenPiece P z) z X

/-- Global chart-independent axial Killing angular momentum `L_z(z, X) = g_z(ψ(z), X)` on ALL of `Attached P`. -/
def globalAngularMomentum (P : C2KerrCornerAttachment.Parameters) (z : Attached P) (X : GlobalNative P z) : ℝ :=
  transportedAngularMomentum P (chosenPiece P z) z X

/-- Global chart-independent mass-shell `μ(z, X) = -g_z(X, X)` on ALL of `Attached P`. -/
def globalMassShell (P : C2KerrCornerAttachment.Parameters) (z : Attached P) (X : GlobalNative P z) : ℝ :=
  -metric P z X X

/-- Global chart-independent Walker--Penrose / Carter Killing tensor `K_z(X, Y)` on ALL of `Attached P`. -/
def globalCarterTensor (P : C2KerrCornerAttachment.Parameters) (z : Attached P) (X Y : GlobalNative P z) : ℝ :=
  transportedCarter P (chosenPiece P z) z X Y

/-- Global chart-independent Carter constant `K_c(z, X) = K_z(X, X)` on ALL of `Attached P`. -/
def globalCarterConstant (P : C2KerrCornerAttachment.Parameters) (z : Attached P) (X : GlobalNative P z) : ℝ :=
  globalCarterTensor P z X X

/-- Global chart-independent reduced Carter constant `Q(z, X) = K_c - (L_z - a E)²` on ALL of `Attached P`. -/
def globalCarterQ (P : C2KerrCornerAttachment.Parameters) (z : Attached P) (X : GlobalNative P z) : ℝ :=
  globalCarterConstant P z X - (globalAngularMomentum P z X - P.a * globalEnergy P z X) ^ 2

private lemma globalInvariants_parameter_return (P : C2KerrCornerAttachment.Parameters)
    (a : Piece) (x : Space) (hx : x ∈ (parameter P a).source) (X Y : Native x) :
    globalEnergy P (parameter P a x) (mfderiv ProductModel ProductModel (parameter P a) x X) =
      localEnergy P a x X ∧
    globalAngularMomentum P (parameter P a x) (mfderiv ProductModel ProductModel (parameter P a) x X) =
      localAngularMomentum P a x X ∧
    globalCarterTensor P (parameter P a x)
      (mfderiv ProductModel ProductModel (parameter P a) x X)
      (mfderiv ProductModel ProductModel (parameter P a) x Y) =
      localCarter P a x X Y := by
  have hind := transported_invariants_independent P (chosenPiece P (parameter P a x)) a
    (parameter P a x) (Classical.choose_spec (parameter_cover P _)) ((parameter P a).map_source hx)
    (mfderiv ProductModel ProductModel (parameter P a) x X)
    (mfderiv ProductModel ProductModel (parameter P a) x Y)
  refine ⟨?_, ?_, ?_⟩
  · rw [globalEnergy, hind.1]; unfold transportedEnergy
    rw [parameter_inverse_derivative P a x hx X, (parameter P a).left_inv hx]
  · rw [globalAngularMomentum, hind.2.1]; unfold transportedAngularMomentum
    rw [parameter_inverse_derivative P a x hx X, (parameter P a).left_inv hx]
  · rw [globalCarterTensor, hind.2.2]; unfold transportedCarter
    rw [parameter_inverse_derivative P a x hx X, parameter_inverse_derivative P a x hx Y,
      (parameter P a).left_inv hx]

/-- **Exact EF Chart Return of Global Intrinsic Invariants (Including Both Poles):** -/
theorem globalInvariants_ef_return (P : C2KerrCornerAttachment.Parameters)
    (c : Chart) (x : Space) (hx : x ∈ regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P))
    (X Y : Native x) :
    globalEnergy P (parameter P (.ef c) x) (mfderiv ProductModel ProductModel (parameter P (.ef c)) x X) =
      kerrEnergyFiber (chartSign c) P.M P.a x (actualProductTangentEquiv x X) ∧
    globalAngularMomentum P (parameter P (.ef c) x) (mfderiv ProductModel ProductModel (parameter P (.ef c)) x X) =
      kerrAngularMomentumFiber (chartSign c) P.M P.a x (actualProductTangentEquiv x X) ∧
    globalCarterTensor P (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x X)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y) =
      carterFiberTensor (chartSign c) P.M P.a x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y) :=
  globalInvariants_parameter_return P (.ef c) x (by rwa [parameter_source]) X Y

/-- **Exact Kruskal Corner Collar Return of Global Intrinsic Invariants (Including Bifurcation Spheres & Poles):** -/
theorem globalInvariants_corner_return (P : C2KerrCornerAttachment.Parameters)
    (t : Tag) (x : Space) (hx : x ∈ collarSet P t.1) (X Y : Native x) :
    globalEnergy P (parameter P (.corner t) x) (mfderiv ProductModel ProductModel (parameter P (.corner t)) x X) =
      -fiberMetric P (.corner t) x (pieceStationaryFiber P (.corner t) x) (actualProductTangentEquiv x X) ∧
    globalAngularMomentum P (parameter P (.corner t) x) (mfderiv ProductModel ProductModel (parameter P (.corner t)) x X) =
      fiberMetric P (.corner t) x (pieceAxialFiber x) (actualProductTangentEquiv x X) ∧
    globalCarterTensor P (parameter P (.corner t) x)
      (mfderiv ProductModel ProductModel (parameter P (.corner t)) x X)
      (mfderiv ProductModel ProductModel (parameter P (.corner t)) x Y) =
      pieceCarterFiber P (.corner t) x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y) :=
  globalInvariants_parameter_return P (.corner t) x (by rwa [parameter_source]) X Y

/-! ##### All-Chart Coordinate Tables, Real-Analyticity, and All-Chart Killing Equations -/

/-- Stationary Killing covector `ξ_i = g(ξ, ∂_i)` in chart `(allChart P a p)`. -/
def allStationaryCovec (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    (u : E4) (i : Fin 4) : ℝ :=
  -globalEnergy P (allParameter P a p u)
    (mfderiv CoordinateModel ProductModel (allParameter P a p) u (coordinateVector i))

/-- Axial Killing covector `ψ_i = g(ψ, ∂_i)` in chart `(allChart P a p)`. -/
def allAxialCovec (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    (u : E4) (i : Fin 4) : ℝ :=
  globalAngularMomentum P (allParameter P a p u)
    (mfderiv CoordinateModel ProductModel (allParameter P a p) u (coordinateVector i))

/-- Carter Killing tensor matrix `K_{i j} = K(∂_i, ∂_j)` in chart `(allChart P a p)`. -/
def allCarterMat (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    (u : E4) (i j : Fin 4) : ℝ :=
  globalCarterTensor P (allParameter P a p u)
    (mfderiv CoordinateModel ProductModel (allParameter P a p) u (coordinateVector i))
    (mfderiv CoordinateModel ProductModel (allParameter P a p) u (coordinateVector j))

private lemma globalInvariants_linear_bilinear (P : C2KerrCornerAttachment.Parameters) (z : Attached P) :
    (∀ X Y : GlobalNative P z, globalEnergy P z (X + Y) = globalEnergy P z X + globalEnergy P z Y) ∧
    (∀ (r : ℝ) (X : GlobalNative P z), globalEnergy P z (r • X) = r * globalEnergy P z X) ∧
    (∀ X Y : GlobalNative P z, globalAngularMomentum P z (X + Y) = globalAngularMomentum P z X + globalAngularMomentum P z Y) ∧
    (∀ (r : ℝ) (X : GlobalNative P z), globalAngularMomentum P z (r • X) = r * globalAngularMomentum P z X) ∧
    (∀ X Y : GlobalNative P z, globalCarterTensor P z X Y = globalCarterTensor P z Y X) ∧
    (∀ X Y Z : GlobalNative P z, globalCarterTensor P z (X + Y) Z = globalCarterTensor P z X Z + globalCarterTensor P z Y Z) ∧
    (∀ (r : ℝ) (X Y : GlobalNative P z), globalCarterTensor P z (r • X) Y = r * globalCarterTensor P z X Y) := by
  have hfib_K : ∀ (a : Piece) (x : Space),
      (∀ u v : Fiber x, pieceCarterFiber P a x u v = pieceCarterFiber P a x v u) ∧
      (∀ u v w : Fiber x, pieceCarterFiber P a x (u + v) w = pieceCarterFiber P a x u w + pieceCarterFiber P a x v w) ∧
      (∀ (r : ℝ) (u v : Fiber x), pieceCarterFiber P a x (r • u) v = r * pieceCarterFiber P a x u v) := by
    intro a x
    cases a with
    | ef c =>
      refine ⟨fun u v => ?_, fun u v w => ?_, fun r u v => ?_⟩
      · dsimp only [pieceCarterFiber]; unfold carterFiberTensor
        rw [show signedKerr (chartSign c) P.M P.a x u v = signedKerr (chartSign c) P.M P.a x v u from
          fiberMetric_symmetric P (.ef c) x u v]; ring
      · dsimp only [pieceCarterFiber]; unfold carterFiberTensor kerrTheta1Fiber kerrTheta0Fiber
        have hg := fiberMetric_add_left P (.ef c) x u v w
        dsimp only [fiberMetric] at hg
        rw [hg]; simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, map_add]; ring
      · dsimp only [pieceCarterFiber]; unfold carterFiberTensor kerrTheta1Fiber kerrTheta0Fiber
        have hg := fiberMetric_smul_left P (.ef c) x r u v
        dsimp only [fiberMetric] at hg
        rw [hg]; simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, map_smul]; ring
    | corner t =>
      cases ht : t.1
      · refine ⟨fun u v => ?_, fun u v w => ?_, fun r u v => ?_⟩
        · simp only [pieceCarterFiber, ht, if_false, Bool.false_eq_true, outerCornerCarterFiber]
          have hg := fiberMetric_symmetric P (.corner (false, t.2)) x u v
          dsimp only [fiberMetric] at hg; simp only [if_false, Bool.false_eq_true] at hg
          rw [hg, round_symmetric x.2 u.2 v.2]; ring
        · simp only [pieceCarterFiber, ht, if_false, Bool.false_eq_true, outerCornerCarterFiber,
            C2KerrOuterBifurcation.eta, C2GlobalSphere.round]
          have hg := fiberMetric_add_left P (.corner (false, t.2)) x u v w
          dsimp only [fiberMetric] at hg; simp only [if_false, Bool.false_eq_true] at hg
          rw [hg]; simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, map_add, Submodule.coe_add, inner_add_left]
          ring
        · simp only [pieceCarterFiber, ht, if_false, Bool.false_eq_true, outerCornerCarterFiber,
            C2KerrOuterBifurcation.eta, C2GlobalSphere.round]
          have hg := fiberMetric_smul_left P (.corner (false, t.2)) x r u v
          dsimp only [fiberMetric] at hg; simp only [if_false, Bool.false_eq_true] at hg
          rw [hg]; simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, map_smul,
            SetLike.val_smul, inner_smul_left, conj_trivial]; ring
      · refine ⟨fun u v => ?_, fun u v w => ?_, fun r u v => ?_⟩
        · simp only [pieceCarterFiber, ht, if_true, innerCornerCarterFiber]
          have hg := fiberMetric_symmetric P (.corner (true, t.2)) x u v
          dsimp only [fiberMetric] at hg; simp only [if_true] at hg
          rw [hg, round_symmetric x.2 u.2 v.2]; ring
        · simp only [pieceCarterFiber, ht, if_true, innerCornerCarterFiber,
            C2KerrInnerBifurcation.eta, C2GlobalSphere.round]
          have hg := fiberMetric_add_left P (.corner (true, t.2)) x u v w
          dsimp only [fiberMetric] at hg; simp only [if_true] at hg
          rw [hg]; simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, map_add, Submodule.coe_add, inner_add_left]
          ring
        · simp only [pieceCarterFiber, ht, if_true, innerCornerCarterFiber,
            C2KerrInnerBifurcation.eta, C2GlobalSphere.round]
          have hg := fiberMetric_smul_left P (.corner (true, t.2)) x r u v
          dsimp only [fiberMetric] at hg; simp only [if_true] at hg
          rw [hg]; simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, map_smul,
            SetLike.val_smul, inner_smul_left, conj_trivial]; ring
  refine ⟨fun X Y => ?_, fun r X => ?_, fun X Y => ?_, fun r X => ?_,
    fun X Y => ?_, fun X Y Z => ?_, fun r X Y => ?_⟩
  · unfold globalEnergy transportedEnergy localEnergy
    rw [map_add, map_add, fiberMetric_symmetric, fiberMetric_add_left,
      fiberMetric_symmetric, fiberMetric_symmetric P _ _ _ (pieceStationaryFiber _ _ _)]; ring
  · unfold globalEnergy transportedEnergy localEnergy
    rw [map_smul, map_smul, fiberMetric_symmetric, fiberMetric_smul_left, fiberMetric_symmetric]; ring
  · unfold globalAngularMomentum transportedAngularMomentum localAngularMomentum
    rw [map_add, map_add, fiberMetric_symmetric, fiberMetric_add_left,
      fiberMetric_symmetric, fiberMetric_symmetric P _ _ _ (pieceAxialFiber _)]
  · unfold globalAngularMomentum transportedAngularMomentum localAngularMomentum
    rw [map_smul, map_smul, fiberMetric_symmetric, fiberMetric_smul_left, fiberMetric_symmetric]
  · unfold globalCarterTensor transportedCarter localCarter; exact (hfib_K _ _).1 _ _
  · unfold globalCarterTensor transportedCarter localCarter
    rw [map_add, map_add]; exact (hfib_K _ _).2.1 _ _ _
  · unfold globalCarterTensor transportedCarter localCarter
    rw [map_smul, map_smul]; exact (hfib_K _ _).2.2 _ _ _

private lemma allInvariants_pairing (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    (u : E4) (hu : u ∈ (allChart P a p).target) (v w : E4) :
    globalEnergy P (allParameter P a p u) (allDerivativeEquiv P a p u hu v) =
      -(∑ i, allStationaryCovec P a p u i * v i) ∧
    globalAngularMomentum P (allParameter P a p u) (allDerivativeEquiv P a p u hu v) =
      ∑ i, allAxialCovec P a p u i * v i ∧
    globalCarterTensor P (allParameter P a p u)
      (allDerivativeEquiv P a p u hu v) (allDerivativeEquiv P a p u hu w) =
      ∑ i, ∑ j, allCarterMat P a p u i j * v i * w j := by
  have hlin := globalInvariants_linear_bilinear P (allParameter P a p u)
  let L_E : GlobalNative P (allParameter P a p u) →ₗ[ℝ] ℝ :=
    { toFun := globalEnergy P (allParameter P a p u), map_add' := hlin.1, map_smul' := fun r X => by simpa using hlin.2.1 r X }
  let L_L : GlobalNative P (allParameter P a p u) →ₗ[ℝ] ℝ :=
    { toFun := globalAngularMomentum P (allParameter P a p u), map_add' := hlin.2.2.1, map_smul' := fun r X => by simpa using hlin.2.2.2.1 r X }
  let B_K : LinearMap.BilinForm ℝ (GlobalNative P (allParameter P a p u)) :=
    { toFun := fun X =>
        { toFun := fun Y => globalCarterTensor P (allParameter P a p u) X Y
          map_add' := fun Y₁ Y₂ => by
            rw [hlin.2.2.2.2.1 X (Y₁ + Y₂), hlin.2.2.2.2.2.1 Y₁ Y₂ X, hlin.2.2.2.2.1 Y₁ X, hlin.2.2.2.2.1 Y₂ X]
          map_smul' := fun r Y => by
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [hlin.2.2.2.2.1 X (r • Y), hlin.2.2.2.2.2.2 r Y X, hlin.2.2.2.2.1 Y X] }
      map_add' := fun X₁ X₂ => by ext Y; exact hlin.2.2.2.2.2.1 X₁ X₂ Y
      map_smul' := fun r X => by ext Y; exact hlin.2.2.2.2.2.2 r X Y }
  have hv : v = ∑ i : Fin 4, v i • coordinateVector i := by
    ext k; simp [coordinateVector, Finset.sum_apply, mul_ite]
  refine ⟨?_, ?_, ?_⟩
  · change L_E (allDerivativeEquiv P a p u hu v) = _
    conv_lhs => rw [hv]
    rw [map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]
    simp only [allStationaryCovec, neg_mul, Finset.sum_neg_distrib, neg_neg]
    apply Finset.sum_congr rfl; intro i _
    change v i * globalEnergy P (allParameter P a p u) (allDerivativeEquiv P a p u hu (coordinateVector i)) = _
    rw [allDerivativeEquiv_apply]; ring
  · change L_L (allDerivativeEquiv P a p u hu v) = _
    conv_lhs => rw [hv]
    rw [map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, allAxialCovec]
    apply Finset.sum_congr rfl; intro i _
    change v i * globalAngularMomentum P (allParameter P a p u) (allDerivativeEquiv P a p u hu (coordinateVector i)) = _
    rw [allDerivativeEquiv_apply]; ring
  · let B' := B_K.compl₁₂ (allDerivativeEquiv P a p u hu).toLinearEquiv.toLinearMap
      (allDerivativeEquiv P a p u hu).toLinearEquiv.toLinearMap
    change B' v w = _
    rw [bilinear_basis_expansion]
    rfl

private lemma allInvariants_analyticAt (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    (u : E4) (hu : u ∈ (allChart P a p).target) :
    (∀ i, AnalyticAt ℝ (fun v => allStationaryCovec P a p v i) u) ∧
    (∀ i, AnalyticAt ℝ (fun v => allAxialCovec P a p v i) u) ∧
    (∀ i j, AnalyticAt ℝ (fun v => allCarterMat P a p v i j) u) := by
  -- Express via local fiber evaluation at spacetimeStereo p (splitEquiv v) using spacetimeStereo_basis_return!
  have hlocal : ∀ v ∈ (allChart P a p).target,
      let z := splitEquiv v
      let x := C2GlobalSphereVolume.spacetimeStereo p z
      (∀ i, allStationaryCovec P a p v i =
        fiberMetric P a x (pieceStationaryFiber P a x) (C2KerrVaidya.Null.stereoBasis p z.2 i)) ∧
      (∀ i, allAxialCovec P a p v i =
        fiberMetric P a x (pieceAxialFiber x) (C2KerrVaidya.Null.stereoBasis p z.2 i)) ∧
      (∀ i j, allCarterMat P a p v i j =
        pieceCarterFiber P a x (C2KerrVaidya.Null.stereoBasis p z.2 i) (C2KerrVaidya.Null.stereoBasis p z.2 j)) := by
    intro v hv z x
    have hx : x ∈ (parameter P a).source := by rw [parameter_source]; exact (allChart_target_iff P a p v).mp hv
    have hD := mfderiv_comp z
      ((parameter_analyticAt P a x hx).mdifferentiableAt (by simp))
      ((AnalyticGeometry.spacetimeStereo_contMDiff p).contMDiffAt.mdifferentiableAt (by simp))
    have hvec : ∀ i : Fin 4,
        mfderiv CoordinateModel ProductModel (allParameter P a p) v (coordinateVector i) =
        mfderiv ProductModel ProductModel (parameter P a) x
          (mfderiv 𝓘(ℝ, StereoCoordinates) ProductModel (C2GlobalSphereVolume.spacetimeStereo p) z
            (AnalyticGeometry.coordinateVector i)) := by
      intro i
      rw [parameter_derivative_split P a p v hv, splitEquiv_basis]
      change mfderiv 𝓘(ℝ, StereoCoordinates) ProductModel (parameter P a ∘ C2GlobalSphereVolume.spacetimeStereo p) z _ = _
      rw [hD]; rfl
    refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
    · unfold allStationaryCovec; rw [hvec i]
      let Xi : Native x := mfderiv 𝓘(ℝ, StereoCoordinates) ProductModel (C2GlobalSphereVolume.spacetimeStereo p) z
        (AnalyticGeometry.coordinateVector i)
      have hr := (globalInvariants_parameter_return P a x hx Xi 0).1
      change -globalEnergy P (parameter P a x) (mfderiv ProductModel ProductModel (parameter P a) x Xi) = _
      rw [hr]; unfold localEnergy; rw [AnalyticGeometry.spacetimeStereo_basis_return]; ring
    · unfold allAxialCovec; rw [hvec i]
      let Xi : Native x := mfderiv 𝓘(ℝ, StereoCoordinates) ProductModel (C2GlobalSphereVolume.spacetimeStereo p) z
        (AnalyticGeometry.coordinateVector i)
      have hr := (globalInvariants_parameter_return P a x hx Xi 0).2.1
      change globalAngularMomentum P (parameter P a x) (mfderiv ProductModel ProductModel (parameter P a) x Xi) = _
      rw [hr]; unfold localAngularMomentum; rw [AnalyticGeometry.spacetimeStereo_basis_return]
    · unfold allCarterMat; rw [hvec i, hvec j]
      let Xi : Native x := mfderiv 𝓘(ℝ, StereoCoordinates) ProductModel (C2GlobalSphereVolume.spacetimeStereo p) z
        (AnalyticGeometry.coordinateVector i)
      let Xj : Native x := mfderiv 𝓘(ℝ, StereoCoordinates) ProductModel (C2GlobalSphereVolume.spacetimeStereo p) z
        (AnalyticGeometry.coordinateVector j)
      have hr := (globalInvariants_parameter_return P a x hx Xi Xj).2.2
      change globalCarterTensor P (parameter P a x)
        (mfderiv ProductModel ProductModel (parameter P a) x Xi)
        (mfderiv ProductModel ProductModel (parameter P a) x Xj) = _
      rw [hr]; unfold localCarter
      rw [AnalyticGeometry.spacetimeStereo_basis_return, AnalyticGeometry.spacetimeStereo_basis_return]
  -- Pull back AnalyticAt on StereoCoordinates via splitEquiv
  let z₀ : StereoCoordinates := splitEquiv u
  have hz₀ : C2GlobalSphereVolume.spacetimeStereo p z₀ ∈ domainSet P a := (allChart_target_iff P a p u).mp hu
  have hcomp_an : ∀ F : StereoCoordinates → ℝ, AnalyticAt ℝ F z₀ →
      AnalyticAt ℝ (fun v : E4 => F (splitEquiv v)) u :=
    fun F hF => hF.comp (f := fun v : E4 => splitEquiv v) (splitEquiv.toContinuousLinearMap.analyticAt u)
  have hcongr_an : ∀ (G : E4 → ℝ) (F : StereoCoordinates → ℝ),
      AnalyticAt ℝ F z₀ → (∀ v ∈ (allChart P a p).target, G v = F (splitEquiv v)) →
      AnalyticAt ℝ G u := by
    intro G F hF heq
    apply (hcomp_an F hF).congr
    filter_upwards [(allChart P a p).open_target.mem_nhds hu] with v hv
    exact (heq v hv).symm
  -- Common StereoCoordinates analytic building blocks at z₀
  have h0 : AnalyticAt ℝ (fun y : StereoCoordinates => y.1 0) z₀ :=
    ((angleProj 0).analyticAt _).comp analyticAt_fst
  have h1 : AnalyticAt ℝ (fun y : StereoCoordinates => y.1 1) z₀ :=
    ((angleProj 1).analyticAt _).comp analyticAt_fst
  have ha_inv : AnalyticAt ℝ (fun y : StereoCoordinates => C2GlobalSphere.ambientInverse p y.2) z₀ :=
    (C2KerrOuterBifurcation.ambientInverse_analytic p z₀.2).comp analyticAt_snd
  have hp2 : AnalyticAt ℝ (fun y : StereoCoordinates => (C2GlobalSphere.ambientInverse p y.2) 2) z₀ :=
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) 2).analyticAt _).comp ha_inv
  have hQ : AnalyticAt ℝ (fun y : StereoCoordinates => q ((chart p).symm y.2)) z₀ := by
    simpa only [q_eq, C2GlobalSphere.chart_inverse_ambient] using
      analyticAt_const.sub (hp2.pow 2)
  have hσ : ∀ i : Fin 4, AnalyticAt ℝ (fun y : StereoCoordinates =>
      C2KerrVaidya.stereoAxial p (C2KerrOuterBifurcation.angularBasis i) y.2) z₀ :=
    fun i => (C2KerrOuterBifurcation.stereoAxial_analytic p _ z₀.2).comp analyticAt_snd
  have hLam : AnalyticAt ℝ (fun y : StereoCoordinates => C2GlobalSphereVolume.lambda y.2) z₀ :=
    (C2KerrOuterBifurcation.lambda_analytic z₀.2).comp analyticAt_snd
  have hax_eq : ∀ (y : StereoCoordinates) (i : Fin 4),
      axial (C2GlobalSphereVolume.spacetimeStereo p y).2 (C2KerrVaidya.Null.stereoBasis p y.2 i).2 =
        C2KerrVaidya.stereoAxial p (C2KerrOuterBifurcation.angularBasis i) y.2 := fun _ _ => rfl
  have hrnd_eq : ∀ (y : StereoCoordinates) (i j : Fin 4),
      C2GlobalSphere.round (C2GlobalSphereVolume.spacetimeStereo p y).2
        (C2KerrVaidya.Null.stereoBasis p y.2 i).2 (C2KerrVaidya.Null.stereoBasis p y.2 j).2 =
      C2GlobalSphereVolume.lambda y.2 *
        inner ℝ (C2KerrOuterBifurcation.angularBasis i) (C2KerrOuterBifurcation.angularBasis j) :=
    fun y i j => intrinsic_stereographic_return p y.2 _ _
  have hst0 : ∀ (y : StereoCoordinates) (i : Fin 4), (C2KerrVaidya.Null.stereoBasis p y.2 i).1 0 = C2KerrVaidya.Null.basisVector i 0 := fun _ _ => rfl
  have hst1 : ∀ (y : StereoCoordinates) (i : Fin 4), (C2KerrVaidya.Null.stereoBasis p y.2 i).1 1 = C2KerrVaidya.Null.basisVector i 1 := fun _ _ => rfl
  have hsp1 : ∀ y : StereoCoordinates, (C2GlobalSphereVolume.spacetimeStereo p y).1 = y.1 := fun _ => rfl
  have hsp2 : ∀ y : StereoCoordinates, (C2GlobalSphereVolume.spacetimeStereo p y).2 = (chart p).symm y.2 := fun _ => rfl
  cases a with
  | ef c =>
    have hSig_pos : 0 < rhoSq P.a (C2GlobalSphereVolume.spacetimeStereo p z₀) := hz₀
    have hSig_an : AnalyticAt ℝ (fun y : StereoCoordinates => rhoSq P.a (C2GlobalSphereVolume.spacetimeStereo p y)) z₀ := by
      have heq : (fun y : StereoCoordinates => rhoSq P.a (C2GlobalSphereVolume.spacetimeStereo p y)) =
          fun y => (y.1 1) ^ 2 + P.a ^ 2 * ((C2GlobalSphere.ambientInverse p y.2) 2) ^ 2 := by
        funext y; simp [rhoSq, C2GlobalSphereVolume.spacetimeStereo, C2GlobalSphereVolume.stereo,
          C2GlobalSphere.chart_inverse_ambient]
      rw [heq]; exact (h1.pow 2).add (analyticAt_const.mul (hp2.pow 2))
    have hH_an : AnalyticAt ℝ (fun y : StereoCoordinates => kerrH P.M P.a (C2GlobalSphereVolume.spacetimeStereo p y)) z₀ :=
      ((analyticAt_const.mul h1).div hSig_an (ne_of_gt hSig_pos))
    have hD_an : AnalyticAt ℝ (fun y : StereoCoordinates => Delta P.M P.a (y.1 1)) z₀ := by
      unfold Delta; exact ((h1.pow 2).sub (analyticAt_const.mul h1)).add analyticAt_const
    have hth0_an : ∀ i : Fin 4, AnalyticAt ℝ (fun y : StereoCoordinates =>
        kerrTheta0Fiber P.a (C2GlobalSphereVolume.spacetimeStereo p y) (C2KerrVaidya.Null.stereoBasis p y.2 i)) z₀ := by
      intro i
      have heq : (fun y : StereoCoordinates => kerrTheta0Fiber P.a (C2GlobalSphereVolume.spacetimeStereo p y)
            (C2KerrVaidya.Null.stereoBasis p y.2 i)) =
          fun y => C2KerrVaidya.Null.basisVector i 0 -
            P.a * C2KerrVaidya.stereoAxial p (C2KerrOuterBifurcation.angularBasis i) y.2 := by
        funext y; unfold kerrTheta0Fiber; rw [hst0, hax_eq]
      rw [heq]; exact analyticAt_const.sub (analyticAt_const.mul (hσ i))
    have hth1_an : ∀ i : Fin 4, AnalyticAt ℝ (fun y : StereoCoordinates =>
        kerrTheta1Fiber (chartSign c) P.M P.a (C2GlobalSphereVolume.spacetimeStereo p y)
          (C2KerrVaidya.Null.stereoBasis p y.2 i)) z₀ := by
      intro i
      have heq : (fun y : StereoCoordinates => kerrTheta1Fiber (chartSign c) P.M P.a
            (C2GlobalSphereVolume.spacetimeStereo p y) (C2KerrVaidya.Null.stereoBasis p y.2 i)) =
          fun y => -(Delta P.M P.a (y.1 1) / (2 * rhoSq P.a (C2GlobalSphereVolume.spacetimeStereo p y))) *
            kerrTheta0Fiber P.a (C2GlobalSphereVolume.spacetimeStereo p y) (C2KerrVaidya.Null.stereoBasis p y.2 i) +
            chartSign c * C2KerrVaidya.Null.basisVector i 1 := by
        funext y; unfold kerrTheta1Fiber; rw [hsp1, hst1]; ring
      rw [heq]
      exact ((hD_an.div (analyticAt_const.mul hSig_an) (mul_ne_zero (by norm_num) (ne_of_gt hSig_pos))).neg.mul
        (hth0_an i)).add analyticAt_const
    refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
    · apply hcongr_an _ (fun y => fiberMetric P (.ef c) (C2GlobalSphereVolume.spacetimeStereo p y)
        (pieceStationaryFiber P (.ef c) _) (C2KerrVaidya.Null.stereoBasis p y.2 i)) ?_ (fun v hv => (hlocal v hv).1 i)
      have heq : (fun y : StereoCoordinates => fiberMetric P (.ef c) (C2GlobalSphereVolume.spacetimeStereo p y)
            (pieceStationaryFiber P (.ef c) _) (C2KerrVaidya.Null.stereoBasis p y.2 i)) =
          fun y => -(1 - kerrH P.M P.a (C2GlobalSphereVolume.spacetimeStereo p y)) * C2KerrVaidya.Null.basisVector i 0 +
            chartSign c * C2KerrVaidya.Null.basisVector i 1 -
            P.a * kerrH P.M P.a (C2GlobalSphereVolume.spacetimeStereo p y) *
              C2KerrVaidya.stereoAxial p (C2KerrOuterBifurcation.angularBasis i) y.2 := by
        funext y; unfold fiberMetric pieceStationaryFiber signedKerr
        simp only [angles, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_zero, C2GlobalSphere.round, Submodule.coe_zero, inner_zero_left, hst0, hst1, hax_eq]
        ring
      rw [heq]
      exact (((analyticAt_const.sub hH_an).neg.mul analyticAt_const).add analyticAt_const).sub
        ((analyticAt_const.mul hH_an).mul (hσ i))
    · apply hcongr_an _ (fun y => fiberMetric P (.ef c) (C2GlobalSphereVolume.spacetimeStereo p y)
        (pieceAxialFiber _) (C2KerrVaidya.Null.stereoBasis p y.2 i)) ?_ (fun v hv => (hlocal v hv).2.1 i)
      have heq : (fun y : StereoCoordinates => fiberMetric P (.ef c) (C2GlobalSphereVolume.spacetimeStereo p y)
            (pieceAxialFiber _) (C2KerrVaidya.Null.stereoBasis p y.2 i)) =
          fun y => -chartSign c * P.a * q ((chart p).symm y.2) * C2KerrVaidya.Null.basisVector i 1 -
            P.a * kerrH P.M P.a (C2GlobalSphereVolume.spacetimeStereo p y) * q ((chart p).symm y.2) *
              C2KerrVaidya.Null.basisVector i 0 +
            rhoSq P.a (C2GlobalSphereVolume.spacetimeStereo p y) *
              C2KerrVaidya.stereoAxial p (C2KerrOuterBifurcation.angularBasis i) y.2 +
            P.a ^ 2 * (1 + kerrH P.M P.a (C2GlobalSphereVolume.spacetimeStereo p y)) * q ((chart p).symm y.2) *
              C2KerrVaidya.stereoAxial p (C2KerrOuterBifurcation.angularBasis i) y.2 := by
        funext y; unfold fiberMetric pieceAxialFiber signedKerr
        simp only [hst0, hst1]
        have hz0 : ((0 : E2) 0) = 0 := rfl; have hz1 : ((0 : E2) 1) = 0 := rfl
        rw [hz0, hz1, round_axialVector, axial_axialVector, hax_eq, hsp2]
        ring
      rw [heq]
      exact ((((analyticAt_const.mul hQ).mul analyticAt_const).sub
        (((analyticAt_const.mul hH_an).mul hQ).mul analyticAt_const)).add
        (hSig_an.mul (hσ i))).add
        (((analyticAt_const.mul (analyticAt_const.add hH_an)).mul hQ).mul (hσ i))
    · apply hcongr_an _ (fun y => pieceCarterFiber P (.ef c) (C2GlobalSphereVolume.spacetimeStereo p y)
        (C2KerrVaidya.Null.stereoBasis p y.2 i) (C2KerrVaidya.Null.stereoBasis p y.2 j)) ?_ (fun v hv => (hlocal v hv).2.2 i j)
      have heq : (fun y : StereoCoordinates => pieceCarterFiber P (.ef c) (C2GlobalSphereVolume.spacetimeStereo p y)
            (C2KerrVaidya.Null.stereoBasis p y.2 i) (C2KerrVaidya.Null.stereoBasis p y.2 j)) =
          fun y => (y.1 1) ^ 2 * AnalyticGeometry.chartEntry (chartSign c) P.M P.a p y i j -
            rhoSq P.a (C2GlobalSphereVolume.spacetimeStereo p y) *
              (kerrTheta0Fiber P.a (C2GlobalSphereVolume.spacetimeStereo p y) (C2KerrVaidya.Null.stereoBasis p y.2 i) *
               kerrTheta1Fiber (chartSign c) P.M P.a (C2GlobalSphereVolume.spacetimeStereo p y) (C2KerrVaidya.Null.stereoBasis p y.2 j) +
               kerrTheta1Fiber (chartSign c) P.M P.a (C2GlobalSphereVolume.spacetimeStereo p y) (C2KerrVaidya.Null.stereoBasis p y.2 i) *
               kerrTheta0Fiber P.a (C2GlobalSphereVolume.spacetimeStereo p y) (C2KerrVaidya.Null.stereoBasis p y.2 j)) := by
        funext y; rfl
      rw [heq]
      exact ((h1.pow 2).mul (AnalyticGeometry.chartEntry_analytic (chartSign c) P.M P.a p z₀ hSig_pos i j)).sub
        (hSig_an.mul (((hth0_an i).mul (hth1_an j)).add ((hth1_an i).mul (hth0_an j))))
  | corner t =>
    have hb := (shrink_spec P t.1 (C2GlobalSphereVolume.spacetimeStereo p z₀) hz₀).1
    have hs_an : AnalyticAt ℝ (fun y : StereoCoordinates => -(y.1 0 * y.1 1)) z₀ := (h0.mul h1).neg
    have heta_an : ∀ i : Fin 4, AnalyticAt ℝ (fun y : StereoCoordinates => C2KerrOuterBifurcation.radialEta y i) z₀ :=
      fun i => (h1.mul analyticAt_const).sub (h0.mul analyticAt_const)
    cases ht : t.1
    · have hc : |-(z₀.1 0 * z₀.1 1)| < C2KerrOuterBifurcation.collarSize P := by
        dsimp only [C2KerrPuncturedCollarEmbeddings.baseCollar] at hb
        simp only [ht, if_false, Bool.false_eq_true] at hb
        exact C2KerrOuterEFCharts.subcollar_subset P hb
      have hr : AnalyticAt ℝ (fun y : StereoCoordinates => C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1))) z₀ :=
        (C2KerrOuterBifurcation.radius_collar P _ hc).2.2.comp
          (f := fun y : StereoCoordinates => -(y.1 0 * y.1 1)) hs_an
      have hE : AnalyticAt ℝ (fun y : StereoCoordinates => C2KerrOuterBifurcation.E P (C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1)))) z₀ :=
        (C2KerrOuterBifurcation.E_analytic P _ (C2KerrOuterBifurcation.radius_collar P _ hc).2.1).comp
          (f := fun y : StereoCoordinates => C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1))) hr
      have hpos := lt_trans (C2KerrOuterBifurcation.radii_positive P).1 (C2KerrOuterBifurcation.radius_collar P _ hc).2.1
      have hSig_ne := ne_of_gt (C2KerrOuterBifurcation.Sigma_positive P _ hpos ((chart p).symm z₀.2))
      have hE_ne := ne_of_gt (C2KerrOuterBifurcation.E_positive P (C2KerrOuterBifurcation.radius P (-(z₀.1 0 * z₀.1 1))))
      have hk_ne := ne_of_gt (C2KerrOuterBifurcation.kappa_positive P)
      have hS_an : AnalyticAt ℝ (fun y : StereoCoordinates =>
          C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1))) ((chart p).symm y.2)) z₀ := by
        simpa only [C2KerrOuterBifurcation.Sigma, C2GlobalSphere.chart_inverse_ambient] using
          (hr.pow 2).add (analyticAt_const.mul (hp2.pow 2))
      have hR_an : AnalyticAt ℝ (fun y : StereoCoordinates =>
          C2KerrOuterBifurcation.R P (C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1)))) z₀ := by
        simpa only [C2KerrOuterBifurcation.R] using (hr.pow 2).add analyticAt_const
      have hb1_an : AnalyticAt ℝ (fun y : StereoCoordinates =>
          C2KerrOuterBifurcation.b1 P (C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1)))) z₀ := by
        simpa only [C2KerrOuterBifurcation.b1] using analyticAt_const.mul (hr.add analyticAt_const)
      have hHH_an : AnalyticAt ℝ (fun y : StereoCoordinates =>
          C2KerrOuterBifurcation.HH P (C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1))) ((chart p).symm y.2)) z₀ :=
        (analyticAt_const.mul hr).div hS_an hSig_ne
      have hL_an : AnalyticAt ℝ (fun y : StereoCoordinates => C2KerrOuterBifurcation.L P ((chart p).symm y.2)) z₀ := by
        simpa only [C2KerrOuterBifurcation.L] using analyticAt_const.sub (analyticAt_const.mul hQ)
      have hcc_an : AnalyticAt ℝ (fun y : StereoCoordinates =>
          C2KerrOuterBifurcation.cc P (C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1))) ((chart p).symm y.2)) z₀ := by
        unfold C2KerrOuterBifurcation.cc C2KerrOuterBifurcation.W1
        exact ((((analyticAt_const.mul (hr.sub analyticAt_const)).mul hL_an).sub
          (hR_an.mul hb1_an)).div hS_an hSig_ne).div (analyticAt_const.mul hE) (mul_ne_zero (mul_ne_zero (by norm_num) hk_ne) hE_ne)
      have hax_an : ∀ i : Fin 4, AnalyticAt ℝ (fun y : StereoCoordinates =>
          fiberMetric P (.corner t) (C2GlobalSphereVolume.spacetimeStereo p y)
            (pieceAxialFiber _) (C2KerrVaidya.Null.stereoBasis p y.2 i)) z₀ := by
        intro i
        have heq : (fun y : StereoCoordinates => fiberMetric P (.corner t) (C2GlobalSphereVolume.spacetimeStereo p y)
              (pieceAxialFiber _) (C2KerrVaidya.Null.stereoBasis p y.2 i)) =
            fun y => C2KerrOuterBifurcation.cc P (C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1))) ((chart p).symm y.2) *
                (q ((chart p).symm y.2) * C2KerrOuterBifurcation.radialEta y i) +
              C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1))) ((chart p).symm y.2) *
                C2KerrVaidya.stereoAxial p (C2KerrOuterBifurcation.angularBasis i) y.2 +
              P.a ^ 2 * (1 + C2KerrOuterBifurcation.HH P (C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1))) ((chart p).symm y.2)) *
                q ((chart p).symm y.2) * C2KerrVaidya.stereoAxial p (C2KerrOuterBifurcation.angularBasis i) y.2 := by
          funext y; unfold fiberMetric pieceAxialFiber; simp only [ht, if_false, Bool.false_eq_true]
          unfold C2KerrOuterBifurcation.metric C2KerrOuterBifurcation.eta C2KerrOuterBifurcation.rr
            C2KerrOuterBifurcation.productS C2KerrOuterBifurcation.radialEta
          simp only [hsp1, hst0, hst1]
          have hz0 : ((0 : E2) 0) = 0 := rfl; have hz1 : ((0 : E2) 1) = 0 := rfl
          rw [hz0, hz1, round_axialVector, axial_axialVector, hax_eq, hsp2]
          ring
        rw [heq]
        exact ((hcc_an.mul (hQ.mul (heta_an i))).add (hS_an.mul (hσ i))).add
          (((analyticAt_const.mul (analyticAt_const.add hHH_an)).mul hQ).mul (hσ i))
      refine ⟨fun i => ?_, fun i => hcongr_an _ _ (hax_an i) (fun v hv => (hlocal v hv).2.1 i), fun i j => ?_⟩
      · apply hcongr_an _ (fun y => fiberMetric P (.corner t) (C2GlobalSphereVolume.spacetimeStereo p y)
          (pieceStationaryFiber P (.corner t) _) (C2KerrVaidya.Null.stereoBasis p y.2 i)) ?_ (fun v hv => (hlocal v hv).1 i)
        have heq : (fun y : StereoCoordinates => fiberMetric P (.corner t) (C2GlobalSphereVolume.spacetimeStereo p y)
              (pieceStationaryFiber P (.corner t) _) (C2KerrVaidya.Null.stereoBasis p y.2 i)) =
            fun y => (-C2KerrOuterBifurcation.kappa P * y.1 0) * C2KerrOuterBifurcation.chartEntry P p y 0 i +
              (C2KerrOuterBifurcation.kappa P * y.1 1) * C2KerrOuterBifurcation.chartEntry P p y 1 i -
              C2KerrOuterBifurcation.omega P *
                fiberMetric P (.corner t) (C2GlobalSphereVolume.spacetimeStereo p y)
                  (pieceAxialFiber _) (C2KerrVaidya.Null.stereoBasis p y.2 i) := by
          funext y
          let e0 : Fiber (C2GlobalSphereVolume.spacetimeStereo p y) := C2KerrVaidya.Null.stereoBasis p y.2 0
          let e1 : Fiber (C2GlobalSphereVolume.spacetimeStereo p y) := C2KerrVaidya.Null.stereoBasis p y.2 1
          have hdec : pieceStationaryFiber P (.corner t) (C2GlobalSphereVolume.spacetimeStereo p y) =
              (-C2KerrOuterBifurcation.kappa P * y.1 0) • e0 +
              (C2KerrOuterBifurcation.kappa P * y.1 1) • e1 +
              (-C2KerrOuterBifurcation.omega P) • pieceAxialFiber (C2GlobalSphereVolume.spacetimeStereo p y) := by
            apply Prod.ext
            · ext k; fin_cases k <;>
                simp [e0, e1, pieceStationaryFiber, pieceAxialFiber, ht, C2KerrVaidya.Null.stereoBasis,
                  C2KerrVaidya.Null.basisVector, angles, C2GlobalSphereVolume.spacetimeStereo]
            · apply Subtype.ext
              have hz : (!₂[(0 : ℝ), 0] : E2) = 0 := by ext k; fin_cases k <;> rfl
              simp [e0, e1, pieceStationaryFiber, pieceAxialFiber, ht, C2KerrVaidya.Null.stereoBasis,
                C2KerrVaidya.Null.basisVector, angles, C2GlobalSphereVolume.spacetimeStereo, hz]
          rw [hdec, fiberMetric_add_left, fiberMetric_add_left,
            fiberMetric_smul_left, fiberMetric_smul_left, fiberMetric_smul_left]
          simp only [e0, e1, fiberMetric, ht, if_false, Bool.false_eq_true, C2KerrOuterBifurcation.chartEntry]; ring
        rw [heq]
        exact (((analyticAt_const.mul h0).mul (C2KerrOuterBifurcation.chartEntry_analytic P p z₀ hc 0 i)).add
          ((analyticAt_const.mul h1).mul (C2KerrOuterBifurcation.chartEntry_analytic P p z₀ hc 1 i))).sub
          (analyticAt_const.mul (hax_an i))
      · apply hcongr_an _ (fun y => pieceCarterFiber P (.corner t) (C2GlobalSphereVolume.spacetimeStereo p y)
          (C2KerrVaidya.Null.stereoBasis p y.2 i) (C2KerrVaidya.Null.stereoBasis p y.2 j)) ?_ (fun v hv => (hlocal v hv).2.2 i j)
        have heq : (fun y : StereoCoordinates => pieceCarterFiber P (.corner t) (C2GlobalSphereVolume.spacetimeStereo p y)
              (C2KerrVaidya.Null.stereoBasis p y.2 i) (C2KerrVaidya.Null.stereoBasis p y.2 j)) =
            fun y => -(P.a ^ 2 * ((C2GlobalSphere.ambientInverse p y.2) 2) ^ 2) *
                C2KerrOuterBifurcation.chartEntry P p y i j +
              (C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1))) ((chart p).symm y.2)) ^ 2 *
                (C2GlobalSphereVolume.lambda y.2 * inner ℝ (C2KerrOuterBifurcation.angularBasis i) (C2KerrOuterBifurcation.angularBasis j)) +
              P.a ^ 2 * (C2KerrOuterBifurcation.R P (C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1))) +
                C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1))) ((chart p).symm y.2)) *
                C2KerrVaidya.stereoAxial p (C2KerrOuterBifurcation.angularBasis i) y.2 *
                C2KerrVaidya.stereoAxial p (C2KerrOuterBifurcation.angularBasis j) y.2 -
              (C2KerrOuterBifurcation.b1 P (C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1))) *
                C2KerrOuterBifurcation.R P (C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1))) /
                (2 * C2KerrOuterBifurcation.kappa P *
                  C2KerrOuterBifurcation.E P (C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1))))) *
                (C2KerrOuterBifurcation.radialEta y i * C2KerrVaidya.stereoAxial p (C2KerrOuterBifurcation.angularBasis j) y.2 +
                 C2KerrVaidya.stereoAxial p (C2KerrOuterBifurcation.angularBasis i) y.2 * C2KerrOuterBifurcation.radialEta y j) +
              ((C2KerrOuterBifurcation.b1 P (C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1)))) ^ 2 *
                q ((chart p).symm y.2) /
                (4 * (C2KerrOuterBifurcation.kappa P) ^ 2 *
                  (C2KerrOuterBifurcation.E P (C2KerrOuterBifurcation.radius P (-(y.1 0 * y.1 1)))) ^ 2)) *
                C2KerrOuterBifurcation.radialEta y i * C2KerrOuterBifurcation.radialEta y j := by
          funext y
          simp only [pieceCarterFiber, ht, if_false, Bool.false_eq_true, outerCornerCarterFiber,
            C2KerrOuterBifurcation.rr, C2KerrOuterBifurcation.productS,
            C2KerrOuterBifurcation.eta, C2KerrOuterBifurcation.radialEta,
            hsp1, hsp2, C2GlobalSphere.chart_inverse_ambient, hst0, hst1, hax_eq, hrnd_eq]
          rfl
        rw [heq]
        have hden1 : 2 * C2KerrOuterBifurcation.kappa P * C2KerrOuterBifurcation.E P (C2KerrOuterBifurcation.radius P (-(z₀.1 0 * z₀.1 1))) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hk_ne) hE_ne
        have hden2 : 4 * (C2KerrOuterBifurcation.kappa P) ^ 2 * (C2KerrOuterBifurcation.E P (C2KerrOuterBifurcation.radius P (-(z₀.1 0 * z₀.1 1)))) ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk_ne)) (pow_ne_zero 2 hE_ne)
        exact (((((analyticAt_const.mul (hp2.pow 2)).neg.mul (C2KerrOuterBifurcation.chartEntry_analytic P p z₀ hc i j)).add
          ((hS_an.pow 2).mul (hLam.mul analyticAt_const))).add
          (((analyticAt_const.mul (hR_an.add hS_an)).mul (hσ i)).mul (hσ j))).sub
          (((hb1_an.mul hR_an).div (analyticAt_const.mul hE) hden1).mul
            (((heta_an i).mul (hσ j)).add ((hσ i).mul (heta_an j))))).add
          ((((((hb1_an.pow 2).mul hQ).div (analyticAt_const.mul (hE.pow 2)) hden2)).mul (heta_an i)).mul (heta_an j))
    · have hc : |-(z₀.1 0 * z₀.1 1)| < C2KerrInnerBifurcation.collarSize P := by
        dsimp only [C2KerrPuncturedCollarEmbeddings.baseCollar] at hb
        simp only [ht, if_true] at hb
        exact C2KerrInnerEFCharts.subcollar_subset P hb
      have hr : AnalyticAt ℝ (fun y : StereoCoordinates => C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1))) z₀ :=
        (C2KerrInnerBifurcation.radius_collar P _ hc).2.2.comp
          (f := fun y : StereoCoordinates => -(y.1 0 * y.1 1)) hs_an
      have hE : AnalyticAt ℝ (fun y : StereoCoordinates => C2KerrInnerBifurcation.E P (C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1)))) z₀ :=
        (C2KerrInnerBifurcation.E_analytic P _ (C2KerrInnerBifurcation.radius_collar P _ hc).2.1).comp
          (f := fun y : StereoCoordinates => C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1))) hr
      have hpos := C2KerrInnerBifurcation.radius_positive_collar P _ hc
      have hSig_ne := ne_of_gt (C2KerrInnerBifurcation.Sigma_positive P _ hpos ((chart p).symm z₀.2))
      have hE_ne := ne_of_gt (C2KerrInnerBifurcation.E_positive P (C2KerrInnerBifurcation.radius P (-(z₀.1 0 * z₀.1 1))))
      have hk_ne := C2KerrInnerBifurcation.kappa_ne_zero P
      have hS_an : AnalyticAt ℝ (fun y : StereoCoordinates =>
          C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1))) ((chart p).symm y.2)) z₀ := by
        simpa only [C2KerrInnerBifurcation.Sigma, C2KerrOuterBifurcation.Sigma, C2GlobalSphere.chart_inverse_ambient] using
          (hr.pow 2).add (analyticAt_const.mul (hp2.pow 2))
      have hR_an : AnalyticAt ℝ (fun y : StereoCoordinates =>
          C2KerrInnerBifurcation.R P (C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1)))) z₀ := by
        simpa only [C2KerrInnerBifurcation.R, C2KerrOuterBifurcation.R] using (hr.pow 2).add analyticAt_const
      have hb1_an : AnalyticAt ℝ (fun y : StereoCoordinates =>
          C2KerrInnerBifurcation.b1 P (C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1)))) z₀ := by
        simpa only [C2KerrInnerBifurcation.b1] using analyticAt_const.mul (hr.add analyticAt_const)
      have hHH_an : AnalyticAt ℝ (fun y : StereoCoordinates =>
          C2KerrInnerBifurcation.HH P (C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1))) ((chart p).symm y.2)) z₀ :=
        (analyticAt_const.mul hr).div hS_an hSig_ne
      have hL_an : AnalyticAt ℝ (fun y : StereoCoordinates => C2KerrInnerBifurcation.L P ((chart p).symm y.2)) z₀ := by
        simpa only [C2KerrInnerBifurcation.L] using analyticAt_const.sub (analyticAt_const.mul hQ)
      have hcc_an : AnalyticAt ℝ (fun y : StereoCoordinates =>
          C2KerrInnerBifurcation.cc P (C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1))) ((chart p).symm y.2)) z₀ := by
        unfold C2KerrInnerBifurcation.cc C2KerrInnerBifurcation.W1
        exact ((((analyticAt_const.mul (hr.sub analyticAt_const)).mul hL_an).sub
          (hR_an.mul hb1_an)).div hS_an hSig_ne).div (analyticAt_const.mul hE) (mul_ne_zero (mul_ne_zero (by norm_num) hk_ne) hE_ne)
      have hax_an : ∀ i : Fin 4, AnalyticAt ℝ (fun y : StereoCoordinates =>
          fiberMetric P (.corner t) (C2GlobalSphereVolume.spacetimeStereo p y)
            (pieceAxialFiber _) (C2KerrVaidya.Null.stereoBasis p y.2 i)) z₀ := by
        intro i
        have heq : (fun y : StereoCoordinates => fiberMetric P (.corner t) (C2GlobalSphereVolume.spacetimeStereo p y)
              (pieceAxialFiber _) (C2KerrVaidya.Null.stereoBasis p y.2 i)) =
            fun y => C2KerrInnerBifurcation.cc P (C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1))) ((chart p).symm y.2) *
                (q ((chart p).symm y.2) * C2KerrOuterBifurcation.radialEta y i) +
              C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1))) ((chart p).symm y.2) *
                C2KerrVaidya.stereoAxial p (C2KerrOuterBifurcation.angularBasis i) y.2 +
              P.a ^ 2 * (1 + C2KerrInnerBifurcation.HH P (C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1))) ((chart p).symm y.2)) *
                q ((chart p).symm y.2) * C2KerrVaidya.stereoAxial p (C2KerrOuterBifurcation.angularBasis i) y.2 := by
          funext y; unfold fiberMetric pieceAxialFiber; simp only [ht, if_true]
          unfold C2KerrInnerBifurcation.metric C2KerrInnerBifurcation.eta C2KerrInnerBifurcation.rr
            C2KerrInnerBifurcation.productS C2KerrOuterBifurcation.radialEta
          simp only [hsp1, hst0, hst1]
          have hz0 : ((0 : E2) 0) = 0 := rfl; have hz1 : ((0 : E2) 1) = 0 := rfl
          rw [hz0, hz1, round_axialVector, axial_axialVector, hax_eq, hsp2]
          ring
        rw [heq]
        exact ((hcc_an.mul (hQ.mul (heta_an i))).add (hS_an.mul (hσ i))).add
          (((analyticAt_const.mul (analyticAt_const.add hHH_an)).mul hQ).mul (hσ i))
      refine ⟨fun i => ?_, fun i => hcongr_an _ _ (hax_an i) (fun v hv => (hlocal v hv).2.1 i), fun i j => ?_⟩
      · apply hcongr_an _ (fun y => fiberMetric P (.corner t) (C2GlobalSphereVolume.spacetimeStereo p y)
          (pieceStationaryFiber P (.corner t) _) (C2KerrVaidya.Null.stereoBasis p y.2 i)) ?_ (fun v hv => (hlocal v hv).1 i)
        have heq : (fun y : StereoCoordinates => fiberMetric P (.corner t) (C2GlobalSphereVolume.spacetimeStereo p y)
              (pieceStationaryFiber P (.corner t) _) (C2KerrVaidya.Null.stereoBasis p y.2 i)) =
            fun y => (-C2KerrInnerBifurcation.kappa P * y.1 0) * C2KerrInnerBifurcation.chartEntry P p y 0 i +
              (C2KerrInnerBifurcation.kappa P * y.1 1) * C2KerrInnerBifurcation.chartEntry P p y 1 i -
              C2KerrInnerBifurcation.omega P *
                fiberMetric P (.corner t) (C2GlobalSphereVolume.spacetimeStereo p y)
                  (pieceAxialFiber _) (C2KerrVaidya.Null.stereoBasis p y.2 i) := by
          funext y
          let e0 : Fiber (C2GlobalSphereVolume.spacetimeStereo p y) := C2KerrVaidya.Null.stereoBasis p y.2 0
          let e1 : Fiber (C2GlobalSphereVolume.spacetimeStereo p y) := C2KerrVaidya.Null.stereoBasis p y.2 1
          have hdec : pieceStationaryFiber P (.corner t) (C2GlobalSphereVolume.spacetimeStereo p y) =
              (-C2KerrInnerBifurcation.kappa P * y.1 0) • e0 +
              (C2KerrInnerBifurcation.kappa P * y.1 1) • e1 +
              (-C2KerrInnerBifurcation.omega P) • pieceAxialFiber (C2GlobalSphereVolume.spacetimeStereo p y) := by
            apply Prod.ext
            · ext k; fin_cases k <;>
                simp [e0, e1, pieceStationaryFiber, pieceAxialFiber, ht, C2KerrVaidya.Null.stereoBasis,
                  C2KerrVaidya.Null.basisVector, angles, C2GlobalSphereVolume.spacetimeStereo]
            · apply Subtype.ext
              have hz : (!₂[(0 : ℝ), 0] : E2) = 0 := by ext k; fin_cases k <;> rfl
              simp [e0, e1, pieceStationaryFiber, pieceAxialFiber, ht, C2KerrVaidya.Null.stereoBasis,
                C2KerrVaidya.Null.basisVector, angles, C2GlobalSphereVolume.spacetimeStereo, hz]
          rw [hdec, fiberMetric_add_left, fiberMetric_add_left,
            fiberMetric_smul_left, fiberMetric_smul_left, fiberMetric_smul_left]
          simp only [e0, e1, fiberMetric, ht, if_true, C2KerrInnerBifurcation.chartEntry]; ring
        rw [heq]
        exact (((analyticAt_const.mul h0).mul (C2KerrInnerBifurcation.chartEntry_analytic P p z₀ hc 0 i)).add
          ((analyticAt_const.mul h1).mul (C2KerrInnerBifurcation.chartEntry_analytic P p z₀ hc 1 i))).sub
          (analyticAt_const.mul (hax_an i))
      · apply hcongr_an _ (fun y => pieceCarterFiber P (.corner t) (C2GlobalSphereVolume.spacetimeStereo p y)
          (C2KerrVaidya.Null.stereoBasis p y.2 i) (C2KerrVaidya.Null.stereoBasis p y.2 j)) ?_ (fun v hv => (hlocal v hv).2.2 i j)
        have heq : (fun y : StereoCoordinates => pieceCarterFiber P (.corner t) (C2GlobalSphereVolume.spacetimeStereo p y)
              (C2KerrVaidya.Null.stereoBasis p y.2 i) (C2KerrVaidya.Null.stereoBasis p y.2 j)) =
            fun y => -(P.a ^ 2 * ((C2GlobalSphere.ambientInverse p y.2) 2) ^ 2) *
                C2KerrInnerBifurcation.chartEntry P p y i j +
              (C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1))) ((chart p).symm y.2)) ^ 2 *
                (C2GlobalSphereVolume.lambda y.2 * inner ℝ (C2KerrOuterBifurcation.angularBasis i) (C2KerrOuterBifurcation.angularBasis j)) +
              P.a ^ 2 * (C2KerrInnerBifurcation.R P (C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1))) +
                C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1))) ((chart p).symm y.2)) *
                C2KerrVaidya.stereoAxial p (C2KerrOuterBifurcation.angularBasis i) y.2 *
                C2KerrVaidya.stereoAxial p (C2KerrOuterBifurcation.angularBasis j) y.2 -
              (C2KerrInnerBifurcation.b1 P (C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1))) *
                C2KerrInnerBifurcation.R P (C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1))) /
                (2 * C2KerrInnerBifurcation.kappa P *
                  C2KerrInnerBifurcation.E P (C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1))))) *
                (C2KerrOuterBifurcation.radialEta y i * C2KerrVaidya.stereoAxial p (C2KerrOuterBifurcation.angularBasis j) y.2 +
                 C2KerrVaidya.stereoAxial p (C2KerrOuterBifurcation.angularBasis i) y.2 * C2KerrOuterBifurcation.radialEta y j) +
              ((C2KerrInnerBifurcation.b1 P (C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1)))) ^ 2 *
                q ((chart p).symm y.2) /
                (4 * (C2KerrInnerBifurcation.kappa P) ^ 2 *
                  (C2KerrInnerBifurcation.E P (C2KerrInnerBifurcation.radius P (-(y.1 0 * y.1 1)))) ^ 2)) *
                C2KerrOuterBifurcation.radialEta y i * C2KerrOuterBifurcation.radialEta y j := by
          funext y
          simp only [pieceCarterFiber, ht, if_true, innerCornerCarterFiber,
            C2KerrInnerBifurcation.rr, C2KerrInnerBifurcation.productS,
            C2KerrInnerBifurcation.eta, C2KerrOuterBifurcation.radialEta,
            hsp1, hsp2, C2GlobalSphere.chart_inverse_ambient, hst0, hst1, hax_eq, hrnd_eq]
          rfl
        rw [heq]
        have hden1 : 2 * C2KerrInnerBifurcation.kappa P * C2KerrInnerBifurcation.E P (C2KerrInnerBifurcation.radius P (-(z₀.1 0 * z₀.1 1))) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hk_ne) hE_ne
        have hden2 : 4 * (C2KerrInnerBifurcation.kappa P) ^ 2 * (C2KerrInnerBifurcation.E P (C2KerrInnerBifurcation.radius P (-(z₀.1 0 * z₀.1 1)))) ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk_ne)) (pow_ne_zero 2 hE_ne)
        exact (((((analyticAt_const.mul (hp2.pow 2)).neg.mul (C2KerrInnerBifurcation.chartEntry_analytic P p z₀ hc i j)).add
          ((hS_an.pow 2).mul (hLam.mul analyticAt_const))).add
          (((analyticAt_const.mul (hR_an.add hS_an)).mul (hσ i)).mul (hσ j))).sub
          (((hb1_an.mul hR_an).div (analyticAt_const.mul hE) hden1).mul
            (((heta_an i).mul (hσ j)).add ((hσ i).mul (heta_an j))))).add
          ((((((hb1_an.pow 2).mul hQ).div (analyticAt_const.mul (hE.pow 2)) hden2)).mul (heta_an i)).mul (heta_an j))

/-- Covariant derivative `∇_μ ξ_ν` of a covector `ξ` with respect to `allChristoffel P a p`. -/
def allCovDerivCovec (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    (ξ : E4 → Fin 4 → ℝ) (u : E4) (μ ν : Fin 4) : ℝ :=
  coordinateD (fun v => ξ v ν) u μ - ∑ lam, allChristoffel P a p u lam μ ν * ξ u lam

/-- Covariant derivative `∇_ρ K_{μ ν}` of `allCarterMat` with respect to `allChristoffel P a p`. -/
def allCovDerivCarter (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    (u : E4) (ρ μ ν : Fin 4) : ℝ :=
  coordinateD (fun v => allCarterMat P a p v μ ν) u ρ -
    ∑ lam, allChristoffel P a p u lam ρ μ * allCarterMat P a p u lam ν -
    ∑ lam, allChristoffel P a p u lam ρ ν * allCarterMat P a p u μ lam

private lemma allChart_killing_at_nonpolar_ef (P : C2KerrCornerAttachment.Parameters)
    (a : Piece) (p : Sphere) (u : E4) (c' : Chart) (y : E4)
    (hu : u ∈ (allChart P a p).target) (hy : y ∈ eulerRegularSet P) (hsn : Real.sin (y 2) ≠ 0)
    (heq : allParameter P a p u = attachedEuler P c' y) :
    (∀ μ ν, allCovDerivCovec P a p (allStationaryCovec P a p) u μ ν +
            allCovDerivCovec P a p (allStationaryCovec P a p) u ν μ = 0) ∧
    (∀ μ ν, allCovDerivCovec P a p (allAxialCovec P a p) u μ ν +
            allCovDerivCovec P a p (allAxialCovec P a p) u ν μ = 0) ∧
    (∀ ρ μ ν, allCovDerivCarter P a p u ρ μ ν + allCovDerivCarter P a p u μ ν ρ +
              allCovDerivCarter P a p u ν ρ μ = 0) := by
  have hS : 0 < kerrSigmaVal P.a y := (eulerRegularSet_formula P y).mp hy
  have hs := chartSign_square c'
  obtain ⟨hφy, hφ_ω, hcomp_ev, hmatch⟩ := allChart_nonpolar_ef_isometry P a p u c' y hu hy hsn heq
  let φ : E4 → E4 := allChart P a p ∘ attachedEuler P c'
  have hφy' : φ y = u := hφy
  let J : Fin 4 → Fin 4 → ℝ := fun i μ => (fderiv ℝ φ y (coordinateVector μ)) i
  have hg₁ : ∀ i j, ContDiffAt ℝ 2 (fun z => fullMetric (chartSign c') P.M P.a z i j) y :=
    fun i j => fullMetric_contDiffAt (chartSign c') P.M P.a y hS i j
  have hg₂ : ∀ i j, ContDiffAt ℝ 2 (fun v => entry P a p v i j) (φ y) := by
    rw [hφy']; exact fun i j => ((entry_analyticAt P a p u hu i j).contDiffAt (n := ω)).of_le (by simp)
  have hdet₁ : (Matrix.of (fullMetric (chartSign c') P.M P.a y)).det ≠ 0 := by
    rw [fullMetric_det_formula (chartSign c') P.M P.a y hs hS]
    exact neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero (ne_of_gt hS) hsn))
  have hdet₂ : (Matrix.of (entry P a p (φ y))).det ≠ 0 := by rw [hφy']; exact entry_det_ne_zero P a p u hu
  have hdetJ : (Matrix.of J).det ≠ 0 := by
    have hprod : Matrix.of (fullMetric (chartSign c') P.M P.a y) =
        (Matrix.of J).transpose * Matrix.of (entry P a p u) * Matrix.of J := by
      ext σ lam; rw [Matrix.of_apply, hmatch.self_of_nhds σ lam, hφy]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, J, Finset.sum_mul]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    intro h0; apply hdet₁
    rw [hprod, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, mul_zero]
  obtain ⟨hpb_cov, hpb_sym2⟩ := covDeriv_pullback_of_isometry
    (fullMetric_symmetric (chartSign c') P.M P.a) (entry_symmetric P a p)
    hg₁ hg₂ hdet₁ hdet₂ (hφ_ω.of_le (by simp)) hmatch
  have hchr_eq : ∀ lam ρ μ, coordChristoffelOf (fullMetric (chartSign c') P.M P.a) y lam ρ μ =
      kerrChristoffel (chartSign c') P.M P.a y lam ρ μ := by
    intro lam ρ μ
    have hinv : ∀ σ, mat4Inv (fullMetric (chartSign c') P.M P.a y) lam σ =
        kerrFullInverse (chartSign c') P.M P.a y lam σ := by
      have hmul : Matrix.of (fullMetric (chartSign c') P.M P.a y) *
          Matrix.of (kerrFullInverse (chartSign c') P.M P.a y) = 1 :=
        fullMetric_mul_kerrFullInverse (chartSign c') P.M P.a y hs hS hsn
      have heqM : (Matrix.of (fullMetric (chartSign c') P.M P.a y))⁻¹ =
          Matrix.of (kerrFullInverse (chartSign c') P.M P.a y) := by
        calc
          _ = (Matrix.of (fullMetric (chartSign c') P.M P.a y))⁻¹ *
                (Matrix.of (fullMetric (chartSign c') P.M P.a y) *
                  Matrix.of (kerrFullInverse (chartSign c') P.M P.a y)) := by rw [hmul, Matrix.mul_one]
          _ = _ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet₁), Matrix.one_mul]
      intro σ; exact congrFun (congrFun heqM lam) σ
    unfold coordChristoffelOf
    rw [kerrChristoffel_eq_raised_actualFirstKind (chartSign c') P.M P.a y hs hS hsn lam ρ μ]
    apply Finset.sum_congr rfl; intro σ _; rw [hinv σ]; rfl
  -- Pullback of ξ, ψ, K near y
  have hsrc : attachedEuler P c' y ∈ (allChart P a p).source := by
    rw [← heq]; simpa only [allChart_inverse] using (allChart P a p).map_target hu
  have hreg_ev : ∀ᶠ z in 𝓝 y, z ∈ eulerRegularSet P := (eulerRegularSet_open P).mem_nhds hy
  have hsrc_ev : ∀ᶠ z in 𝓝 y, attachedEuler P c' z ∈ (allChart P a p).source :=
    ((attachedEuler_analyticAt P c' y hy).continuousAt).eventually ((allChart P a p).open_source.mem_nhds hsrc)
  have hcongr_E : ∀ (z₁ z₂ : Attached P), z₁ = z₂ → ∀ V : E2 × E2, globalEnergy P z₁ V = globalEnergy P z₂ V := by
    rintro z₁ _ rfl V; rfl
  have hcongr_L : ∀ (z₁ z₂ : Attached P), z₁ = z₂ → ∀ V : E2 × E2, globalAngularMomentum P z₁ V = globalAngularMomentum P z₂ V := by
    rintro z₁ _ rfl V; rfl
  have hcongr_K : ∀ (z₁ z₂ : Attached P), z₁ = z₂ → ∀ V W : E2 × E2, globalCarterTensor P z₁ V W = globalCarterTensor P z₂ V W := by
    rintro z₁ _ rfl V W; rfl
  have hpull : ∀ᶠ z in 𝓝 y,
      (∀ μ, fullMetric (chartSign c') P.M P.a z 0 μ =
        ∑ i, allStationaryCovec P a p (φ z) i * (fderiv ℝ φ z (coordinateVector μ)) i) ∧
      (∀ μ, fullMetric (chartSign c') P.M P.a z 3 μ =
        ∑ i, allAxialCovec P a p (φ z) i * (fderiv ℝ φ z (coordinateVector μ)) i) ∧
      (∀ μ ν, carterCoordTensor (chartSign c') P.M P.a z μ ν =
        ∑ i, ∑ j, allCarterMat P a p (φ z) i j *
          (fderiv ℝ φ z (coordinateVector μ)) i * (fderiv ℝ φ z (coordinateVector ν)) j) := by
    filter_upwards [hreg_ev, hsrc_ev, hcomp_ev.eventually_nhds] with z hz hzsrc hcev
    have hztgt : φ z ∈ (allChart P a p).target := (allChart P a p).map_source hzsrc
    have hinv : allParameter P a p (φ z) = attachedEuler P c' z := hcev.self_of_nhds
    have hSz : 0 < kerrSigmaVal P.a z := (eulerRegularSet_formula P z).mp hz
    have hmd_φ : MDifferentiableAt CoordinateModel CoordinateModel φ z :=
      (((allChart_analyticAt P a p (attachedEuler P c' z) hzsrc).comp z
        (attachedEuler_analyticAt P c' z hz)).mdifferentiableAt (by simp))
    have hmd_p : MDifferentiableAt CoordinateModel ProductModel (allParameter P a p) (φ z) :=
      (allParameter_analyticAt P a p (φ z) hztgt).mdifferentiableAt (by simp)
    have hcev' : (allParameter P a p ∘ φ) =ᶠ[𝓝 z] attachedEuler P c' := hcev
    have hmf := Filter.EventuallyEq.mfderiv_eq (I := CoordinateModel) (I' := ProductModel) hcev'
    have heq_f : ∀ dir : E4,
        allDerivativeEquiv P a p (φ z) hztgt (fderiv ℝ φ z dir) =
          mfderiv CoordinateModel ProductModel (attachedEuler P c') z dir := by
      intro dir
      have hmf_φ : mfderiv CoordinateModel CoordinateModel φ z dir = fderiv ℝ φ z dir := by
        change mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) φ z dir = fderiv ℝ φ z dir
        rw [mfderiv_eq_fderiv]; rfl
      rw [allDerivativeEquiv_apply, ← hmf_φ, ← mfderiv_comp_apply z hmd_p hmd_φ dir, hmf]; rfl
    have hAE_d : ∀ dir : E4,
        mfderiv CoordinateModel ProductModel (attachedEuler P c') z dir =
        mfderiv ProductModel ProductModel (parameter P (.ef c')) (EulerPoint z)
          (mfderiv CoordinateModel NativeModel EulerPoint z dir) := by
      intro dir
      exact mfderiv_comp_apply z
        ((parameter_analyticAt P (.ef c') (EulerPoint z) (by rw [parameter_source]; exact hz)).mdifferentiableAt (by simp))
        (EulerPoint_analytic.contMDiffAt.mdifferentiableAt (by simp)) dir
    have hpar_inv := globalInvariants_ef_return P c' (EulerPoint z) hz
    refine ⟨fun μ => ?_, fun μ => ?_, fun μ ν => ?_⟩
    · have hp := (allInvariants_pairing P a p (φ z) hztgt (fderiv ℝ φ z (coordinateVector μ)) 0).1
      rw [heq_f, hcongr_E _ _ hinv, hAE_d] at hp
      change globalEnergy P (parameter P (.ef c') (EulerPoint z)) _ = _ at hp
      have hef := (hpar_inv (mfderiv CoordinateModel NativeModel EulerPoint z (coordinateVector μ)) 0).1
      rw [EulerPoint_actual_tangent] at hef
      rw [← neg_neg (∑ i, allStationaryCovec P a p (φ z) i * (fderiv ℝ φ z (coordinateVector μ)) i), ← hp, hef]
      unfold kerrEnergyFiber; rw [neg_neg]
      have hv0 : (angles 1 0, (0 : Tangent (EulerPoint z).2)) = EulerTangent z (coordinateVector 0) := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [angles, EulerTangent, coordinateVector]
        · apply Subtype.ext
          have hz0 : angles (coordinateVector (0 : Fin 4) 2) (coordinateVector (0 : Fin 4) 3) = 0 := by
            ext i; fin_cases i <;> simp [angles, coordinateVector]
          change (0 : E3) = (eulerTangentMap (angles (z 2) (z 3))
            (angles (coordinateVector (0 : Fin 4) 2) (coordinateVector (0 : Fin 4) 3)) : E3)
          rw [hz0, map_zero]; rfl
      rw [hv0, C2KerrRingCurvature.actual_Euler_metric_return, ← C2KerrRingCurvature.fullMetric_pairing]
      have h1 : ∀ i, (∑ j, fullMetric (chartSign c') P.M P.a z i j * coordinateVector 0 i * coordinateVector μ j) =
          fullMetric (chartSign c') P.M P.a z i μ * coordinateVector 0 i := fun i => by simp [coordinateVector]
      simp_rw [h1]; simp [coordinateVector]
    · have hp := (allInvariants_pairing P a p (φ z) hztgt (fderiv ℝ φ z (coordinateVector μ)) 0).2.1
      rw [heq_f, hcongr_L _ _ hinv, hAE_d] at hp
      change globalAngularMomentum P (parameter P (.ef c') (EulerPoint z)) _ = _ at hp
      have hef := (hpar_inv (mfderiv CoordinateModel NativeModel EulerPoint z (coordinateVector μ)) 0).2.1
      rw [EulerPoint_actual_tangent] at hef
      rw [← hp, hef]; unfold kerrAngularMomentumFiber
      have hφ0 : ((0 : E2), axialVector (EulerPoint z).2) = EulerTangent z (coordinateVector 3) := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [angles, EulerTangent, coordinateVector]
        · apply Subtype.ext
          change (axialVector (eulerMap (angles (z 2) (z 3))) : E3) =
            (eulerTangentMap (angles (z 2) (z 3))
              (angles (coordinateVector (3 : Fin 4) 2) (coordinateVector (3 : Fin 4) 3)) : E3)
          ext i; fin_cases i <;>
            simp [axialVector, eulerMap, eulerAmbient, eulerTangentMap, eulerDerivative_apply,
              vec3, angles, coordinateVector]
      rw [hφ0, C2KerrRingCurvature.actual_Euler_metric_return, ← C2KerrRingCurvature.fullMetric_pairing]
      have h1 : ∀ i, (∑ j, fullMetric (chartSign c') P.M P.a z i j * coordinateVector 3 i * coordinateVector μ j) =
          fullMetric (chartSign c') P.M P.a z i μ * coordinateVector 3 i := fun i => by simp [coordinateVector]
      simp_rw [h1]; simp [coordinateVector]
    · have hp := (allInvariants_pairing P a p (φ z) hztgt
        (fderiv ℝ φ z (coordinateVector μ)) (fderiv ℝ φ z (coordinateVector ν))).2.2
      rw [heq_f, heq_f, hcongr_K _ _ hinv, hAE_d, hAE_d] at hp
      change globalCarterTensor P (parameter P (.ef c') (EulerPoint z)) _ _ = _ at hp
      have hef := (hpar_inv (mfderiv CoordinateModel NativeModel EulerPoint z (coordinateVector μ))
        (mfderiv CoordinateModel NativeModel EulerPoint z (coordinateVector ν))).2.2
      rw [EulerPoint_actual_tangent, EulerPoint_actual_tangent] at hef
      rw [← hp, hef, ← carterCoordTensor_eq_fiber (chartSign c') P.M P.a z
        (coordinateVector μ) (coordinateVector ν) hSz]
      have h1 : ∀ i, (∑ j, carterCoordTensor (chartSign c') P.M P.a z i j * coordinateVector μ i * coordinateVector ν j) =
          carterCoordTensor (chartSign c') P.M P.a z i ν * coordinateVector μ i := fun i => by simp [coordinateVector]
      simp_rw [h1]; simp [coordinateVector]
  have han := allInvariants_analyticAt P a p u hu
  refine ⟨?_, ?_, ?_⟩
  · apply invert_J2 hdetJ (fun i j => allCovDerivCovec P a p (allStationaryCovec P a p) u i j +
      allCovDerivCovec P a p (allStationaryCovec P a p) u j i)
    intro ρ μ
    have hpb := hpb_cov (fun z k => fullMetric (chartSign c') P.M P.a z 0 k) (allStationaryCovec P a p)
      (by rw [hφy']; exact fun i => (han.1 i).differentiableAt) (hpull.mono fun z hz => hz.1)
    have h1 := hpb ρ μ; have h2 := hpb μ ρ
    rw [hφy'] at h1 h2
    have hkil := kerr_killing_vector_equations (chartSign c') P.M P.a y hs hS hsn 0 (Or.inl rfl) ρ μ
    unfold covDerivCoordCovector at hkil
    simp_rw [hchr_eq] at h1 h2
    have hsum :
        (∑ i, ∑ j, (allCovDerivCovec P a p (allStationaryCovec P a p) u i j +
          allCovDerivCovec P a p (allStationaryCovec P a p) u j i) * J i ρ * J j μ) =
        (∑ i, ∑ j, allCovDerivCovec P a p (allStationaryCovec P a p) u i j * J i ρ * J j μ) +
        (∑ i, ∑ j, allCovDerivCovec P a p (allStationaryCovec P a p) u i j * J i μ * J j ρ) := by
      simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    rw [hsum]; unfold allCovDerivCovec allChristoffel; rw [← h1, ← h2]; exact hkil
  · apply invert_J2 hdetJ (fun i j => allCovDerivCovec P a p (allAxialCovec P a p) u i j +
      allCovDerivCovec P a p (allAxialCovec P a p) u j i)
    intro ρ μ
    have hpb := hpb_cov (fun z k => fullMetric (chartSign c') P.M P.a z 3 k) (allAxialCovec P a p)
      (by rw [hφy']; exact fun i => (han.2.1 i).differentiableAt) (hpull.mono fun z hz => hz.2.1)
    have h1 := hpb ρ μ; have h2 := hpb μ ρ
    rw [hφy'] at h1 h2
    have hkil := kerr_killing_vector_equations (chartSign c') P.M P.a y hs hS hsn 3 (Or.inr rfl) ρ μ
    unfold covDerivCoordCovector at hkil
    simp_rw [hchr_eq] at h1 h2
    have hsum :
        (∑ i, ∑ j, (allCovDerivCovec P a p (allAxialCovec P a p) u i j +
          allCovDerivCovec P a p (allAxialCovec P a p) u j i) * J i ρ * J j μ) =
        (∑ i, ∑ j, allCovDerivCovec P a p (allAxialCovec P a p) u i j * J i ρ * J j μ) +
        (∑ i, ∑ j, allCovDerivCovec P a p (allAxialCovec P a p) u i j * J i μ * J j ρ) := by
      simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    rw [hsum]; unfold allCovDerivCovec allChristoffel; rw [← h1, ← h2]; exact hkil
  · apply invert_J3 hdetJ (fun i j k => allCovDerivCarter P a p u i j k + allCovDerivCarter P a p u j k i +
      allCovDerivCarter P a p u k i j)
    intro ρ μ ν
    have hpb := hpb_sym2 (carterCoordTensor (chartSign c') P.M P.a) (allCarterMat P a p)
      (by rw [hφy']; exact fun i j => (han.2.2 i j).differentiableAt) (hpull.mono fun z hz => hz.2.2)
    have h1 := hpb ρ μ ν; have h2 := hpb μ ν ρ; have h3 := hpb ν ρ μ
    rw [hφy'] at h1 h2 h3
    have hkil := carter_killing_tensor_equation (chartSign c') P.M P.a y hs hS hsn ρ μ ν
    unfold covDerivCarter at hkil
    simp_rw [hchr_eq] at h1 h2 h3
    have hsum :
        (∑ i, ∑ j, ∑ k, (allCovDerivCarter P a p u i j k + allCovDerivCarter P a p u j k i +
          allCovDerivCarter P a p u k i j) * J i ρ * J j μ * J k ν) =
        (∑ i, ∑ j, ∑ k, allCovDerivCarter P a p u i j k * J i ρ * J j μ * J k ν) +
        (∑ i, ∑ j, ∑ k, allCovDerivCarter P a p u i j k * J i μ * J j ν * J k ρ) +
        (∑ i, ∑ j, ∑ k, allCovDerivCarter P a p u i j k * J i ν * J j ρ * J k μ) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hs2 : (∑ i, ∑ j, ∑ k, allCovDerivCarter P a p u j k i * J i ρ * J j μ * J k ν) =
          ∑ i, ∑ j, ∑ k, allCovDerivCarter P a p u i j k * J i μ * J j ν * J k ρ := by
        calc
          ∑ i, ∑ j, ∑ k, allCovDerivCarter P a p u j k i * J i ρ * J j μ * J k ν
            = ∑ j, ∑ i, ∑ k, _ := Finset.sum_comm
          _ = ∑ j, ∑ k, ∑ i, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := by apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro k _; ring
      have hs3 : (∑ i, ∑ j, ∑ k, allCovDerivCarter P a p u k i j * J i ρ * J j μ * J k ν) =
          ∑ i, ∑ j, ∑ k, allCovDerivCarter P a p u i j k * J i ν * J j ρ * J k μ := by
        calc
          ∑ i, ∑ j, ∑ k, allCovDerivCarter P a p u k i j * J i ρ * J j μ * J k ν
            = ∑ i, ∑ k, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ k, ∑ i, ∑ j, _ := Finset.sum_comm
          _ = _ := by apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro k _; ring
      rw [hs2, hs3]
    rw [hsum]; unfold allCovDerivCarter allChristoffel; rw [← h1, ← h2, ← h3]; exact hkil

/-- **All-Chart Killing Vector Equations on ALL of `Attached P` (Poles and Corner Spheres Included):**
At EVERY point `u ∈ (allChart P a p).target` (every EF chart, both poles, and all outer/inner
Kruskal bifurcation corner spheres), both stationary `allStationaryCovec` and axial `allAxialCovec`
obey the exact Levi-Civita Killing vector equations `∇_μ ξ_ν + ∇_ν ξ_μ = 0` and `∇_μ ψ_ν + ∇_ν ψ_μ = 0`. -/
theorem allChart_killing_vector_equations (P : C2KerrCornerAttachment.Parameters)
    (a : Piece) (p : Sphere) (u : E4) (hu : u ∈ (allChart P a p).target) (μ ν : Fin 4) :
    allCovDerivCovec P a p (allStationaryCovec P a p) u μ ν +
      allCovDerivCovec P a p (allStationaryCovec P a p) u ν μ = 0 ∧
    allCovDerivCovec P a p (allAxialCovec P a p) u μ ν +
      allCovDerivCovec P a p (allAxialCovec P a p) u ν μ = 0 := by
  obtain ⟨useq, c', y, hlim, htgt, hnp⟩ := exists_seq_nonpolar_ef_in_allChart P a p u hu
  have han := allInvariants_analyticAt P a p u hu
  have hg : ∀ i j, ContDiffAt ℝ 2 (fun v => entry P a p v i j) u :=
    fun i j => ((entry_analyticAt P a p u hu i j).contDiffAt (n := ω)).of_le (by simp)
  have hchr_c : ∀ lam α β, ContinuousAt (fun v => allChristoffel P a p v lam α β) u := by
    intro lam α β; unfold allChristoffel coordChristoffelOf
    refine continuousAt_finset_sum' _ fun σ _ =>
      ((mat4Inv_contDiffAt hg (entry_det_ne_zero P a p u hu) lam σ).continuousAt).mul ?_
    exact ((((coordinateD_contDiffAt_of_contDiffAt (k := 1) (hg σ β) α).continuousAt).add
      ((coordinateD_contDiffAt_of_contDiffAt (k := 1) (hg σ α) β).continuousAt)).sub
      ((coordinateD_contDiffAt_of_contDiffAt (k := 1) (hg α β) σ).continuousAt)).div_const 2
  have hcov_c : ∀ (ξ : E4 → Fin 4 → ℝ), (∀ i, AnalyticAt ℝ (fun v => ξ v i) u) →
      ∀ α β, ContinuousAt (fun v => allCovDerivCovec P a p ξ v α β) u := by
    intro ξ hξ α β; unfold allCovDerivCovec
    exact ((coordinateD_contDiffAt_of_contDiffAt (k := 1) (((hξ β).contDiffAt (n := ω)).of_le (by simp)) α).continuousAt).sub
      (continuousAt_finset_sum' _ fun lam _ => (hchr_c lam α β).mul (hξ lam).continuousAt)
  constructor
  · have hc := ((hcov_c _ han.1 μ ν).add (hcov_c _ han.1 ν μ)).tendsto.comp hlim
    have hz : ∀ n, allCovDerivCovec P a p (allStationaryCovec P a p) (useq n) μ ν +
        allCovDerivCovec P a p (allStationaryCovec P a p) (useq n) ν μ = 0 := fun n =>
      (allChart_killing_at_nonpolar_ef P a p (useq n) c' (y n) (htgt n) (hnp n).1 (hnp n).2.1 (hnp n).2.2).1 μ ν
    exact tendsto_nhds_unique hc (tendsto_const_nhds.congr fun n => (hz n).symm)
  · have hc := ((hcov_c _ han.2.1 μ ν).add (hcov_c _ han.2.1 ν μ)).tendsto.comp hlim
    have hz : ∀ n, allCovDerivCovec P a p (allAxialCovec P a p) (useq n) μ ν +
        allCovDerivCovec P a p (allAxialCovec P a p) (useq n) ν μ = 0 := fun n =>
      (allChart_killing_at_nonpolar_ef P a p (useq n) c' (y n) (htgt n) (hnp n).1 (hnp n).2.1 (hnp n).2.2).2.1 μ ν
    exact tendsto_nhds_unique hc (tendsto_const_nhds.congr fun n => (hz n).symm)

/-- **All-Chart Carter Killing Tensor Equation on ALL of `Attached P` (Poles and Corner Spheres Included):**
At EVERY point `u ∈ (allChart P a p).target` (every EF chart, both poles, and all outer/inner
Kruskal bifurcation corner spheres), `allCarterMat` obeys `∇_ρ K_{μ ν} + ∇_μ K_{ν ρ} + ∇_ν K_{ρ μ} = 0`. -/
theorem allChart_carter_killing_tensor_equation (P : C2KerrCornerAttachment.Parameters)
    (a : Piece) (p : Sphere) (u : E4) (hu : u ∈ (allChart P a p).target) (ρ μ ν : Fin 4) :
    allCovDerivCarter P a p u ρ μ ν + allCovDerivCarter P a p u μ ν ρ +
      allCovDerivCarter P a p u ν ρ μ = 0 := by
  obtain ⟨useq, c', y, hlim, htgt, hnp⟩ := exists_seq_nonpolar_ef_in_allChart P a p u hu
  have han := allInvariants_analyticAt P a p u hu
  have hg : ∀ i j, ContDiffAt ℝ 2 (fun v => entry P a p v i j) u :=
    fun i j => ((entry_analyticAt P a p u hu i j).contDiffAt (n := ω)).of_le (by simp)
  have hchr_c : ∀ lam α β, ContinuousAt (fun v => allChristoffel P a p v lam α β) u := by
    intro lam α β; unfold allChristoffel coordChristoffelOf
    refine continuousAt_finset_sum' _ fun σ _ =>
      ((mat4Inv_contDiffAt hg (entry_det_ne_zero P a p u hu) lam σ).continuousAt).mul ?_
    exact ((((coordinateD_contDiffAt_of_contDiffAt (k := 1) (hg σ β) α).continuousAt).add
      ((coordinateD_contDiffAt_of_contDiffAt (k := 1) (hg σ α) β).continuousAt)).sub
      ((coordinateD_contDiffAt_of_contDiffAt (k := 1) (hg α β) σ).continuousAt)).div_const 2
  have hcov_c : ∀ α β γ, ContinuousAt (fun v => allCovDerivCarter P a p v α β γ) u := by
    intro α β γ; unfold allCovDerivCarter
    exact (((coordinateD_contDiffAt_of_contDiffAt (k := 1)
        (((han.2.2 β γ).contDiffAt (n := ω)).of_le (by simp)) α).continuousAt).sub
      (continuousAt_finset_sum' _ fun lam _ => (hchr_c lam α β).mul (han.2.2 lam γ).continuousAt)).sub
      (continuousAt_finset_sum' _ fun lam _ => (hchr_c lam α γ).mul (han.2.2 β lam).continuousAt)
  have hc := (((hcov_c ρ μ ν).add (hcov_c μ ν ρ)).add (hcov_c ν ρ μ)).tendsto.comp hlim
  have hz : ∀ n, allCovDerivCarter P a p (useq n) ρ μ ν + allCovDerivCarter P a p (useq n) μ ν ρ +
      allCovDerivCarter P a p (useq n) ν ρ μ = 0 := fun n =>
    (allChart_killing_at_nonpolar_ef P a p (useq n) c' (y n) (htgt n) (hnp n).1 (hnp n).2.1 (hnp n).2.2).2.2 ρ μ ν
  exact tendsto_nhds_unique hc (tendsto_const_nhds.congr fun n => (hz n).symm)

/-! ##### Unconditional Global 5-Invariant Conservation, Global Carter Radial Law, & Unconditional `hFirstExit` Return -/

/-- **Unconditional Global 5-Invariant Conservation at Every Interior Point of ANY `IsKerrGeodesic`:**
For ANY `IsKerrGeodesic P γ τ₀ T` on `Attached P` (NO single-chart lift hypothesis, NO `sin θ ≠ 0`
hypothesis; axis-confined geodesics and corner-sphere crossings are ALL included!) and EVERY
`τ ∈ (τ₀, T)`, all five global intrinsic invariants `(μ, E, L_z, K_c, Q)` have vanishing derivative
(`HasDerivAt ... 0 τ` and `deriv ... τ = 0`). -/
theorem isKerrGeodesic_all_invariants_deriv_eq_zero (P : C2KerrCornerAttachment.Parameters)
    {γ : ℝ → Attached P} {τ₀ T : ℝ} (hgeo : IsKerrGeodesic P γ τ₀ T)
    (τ : ℝ) (hτ : τ ∈ Ioo τ₀ T) :
    let γ' : ∀ t, GlobalNative P (γ t) := fun t => mfderiv 𝓘(ℝ, ℝ) ProductModel γ t 1
    (HasDerivAt (fun t => globalMassShell P (γ t) (γ' t)) 0 τ ∧
      deriv (fun t => globalMassShell P (γ t) (γ' t)) τ = 0) ∧
    (HasDerivAt (fun t => globalEnergy P (γ t) (γ' t)) 0 τ ∧
      deriv (fun t => globalEnergy P (γ t) (γ' t)) τ = 0) ∧
    (HasDerivAt (fun t => globalAngularMomentum P (γ t) (γ' t)) 0 τ ∧
      deriv (fun t => globalAngularMomentum P (γ t) (γ' t)) τ = 0) ∧
    (HasDerivAt (fun t => globalCarterConstant P (γ t) (γ' t)) 0 τ ∧
      deriv (fun t => globalCarterConstant P (γ t) (γ' t)) τ = 0) ∧
    (HasDerivAt (fun t => globalCarterQ P (γ t) (γ' t)) 0 τ ∧
      deriv (fun t => globalCarterQ P (γ t) (γ' t)) τ = 0) := by
  intro γ'
  obtain ⟨a, p, u₀, hu₀, hq₀⟩ := all_point_parameter_cover P (γ τ)
  have hmem : γ τ ∈ (allChart P a p).source := by
    rw [← hq₀]; simpa only [allChart_inverse] using (allChart P a p).map_target hu₀
  let u : ℝ → E4 := fun t => allChart P a p (γ t)
  have hγ_c2 : ContMDiffAt 𝓘(ℝ, ℝ) ProductModel 2 γ τ := hgeo.2.1.contMDiffAt (isOpen_Ioo.mem_nhds hτ)
  have hu_c2 : ContDiffAt ℝ 2 u τ :=
    (((allChart_analyticAt P a p (γ τ) hmem).of_le (by simp)).comp τ hγ_c2).contDiffAt
  have hu1 : HasDerivAt u (deriv u τ) τ := (hu_c2.differentiableAt (by simp)).hasDerivAt
  have hu2 : HasDerivAt (deriv u) (deriv (deriv u) τ) τ := (contDiffAt_two_deriv_differentiableAt hu_c2).hasDerivAt
  have hgt : u τ ∈ (allChart P a p).target := (allChart P a p).map_source hmem
  have hdet := entry_det_ne_zero P a p (u τ) hgt
  -- Express γ' in allDerivativeEquiv near τ, giving local eventuallyEq for all 4 base invariants
  have hopen : ∀ᶠ t in 𝓝 τ, γ t ∈ (allChart P a p).source :=
    hγ_c2.continuousAt.eventually ((allChart P a p).open_source.mem_nhds hmem)
  have hγ_diff_ev : ∀ᶠ t in 𝓝 τ, MDifferentiableAt 𝓘(ℝ, ℝ) ProductModel γ t := by
    filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht
    exact (hgeo.2.1.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp)
  have hloc_ev : ∀ᶠ t in 𝓝 τ,
      globalMassShell P (γ t) (γ' t) = -(∑ i, ∑ j, entry P a p (u t) i j * deriv u t i * deriv u t j) ∧
      globalEnergy P (γ t) (γ' t) = -(∑ i, allStationaryCovec P a p (u t) i * deriv u t i) ∧
      globalAngularMomentum P (γ t) (γ' t) = ∑ i, allAxialCovec P a p (u t) i * deriv u t i ∧
      globalCarterConstant P (γ t) (γ' t) = ∑ i, ∑ j, allCarterMat P a p (u t) i j * deriv u t i * deriv u t j := by
    filter_upwards [hopen, hγ_diff_ev] with t ht hdt
    have hut : u t ∈ (allChart P a p).target := (allChart P a p).map_source ht
    have hinv : allParameter P a p (u t) = γ t := by
      simpa only [allChart_inverse] using (allChart P a p).left_inv ht
    have hcomp : allParameter P a p ∘ u =ᶠ[𝓝 t] γ := by
      filter_upwards [hdt.continuousAt.eventually ((allChart P a p).open_source.mem_nhds ht)] with s hs
      simpa only [allChart_inverse] using (allChart P a p).left_inv hs
    have hdu_md : MDifferentiableAt 𝓘(ℝ, ℝ) CoordinateModel u t :=
      ((allChart_analyticAt P a p (γ t) ht).mdifferentiableAt (by simp)).comp t hdt
    have hmp_md : MDifferentiableAt CoordinateModel ProductModel (allParameter P a p) (u t) :=
      (allParameter_analyticAt P a p (u t) hut).mdifferentiableAt (by simp)
    have hmf := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := ProductModel) hcomp
    have htan : allDerivativeEquiv P a p (u t) hut (deriv u t) = γ' t := by
      have hmf_u : mfderiv 𝓘(ℝ, ℝ) CoordinateModel u t 1 = deriv u t := by
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) u t 1 = deriv u t
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ u t (1 : ℝ) = deriv u t
        exact fderiv_apply_one_eq_deriv
      rw [allDerivativeEquiv_apply, ← hmf_u, ← mfderiv_comp_apply t hmp_md hdu_md (1 : ℝ), hmf]; rfl
    have hpair := allInvariants_pairing P a p (u t) hut (deriv u t) (deriv u t)
    have hmet := actual_metric_return P a p (u t) hut (deriv u t) (deriv u t)
    have hcg : ∀ (z₁ z₂ : Attached P), z₁ = z₂ → ∀ V : E2 × E2,
        (globalMassShell P z₁ V = globalMassShell P z₂ V ∧
         globalEnergy P z₁ V = globalEnergy P z₂ V ∧
         globalAngularMomentum P z₁ V = globalAngularMomentum P z₂ V ∧
         globalCarterConstant P z₁ V = globalCarterConstant P z₂ V) := by
      rintro z₁ _ rfl V; exact ⟨rfl, rfl, rfl, rfl⟩
    have hc := hcg _ _ hinv (γ' t)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hc.1]; unfold globalMassShell; rw [← htan, hmet]
    · rw [← hc.2.1, ← htan]; exact hpair.1
    · rw [← hc.2.2.1, ← htan]; exact hpair.2.1
    · rw [← hc.2.2.2]; unfold globalCarterConstant; rw [← htan]; exact hpair.2.2
  -- Extract the Christoffel geodesic ODE u''^lam + ∑ μ ν, allChristoffel lam μ ν u'^μ u'^ν = 0
  have hode := hgeo.2.2 τ hτ a p hmem
  have hgeo_first : ∀ σ : Fin 4,
      ∑ j, entry P a p (u τ) σ j * deriv (deriv u) τ j +
        ∑ b, ∑ d, firstKind P a p (u τ) σ b d * deriv u τ b * deriv u τ d = 0 := by
    intro σ
    have hpair0 := congrArg
      (fun V => metric P (allParameter P a p (u τ)) V (allDerivativeEquiv P a p (u τ) hgt (coordinateVector σ))) hode
    change metricBilin P _ (_ + _) _ = metricBilin P _ 0 _ at hpair0
    simp only [map_add, map_zero, LinearMap.add_apply, LinearMap.zero_apply] at hpair0
    change metric P _ _ _ + metric P _ _ _ = 0 at hpair0
    have ht1 : metric P (allParameter P a p (u τ))
        (allDerivativeEquiv P a p (u τ) hgt (deriv (deriv u) τ))
        (allDerivativeEquiv P a p (u τ) hgt (coordinateVector σ)) =
        ∑ j, entry P a p (u τ) σ j * deriv (deriv u) τ j := by
      rw [actual_metric_return P a p (u τ) hgt]
      simp only [coordinateVector, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      apply Finset.sum_congr rfl; intro j _; rw [entry_symmetric P a p _ j σ]
    have ht2 : metric P (allParameter P a p (u τ))
        (correction P a p (u τ) hgt (deriv u τ) (deriv u τ))
        (allDerivativeEquiv P a p (u τ) hgt (coordinateVector σ)) =
        ∑ b, ∑ d, firstKind P a p (u τ) σ b d * deriv u τ b * deriv u τ d := by
      unfold correction
      have hbil : ∀ (z : Attached P) (s : Finset (Fin 4)) (f : Fin 4 → GlobalNative P z)
          (Z : GlobalNative P z), metric P z (∑ k ∈ s, f k) Z = ∑ k ∈ s, metric P z (f k) Z := by
        intro z s f Z; change metricBilin P z (∑ k ∈ s, f k) Z = _; simp [map_sum, LinearMap.sum_apply]
      rw [hbil]; apply Finset.sum_congr rfl; intro b _
      rw [hbil]; apply Finset.sum_congr rfl; intro d _
      have hsm : metric P _ ((deriv u τ b * deriv u τ d) • nativeCoefficient P a p (u τ) hgt b d)
            (allDerivativeEquiv P a p (u τ) hgt (coordinateVector σ)) =
          (deriv u τ b * deriv u τ d) *
          metric P _ (nativeCoefficient P a p (u τ) hgt b d)
            (allDerivativeEquiv P a p (u τ) hgt (coordinateVector σ)) := by
        change metricBilin P _ (_ • _) _ = _; simp [smul_eq_mul]
      rw [hsm, nativeCoefficient_pairing]
      simp only [coordinateVector, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
    rw [ht1, ht2] at hpair0; exact hpair0
  have hchr : ∀ lam : Fin 4,
      deriv (deriv u) τ lam = -(∑ b, ∑ d, allChristoffel P a p (u τ) lam b d * deriv u τ b * deriv u τ d) := by
    intro lam
    have hfk : ∀ σ b d, firstKind P a p (u τ) σ b d =
        (coordinateD (fun v => entry P a p v σ d) (u τ) b +
         coordinateD (fun v => entry P a p v σ b) (u τ) d -
         coordinateD (fun v => entry P a p v b d) (u τ) σ) / 2 := by
      intro σ b d; unfold firstKind
      have hd := fun i j k => C2KerrNativeFieldMetricCompatibility.coordinateD_fderiv
        (fun v => entry P a p v i j) (u τ) (entry_analyticAt P a p (u τ) hgt i j).differentiableAt k
      rw [hd σ d b, hd σ b d, hd b d σ]
    have hsum0 := Finset.sum_eq_zero fun σ (_ : σ ∈ Finset.univ) =>
      show mat4Inv (entry P a p (u τ)) lam σ *
        (∑ j, entry P a p (u τ) σ j * deriv (deriv u) τ j +
         ∑ b, ∑ d, firstKind P a p (u τ) σ b d * deriv u τ b * deriv u τ d) = 0 by rw [hgeo_first σ, mul_zero]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hsum0
    have h1 : (∑ σ, ∑ j, mat4Inv (entry P a p (u τ)) lam σ * (entry P a p (u τ) σ j * deriv (deriv u) τ j)) =
        deriv (deriv u) τ lam := by
      rw [Finset.sum_comm]
      have hs : ∀ j, (∑ σ, mat4Inv (entry P a p (u τ)) lam σ * (entry P a p (u τ) σ j * deriv (deriv u) τ j)) =
          (if lam = j then 1 else 0) * deriv (deriv u) τ j := by
        intro j; rw [← mat4Inv_mul hdet lam j, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro σ _; ring
      simp_rw [hs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h2 : (∑ σ, ∑ b, ∑ d, mat4Inv (entry P a p (u τ)) lam σ * (firstKind P a p (u τ) σ b d * deriv u τ b * deriv u τ d)) =
        ∑ b, ∑ d, allChristoffel P a p (u τ) lam b d * deriv u τ b * deriv u τ d := by
      unfold allChristoffel coordChristoffelOf
      simp_rw [← hfk]
      calc
        ∑ σ, ∑ b, ∑ d, mat4Inv (entry P a p (u τ)) lam σ * (firstKind P a p (u τ) σ b d * deriv u τ b * deriv u τ d)
          = ∑ b, ∑ σ, ∑ d, _ := Finset.sum_comm
        _ = ∑ b, ∑ d, ∑ σ, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro d _
            rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro σ _; ring
    rw [h1, h2] at hsum0; linarith
  have han := allInvariants_analyticAt P a p (u τ) hgt
  -- Helper for covector conservation along u
  have hcovec_cons : ∀ (ξ : E4 → Fin 4 → ℝ),
      (∀ i, AnalyticAt ℝ (fun v => ξ v i) (u τ)) →
      (∀ μ ν, allCovDerivCovec P a p ξ (u τ) μ ν + allCovDerivCovec P a p ξ (u τ) ν μ = 0) →
      HasDerivAt (fun t => ∑ i, ξ (u t) i * deriv u t i) 0 τ := by
    intro ξ hξ hkil
    have hd : HasDerivAt (fun t => ∑ i, ξ (u t) i * deriv u t i)
        (∑ i, ((∑ ρ, coordinateD (fun v => ξ v i) (u τ) ρ * deriv u τ ρ) * deriv u τ i +
               ξ (u τ) i * deriv (deriv u) τ i)) τ := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have h1 : HasDerivAt (fun t => ξ (u t) i)
          (∑ ρ, coordinateD (fun v => ξ v i) (u τ) ρ * deriv u τ ρ) τ := by
        have hcomp := (hξ i).differentiableAt.hasFDerivAt.comp_hasDerivAt τ hu1
        refine hcomp.congr_deriv ?_
        rw [fderiv_apply_eq_sum_coords]
        apply Finset.sum_congr rfl; intro ρ _
        rw [C2KerrNativeFieldMetricCompatibility.coordinateD_fderiv _ (u τ) (hξ i).differentiableAt ρ]
      exact h1.fun_mul (hasDerivAt_coord hu2 i)
    refine hd.congr_deriv ?_
    simp_rw [hchr, mul_neg, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hre : (∑ i, ∑ ρ, coordinateD (fun v => ξ v i) (u τ) ρ * deriv u τ ρ * deriv u τ i) +
        -(∑ lam, ∑ ρ, ∑ i, ξ (u τ) lam * (allChristoffel P a p (u τ) lam ρ i * deriv u τ ρ * deriv u τ i)) =
        ∑ ρ, ∑ i, allCovDerivCovec P a p ξ (u τ) ρ i * deriv u τ ρ * deriv u τ i := by
      unfold allCovDerivCovec
      have h1 : (∑ i, ∑ ρ, coordinateD (fun v => ξ v i) (u τ) ρ * deriv u τ ρ * deriv u τ i) =
          ∑ ρ, ∑ i, coordinateD (fun v => ξ v i) (u τ) ρ * deriv u τ ρ * deriv u τ i := Finset.sum_comm
      have h2 : (∑ lam, ∑ ρ, ∑ i, ξ (u τ) lam * (allChristoffel P a p (u τ) lam ρ i * deriv u τ ρ * deriv u τ i)) =
          ∑ ρ, ∑ i, (∑ lam, allChristoffel P a p (u τ) lam ρ i * ξ (u τ) lam) * deriv u τ ρ * deriv u τ i := by
        calc
          ∑ lam, ∑ ρ, ∑ i, ξ (u τ) lam * (allChristoffel P a p (u τ) lam ρ i * deriv u τ ρ * deriv u τ i)
            = ∑ ρ, ∑ lam, ∑ i, _ := Finset.sum_comm
          _ = ∑ ρ, ∑ i, ∑ lam, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro ρ _; apply Finset.sum_congr rfl; intro i _
              rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro lam _; ring
      rw [h1, h2]
      simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    rw [hre]
    have hsym : (∑ ρ, ∑ i, allCovDerivCovec P a p ξ (u τ) ρ i * deriv u τ ρ * deriv u τ i) =
        ∑ ρ, ∑ i, allCovDerivCovec P a p ξ (u τ) i ρ * deriv u τ ρ * deriv u τ i := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ρ _; apply Finset.sum_congr rfl; intro i _; ring
    have h2s : 2 * (∑ ρ, ∑ i, allCovDerivCovec P a p ξ (u τ) ρ i * deriv u τ ρ * deriv u τ i) =
        ∑ ρ, ∑ i, (allCovDerivCovec P a p ξ (u τ) ρ i + allCovDerivCovec P a p ξ (u τ) i ρ) *
          deriv u τ ρ * deriv u τ i := by
      calc
        2 * (∑ ρ, ∑ i, allCovDerivCovec P a p ξ (u τ) ρ i * deriv u τ ρ * deriv u τ i)
          = (∑ ρ, ∑ i, allCovDerivCovec P a p ξ (u τ) ρ i * deriv u τ ρ * deriv u τ i) +
            (∑ ρ, ∑ i, allCovDerivCovec P a p ξ (u τ) i ρ * deriv u τ ρ * deriv u τ i) := by rw [← hsym]; ring
        _ = _ := by simp_rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro ρ _; apply Finset.sum_congr rfl; intro i _; ring
    have hz : (∑ ρ, ∑ i, (allCovDerivCovec P a p ξ (u τ) ρ i + allCovDerivCovec P a p ξ (u τ) i ρ) *
        deriv u τ ρ * deriv u τ i) = 0 :=
      Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun i _ => by rw [hkil ρ i]; ring
    linarith
  -- Mass-shell HasDerivAt 0
  have hμ : HasDerivAt (fun t => globalMassShell P (γ t) (γ' t)) 0 τ := by
    have hd : DifferentiableAt ℝ (fun t => -(∑ i, ∑ j, entry P a p (u t) i j * deriv u t i * deriv u t j)) τ := by
      refine DifferentiableAt.neg (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_)
      exact (((entry_analyticAt P a p (u τ) hgt i j).differentiableAt.comp τ hu1.differentiableAt).mul
        (hasDerivAt_coord hu2 i).differentiableAt).mul (hasDerivAt_coord hu2 j).differentiableAt
    have hd_γ : DifferentiableAt ℝ (fun t => globalMassShell P (γ t) (γ' t)) τ :=
      hd.congr_of_eventuallyEq (hloc_ev.mono fun t ht => ht.1)
    have hval := isKerrGeodesic_massShell_deriv_eq_zero P hgeo τ hτ
    exact hval ▸ hd_γ.hasDerivAt
  -- Energy HasDerivAt 0
  have hE : HasDerivAt (fun t => globalEnergy P (γ t) (γ' t)) 0 τ := by
    have h1 := (hcovec_cons (allStationaryCovec P a p) han.1
      (fun μ ν => (allChart_killing_vector_equations P a p (u τ) hgt μ ν).1)).fun_neg
    exact (h1.congr_deriv (by ring)).congr_of_eventuallyEq (hloc_ev.mono fun t ht => ht.2.1)
  -- Angular momentum HasDerivAt 0
  have hL : HasDerivAt (fun t => globalAngularMomentum P (γ t) (γ' t)) 0 τ := by
    have h1 := hcovec_cons (allAxialCovec P a p) han.2.1
      (fun μ ν => (allChart_killing_vector_equations P a p (u τ) hgt μ ν).2)
    exact h1.congr_of_eventuallyEq (hloc_ev.mono fun t ht => ht.2.2.1)
  -- Carter constant HasDerivAt 0
  have hK : HasDerivAt (fun t => globalCarterConstant P (γ t) (γ' t)) 0 τ := by
    have hd : HasDerivAt (fun t => ∑ i, ∑ j, allCarterMat P a p (u t) i j * deriv u t i * deriv u t j)
        (∑ i, ∑ j, (((∑ ρ, coordinateD (fun v => allCarterMat P a p v i j) (u τ) ρ * deriv u τ ρ) * deriv u τ i +
                     allCarterMat P a p (u τ) i j * deriv (deriv u) τ i) * deriv u τ j +
                    allCarterMat P a p (u τ) i j * deriv u τ i * deriv (deriv u) τ j)) τ := by
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      have h1 : HasDerivAt (fun t => allCarterMat P a p (u t) i j)
          (∑ ρ, coordinateD (fun v => allCarterMat P a p v i j) (u τ) ρ * deriv u τ ρ) τ := by
        have hcomp := (han.2.2 i j).differentiableAt.hasFDerivAt.comp_hasDerivAt τ hu1
        refine hcomp.congr_deriv ?_
        rw [fderiv_apply_eq_sum_coords]
        apply Finset.sum_congr rfl; intro ρ _
        rw [C2KerrNativeFieldMetricCompatibility.coordinateD_fderiv _ (u τ) (han.2.2 i j).differentiableAt ρ]
      exact (h1.fun_mul (hasDerivAt_coord hu2 i)).fun_mul (hasDerivAt_coord hu2 j)
    have hval : (∑ i, ∑ j, (((∑ ρ, coordinateD (fun v => allCarterMat P a p v i j) (u τ) ρ * deriv u τ ρ) * deriv u τ i +
                     allCarterMat P a p (u τ) i j * deriv (deriv u) τ i) * deriv u τ j +
                    allCarterMat P a p (u τ) i j * deriv u τ i * deriv (deriv u) τ j)) = 0 := by
      have hcov :
          (∑ i, ∑ j, (((∑ ρ, coordinateD (fun v => allCarterMat P a p v i j) (u τ) ρ * deriv u τ ρ) * deriv u τ i +
                       allCarterMat P a p (u τ) i j * deriv (deriv u) τ i) * deriv u τ j +
                      allCarterMat P a p (u τ) i j * deriv u τ i * deriv (deriv u) τ j)) =
          ∑ ρ, ∑ i, ∑ j, allCovDerivCarter P a p (u τ) ρ i j * deriv u τ ρ * deriv u τ i * deriv u τ j := by
        simp_rw [hchr, add_mul, mul_neg, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        unfold allCovDerivCarter
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
        have h1 : (∑ i, ∑ j, ∑ ρ, coordinateD (fun v => allCarterMat P a p v i j) (u τ) ρ *
              deriv u τ ρ * deriv u τ i * deriv u τ j) =
            ∑ ρ, ∑ i, ∑ j, coordinateD (fun v => allCarterMat P a p v i j) (u τ) ρ *
              deriv u τ ρ * deriv u τ i * deriv u τ j := by
          calc
            _ = ∑ i, ∑ ρ, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ ρ, ∑ i, ∑ j, _ := Finset.sum_comm
        have h2 : (∑ i, ∑ j, ∑ ρ, ∑ b, allCarterMat P a p (u τ) i j *
              (allChristoffel P a p (u τ) i ρ b * deriv u τ ρ * deriv u τ b) * deriv u τ j) =
            ∑ ρ, ∑ i, ∑ j, ∑ lam, allChristoffel P a p (u τ) lam ρ i * allCarterMat P a p (u τ) lam j *
              deriv u τ ρ * deriv u τ i * deriv u τ j := by
          calc
            _ = ∑ i, ∑ ρ, ∑ j, ∑ b, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ ρ, ∑ i, ∑ j, ∑ b, _ := Finset.sum_comm
            _ = ∑ ρ, ∑ i, ∑ b, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ ρ, ∑ b, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ ρ, ∑ b, ∑ j, ∑ i, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := by apply Finset.sum_congr rfl; intro ρ _; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro lam _; ring
        have h3 : (∑ i, ∑ j, ∑ ρ, ∑ b, allCarterMat P a p (u τ) i j * deriv u τ i *
              (allChristoffel P a p (u τ) j ρ b * deriv u τ ρ * deriv u τ b)) =
            ∑ ρ, ∑ i, ∑ j, ∑ lam, allChristoffel P a p (u τ) lam ρ j * allCarterMat P a p (u τ) i lam *
              deriv u τ ρ * deriv u τ i * deriv u τ j := by
          calc
            _ = ∑ i, ∑ ρ, ∑ j, ∑ b, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ ρ, ∑ i, ∑ j, ∑ b, _ := Finset.sum_comm
            _ = ∑ ρ, ∑ i, ∑ b, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := by apply Finset.sum_congr rfl; intro ρ _; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro lam _; ring
        rw [h1, h2, h3]; ring
      rw [hcov]
      have hc2 : (∑ ρ, ∑ i, ∑ j, allCovDerivCarter P a p (u τ) ρ i j * deriv u τ ρ * deriv u τ i * deriv u τ j) =
          ∑ ρ, ∑ i, ∑ j, allCovDerivCarter P a p (u τ) i j ρ * deriv u τ ρ * deriv u τ i * deriv u τ j := by
        calc
          _ = ∑ ρ, ∑ j, ∑ i, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j, ∑ ρ, ∑ i, _ := Finset.sum_comm
          _ = _ := by apply Finset.sum_congr rfl; intro ρ _; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
      have hc3 : (∑ ρ, ∑ i, ∑ j, allCovDerivCarter P a p (u τ) ρ i j * deriv u τ ρ * deriv u τ i * deriv u τ j) =
          ∑ ρ, ∑ i, ∑ j, allCovDerivCarter P a p (u τ) j ρ i * deriv u τ ρ * deriv u τ i * deriv u τ j := by
        calc
          _ = ∑ i, ∑ ρ, ∑ j, _ := Finset.sum_comm
          _ = ∑ i, ∑ j, ∑ ρ, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := by apply Finset.sum_congr rfl; intro ρ _; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
      have h3sum : 3 * (∑ ρ, ∑ i, ∑ j, allCovDerivCarter P a p (u τ) ρ i j * deriv u τ ρ * deriv u τ i * deriv u τ j) =
          ∑ ρ, ∑ i, ∑ j, (allCovDerivCarter P a p (u τ) ρ i j + allCovDerivCarter P a p (u τ) i j ρ +
            allCovDerivCarter P a p (u τ) j ρ i) * deriv u τ ρ * deriv u τ i * deriv u τ j := by
        calc
          _ = (∑ ρ, ∑ i, ∑ j, allCovDerivCarter P a p (u τ) ρ i j * deriv u τ ρ * deriv u τ i * deriv u τ j) +
              (∑ ρ, ∑ i, ∑ j, allCovDerivCarter P a p (u τ) i j ρ * deriv u τ ρ * deriv u τ i * deriv u τ j) +
              (∑ ρ, ∑ i, ∑ j, allCovDerivCarter P a p (u τ) j ρ i * deriv u τ ρ * deriv u τ i * deriv u τ j) := by rw [← hc2, ← hc3]; ring
          _ = _ := by simp_rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro ρ _; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
      have hz : (∑ ρ, ∑ i, ∑ j, (allCovDerivCarter P a p (u τ) ρ i j + allCovDerivCarter P a p (u τ) i j ρ +
          allCovDerivCarter P a p (u τ) j ρ i) * deriv u τ ρ * deriv u τ i * deriv u τ j) = 0 :=
        Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          rw [allChart_carter_killing_tensor_equation P a p (u τ) hgt ρ i j]; ring
      linarith
    exact (hd.congr_deriv hval).congr_of_eventuallyEq (hloc_ev.mono fun t ht => ht.2.2.2)
  have hQ : HasDerivAt (fun t => globalCarterQ P (γ t) (γ' t)) 0 τ :=
    (hK.fun_sub ((hL.fun_sub (hE.const_mul P.a)).fun_pow 2)).congr_deriv (by ring)
  exact ⟨⟨hμ, hμ.deriv⟩, ⟨hE, hE.deriv⟩, ⟨hL, hL.deriv⟩, ⟨hK, hK.deriv⟩, ⟨hQ, hQ.deriv⟩⟩

/-- **Unconditional Interval Constancy of ALL Five Intrinsic Invariants `(μ, E, L_z, K_c, Q)` Along
ANY `IsKerrGeodesic P γ τ₀ T` on `Attached P` (Including Axis-Confined Geodesics & Corner Crossings):** -/
theorem isKerrGeodesic_all_invariants_const_on_Ioo (P : C2KerrCornerAttachment.Parameters)
    {γ : ℝ → Attached P} {τ₀ T τ₁ : ℝ} (hgeo : IsKerrGeodesic P γ τ₀ T) (hτ₁ : τ₁ ∈ Ioo τ₀ T) :
    let γ' : ∀ t, GlobalNative P (γ t) := fun t => mfderiv 𝓘(ℝ, ℝ) ProductModel γ t 1
    ∀ τ ∈ Ioo τ₀ T,
      globalMassShell P (γ τ) (γ' τ) = globalMassShell P (γ τ₁) (γ' τ₁) ∧
      globalEnergy P (γ τ) (γ' τ) = globalEnergy P (γ τ₁) (γ' τ₁) ∧
      globalAngularMomentum P (γ τ) (γ' τ) = globalAngularMomentum P (γ τ₁) (γ' τ₁) ∧
      globalCarterConstant P (γ τ) (γ' τ) = globalCarterConstant P (γ τ₁) (γ' τ₁) ∧
      globalCarterQ P (γ τ) (γ' τ) = globalCarterQ P (γ τ₁) (γ' τ₁) := by
  intro γ'
  have hconst : ∀ f : ℝ → ℝ, (∀ τ ∈ Ioo τ₀ T, HasDerivAt f 0 τ) → ∀ τ ∈ Ioo τ₀ T, f τ = f τ₁ := by
    intro f hf τ hτ
    exact (convex_Ioo τ₀ T).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [fderivWithin_of_isOpen isOpen_Ioo ht, (hf t ht).hasFDerivAt.fderiv]; simp)
      hτ hτ₁
  have hμ := hconst _ fun t ht => (isKerrGeodesic_all_invariants_deriv_eq_zero P hgeo t ht).1.1
  have hE := hconst _ fun t ht => (isKerrGeodesic_all_invariants_deriv_eq_zero P hgeo t ht).2.1.1
  have hL := hconst _ fun t ht => (isKerrGeodesic_all_invariants_deriv_eq_zero P hgeo t ht).2.2.1.1
  have hK := hconst _ fun t ht => (isKerrGeodesic_all_invariants_deriv_eq_zero P hgeo t ht).2.2.2.1.1
  have hQ := hconst _ fun t ht => (isKerrGeodesic_all_invariants_deriv_eq_zero P hgeo t ht).2.2.2.2.1
  intro τ hτ; exact ⟨hμ τ hτ, hE τ hτ, hL τ hτ, hK τ hτ, hQ τ hτ⟩

/-- Directional derivative `dr(X) ∈ ℝ` of the global attached radius `attachedRadius P` along a
tangent vector `X : GlobalNative P z` at any point `z : Attached P`. -/
def attachedRadiusDeriv (P : C2KerrCornerAttachment.Parameters)
    (z : Attached P) (X : GlobalNative P z) : ℝ :=
  mfderiv ProductModel 𝓘(ℝ, ℝ) (attachedRadius P) z X

/-- **Global Intrinsic Carter Radial Identity on ALL of `Attached P` (Every EF Point, Pole, & Corner Sphere):**
For EVERY `z : Attached P` and EVERY tangent vector `X : GlobalNative P z`:
`(attachedSigma P z)² * (attachedRadiusDeriv P z X)² =
 carterRadialPotential P.M P.a (globalEnergy P z X) (globalAngularMomentum P z X)
   (globalMassShell P z X) (globalCarterConstant P z X) (attachedRadius P z)`. -/
theorem global_carter_radial_identity (P : C2KerrCornerAttachment.Parameters)
    (z : Attached P) (X : GlobalNative P z) :
    (attachedSigma P z) ^ 2 * (attachedRadiusDeriv P z X) ^ 2 =
      carterRadialPotential P.M P.a
        (globalEnergy P z X) (globalAngularMomentum P z X)
        (globalMassShell P z X) (globalCarterConstant P z X) (attachedRadius P z) := by
  obtain ⟨a, p, u, hu, hqz⟩ := all_point_parameter_cover P z
  subst hqz
  obtain ⟨v, hv⟩ := (allDerivativeEquiv P a p u hu).surjective X
  rw [← hv]
  obtain ⟨useq, c', y, hlim, htgt, hnp⟩ := exists_seq_nonpolar_ef_in_allChart P a p u hu
  -- Define continuous LHS and RHS functions of w ∈ (allChart P a p).target at fixed coordinate vector v
  let rF : E4 → ℝ := fun w => attachedRadius P (allParameter P a p w)
  let cF : E4 → ℝ := fun w => attachedCosTheta P (allParameter P a p w)
  let sF : E4 → ℝ := fun w => attachedSigma P (allParameter P a p w)
  let drF : E4 → ℝ := fun w => fderiv ℝ rF w v
  let EF : E4 → ℝ := fun w => -(∑ i, allStationaryCovec P a p w i * v i)
  let LF : E4 → ℝ := fun w => ∑ i, allAxialCovec P a p w i * v i
  let μF : E4 → ℝ := fun w => -(∑ i, ∑ j, entry P a p w i j * v i * v j)
  let KF : E4 → ℝ := fun w => ∑ i, ∑ j, allCarterMat P a p w i j * v i * v j
  have hLHS_eq : ∀ w (hw : w ∈ (allChart P a p).target),
      (attachedSigma P (allParameter P a p w)) ^ 2 *
        (attachedRadiusDeriv P (allParameter P a p w)
          (allDerivativeEquiv P a p w hw v)) ^ 2 = (sF w) ^ 2 * (drF w) ^ 2 := by
    intro w hw; congr 2
    unfold attachedRadiusDeriv
    have hcomp := mfderiv_comp_apply w
      ((attachedRadius_analytic P (allParameter P a p w)).mdifferentiableAt (by simp))
      ((allParameter_analyticAt P a p w hw).mdifferentiableAt (by simp)) v
    rw [allDerivativeEquiv_apply, ← hcomp]
    change mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) rF w v = fderiv ℝ rF w v
    rw [mfderiv_eq_fderiv]; rfl
  have hRHS_eq : ∀ w (hw : w ∈ (allChart P a p).target),
      carterRadialPotential P.M P.a
        (globalEnergy P (allParameter P a p w) (allDerivativeEquiv P a p w hw v))
        (globalAngularMomentum P (allParameter P a p w) (allDerivativeEquiv P a p w hw v))
        (globalMassShell P (allParameter P a p w) (allDerivativeEquiv P a p w hw v))
        (globalCarterConstant P (allParameter P a p w) (allDerivativeEquiv P a p w hw v))
        (attachedRadius P (allParameter P a p w)) =
      carterRadialPotential P.M P.a (EF w) (LF w) (μF w) (KF w) (rF w) := by
    intro w hw
    have hp := allInvariants_pairing P a p w hw v v
    have hm := actual_metric_return P a p w hw v v
    unfold globalMassShell globalCarterConstant
    rw [hp.1, hp.2.1, hp.2.2, hm]
  rw [hLHS_eq u hu, hRHS_eq u hu]
  -- Continuity of both sides at u
  have hr_c2 : ContDiffAt ℝ 2 rF u :=
    ((attachedRadius_analytic P (allParameter P a p u)).comp u (allParameter_analyticAt P a p u hu)).contDiffAt.of_le (by simp)
  have hdr_c : ContinuousAt drF u :=
    ((hr_c2.fderiv_right (m := 1) (by rfl)).continuousAt).clm_apply continuousAt_const
  have hpar_c : ContinuousAt (allParameter P a p) u := (allParameter_analyticAt P a p u hu).continuousAt
  have hr_c : ContinuousAt rF u := (attachedRadius_continuous P).continuousAt.comp hpar_c
  have hc_c : ContinuousAt cF u := (attachedCosTheta_continuous P).continuousAt.comp hpar_c
  have hs_c : ContinuousAt sF u := by unfold sF attachedSigma kerrSigmaCoord; exact (hr_c.pow 2).add (continuousAt_const.mul (hc_c.pow 2))
  have han := allInvariants_analyticAt P a p u hu
  have hE_c : ContinuousAt EF u := (continuousAt_finset_sum' _ fun i _ => (han.1 i).continuousAt.mul continuousAt_const).neg
  have hL_c : ContinuousAt LF u := continuousAt_finset_sum' _ fun i _ => (han.2.1 i).continuousAt.mul continuousAt_const
  have hμ_c : ContinuousAt μF u := (continuousAt_finset_sum' _ fun i _ => continuousAt_finset_sum' _ fun j _ =>
    ((entry_analyticAt P a p u hu i j).continuousAt.mul continuousAt_const).mul continuousAt_const).neg
  have hK_c : ContinuousAt KF u := continuousAt_finset_sum' _ fun i _ => continuousAt_finset_sum' _ fun j _ =>
    ((han.2.2 i j).continuousAt.mul continuousAt_const).mul continuousAt_const
  have hLHS_c : ContinuousAt (fun w => (sF w) ^ 2 * (drF w) ^ 2) u := (hs_c.pow 2).mul (hdr_c.pow 2)
  have hRHS_c : ContinuousAt (fun w => carterRadialPotential P.M P.a (EF w) (LF w) (μF w) (KF w) (rF w)) u := by
    unfold carterRadialPotential Delta
    exact ((((hr_c.pow 2).add continuousAt_const).mul hE_c).sub (continuousAt_const.mul hL_c)).pow 2 |>.sub
      ((((hr_c.pow 2).sub (continuousAt_const.mul hr_c)).add continuousAt_const).mul
        ((hμ_c.mul (hr_c.pow 2)).add hK_c))
  -- Equality at every nonpolar EF point useq n via kerr_carter_radial_identity_fiber!
  have hpt : ∀ n, (sF (useq n)) ^ 2 * (drF (useq n)) ^ 2 =
      carterRadialPotential P.M P.a (EF (useq n)) (LF (useq n)) (μF (useq n)) (KF (useq n)) (rF (useq n)) := by
    intro n
    rw [← hLHS_eq (useq n) (htgt n), ← hRHS_eq (useq n) (htgt n)]
    have hyn := (hnp n).1; have heqn := (hnp n).2.2
    let z_n : Attached P := allParameter P a p (useq n)
    let x_n : Space := EulerPoint (y n)
    have hxn_src : x_n ∈ (parameter P (.ef c')).source := by rw [parameter_source]; exact hyn
    have hzn_eq : z_n = parameter P (.ef c') x_n := heqn
    let X_n : GlobalNative P (parameter P (.ef c') x_n) := hzn_eq ▸ allDerivativeEquiv P a p (useq n) (htgt n) v
    obtain ⟨W_n, hWn⟩ := (parameter_derivative_bijective P (.ef c') x_n hxn_src).2 X_n
    have hcongr_goal : ∀ (z₁ z₂ : Attached P) (hz : z₁ = z₂) (V : GlobalNative P z₁),
        ((attachedSigma P z₁) ^ 2 * (attachedRadiusDeriv P z₁ V) ^ 2 =
          carterRadialPotential P.M P.a
            (globalEnergy P z₁ V) (globalAngularMomentum P z₁ V)
            (globalMassShell P z₁ V) (globalCarterConstant P z₁ V) (attachedRadius P z₁)) ↔
        ((attachedSigma P z₂) ^ 2 * (attachedRadiusDeriv P z₂ (hz ▸ V)) ^ 2 =
          carterRadialPotential P.M P.a
            (globalEnergy P z₂ (hz ▸ V)) (globalAngularMomentum P z₂ (hz ▸ V))
            (globalMassShell P z₂ (hz ▸ V)) (globalCarterConstant P z₂ (hz ▸ V)) (attachedRadius P z₂)) := by
      rintro z₁ _ rfl V; rfl
    rw [hcongr_goal z_n (parameter P (.ef c') x_n) hzn_eq (allDerivativeEquiv P a p (useq n) (htgt n) v)]
    change (attachedSigma P (parameter P (.ef c') x_n)) ^ 2 *
        (attachedRadiusDeriv P (parameter P (.ef c') x_n) X_n) ^ 2 =
      carterRadialPotential P.M P.a
        (globalEnergy P (parameter P (.ef c') x_n) X_n)
        (globalAngularMomentum P (parameter P (.ef c') x_n) X_n)
        (globalMassShell P (parameter P (.ef c') x_n) X_n)
        (globalCarterConstant P (parameter P (.ef c') x_n) X_n)
        (attachedRadius P (parameter P (.ef c') x_n))
    rw [← hWn]
    have hinv_ef := globalInvariants_ef_return P c' x_n hyn W_n W_n
    have hm_ef := oldEF_metric_return P c' x_n hyn W_n W_n
    have hdr_ef : attachedRadiusDeriv P (parameter P (.ef c') x_n)
        (mfderiv ProductModel ProductModel (parameter P (.ef c')) x_n W_n) =
        (actualProductTangentEquiv x_n W_n).1 1 :=
      old_radius_mfderiv P c' x_n hyn W_n
    have hrad_ef : attachedRadius P (parameter P (.ef c') x_n) = x_n.1 1 :=
      (radius_parameter_return P (.ef c') x_n hxn_src).trans rfl
    have hcos_ef : attachedCosTheta P (parameter P (.ef c') x_n) = (x_n.2 : E3) 2 := by
      rw [parameter_apply P (.ef c') ⟨x_n, hyn⟩]
      change oldCosTheta P (chartInto _ c' ⟨x_n, hyn⟩) = (x_n.2 : E3) 2
      rw [oldCosTheta_chart]
    have hSig_ef : attachedSigma P (parameter P (.ef c') x_n) = rhoSq P.a x_n := by
      unfold attachedSigma kerrSigmaCoord rhoSq; rw [hrad_ef, hcos_ef]
    unfold globalMassShell globalCarterConstant
    rw [hSig_ef, hdr_ef, hrad_ef, hinv_ef.1, hinv_ef.2.1, hinv_ef.2.2, hm_ef]
    exact kerr_carter_radial_identity_fiber (chartSign c') P.M P.a (chartSign_square c') x_n
      hyn (actualProductTangentEquiv x_n W_n)
  exact tendsto_nhds_unique (hLHS_c.tendsto.comp hlim) ((hRHS_c.tendsto.comp hlim).congr fun n => (hpt n).symm)

/-- **Unconditional Global Carter Radial Equation for EVERY `IsKerrGeodesic P γ τ₀ T` on `Attached P`:**
For ANY `IsKerrGeodesic P γ τ₀ T` (`τ₀ < T`) and ANY base point `τ₁ ∈ (τ₀, T)` (NO single-chart
lift hypothesis, NO `sin θ ≠ 0` hypothesis; axis-confined geodesics and corner-sphere crossings
are ALL covered!), letting `(E, L_z, μ, K_c)` be the global intrinsic constants at `τ₁`, EVERY
`τ ∈ (τ₀, T)` satisfies:
`(attachedSigma P (γ τ))² * (deriv (fun t => attachedRadius P (γ t)) τ)² = carterRadialPotential P.M P.a E L_z μ K_c (attachedRadius P (γ τ))`. -/
theorem isKerrGeodesic_carter_radial_equation_global (P : C2KerrCornerAttachment.Parameters)
    {γ : ℝ → Attached P} {τ₀ T τ₁ : ℝ} (hgeo : IsKerrGeodesic P γ τ₀ T) (hτ₁ : τ₁ ∈ Ioo τ₀ T) :
    let γ' : ∀ t, GlobalNative P (γ t) := fun t => mfderiv 𝓘(ℝ, ℝ) ProductModel γ t 1
    let E := globalEnergy P (γ τ₁) (γ' τ₁)
    let Lz := globalAngularMomentum P (γ τ₁) (γ' τ₁)
    let μ := globalMassShell P (γ τ₁) (γ' τ₁)
    let Kc := globalCarterConstant P (γ τ₁) (γ' τ₁)
    ∀ τ ∈ Ioo τ₀ T,
      (attachedSigma P (γ τ)) ^ 2 * (deriv (fun t => attachedRadius P (γ t)) τ) ^ 2 =
        carterRadialPotential P.M P.a E Lz μ Kc (attachedRadius P (γ τ)) := by
  intro γ' E Lz μ Kc τ hτ
  have hconst := isKerrGeodesic_all_invariants_const_on_Ioo P hgeo hτ₁ τ hτ
  have hid := global_carter_radial_identity P (γ τ) (γ' τ)
  have hdr : deriv (fun t => attachedRadius P (γ t)) τ =
      attachedRadiusDeriv P (γ τ) (γ' τ) := by
    unfold attachedRadiusDeriv
    have hγm := (hgeo.2.1.contMDiffAt (isOpen_Ioo.mem_nhds hτ)).mdifferentiableAt (by simp)
    have hrm := (attachedRadius_analytic P (γ τ)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply τ hrm hγm (1 : ℝ)
    change deriv (attachedRadius P ∘ γ) τ = _
    rw [← hcomp, mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv.symm
  rw [hdr, hid]
  dsimp only [E, Lz, μ, Kc]
  rw [hconst.1, hconst.2.1, hconst.2.2.1, hconst.2.2.2.1]

/-- **Unconditional All-Chart Global Confinement for ANY `IsKerrGeodesic P γ τ₀ T` on `Attached P`:**
Given ANY `IsKerrGeodesic P γ τ₀ T` (`τ₀ < T`) whose actual 4D all-chart Levi-Civita curvature
contractions satisfy `(allCoordKretschmann P a p u)² + (allCoordDualKretschmann P a p u)² ≤ B²`
(`B > 0`) on `[τ₀, T)` (NO single-chart lift hypothesis, NO `sin θ ≠ 0` hypothesis; axis-confined
geodesics and corner-sphere crossings are ALL included!), letting `(E, L_z, μ, K_c)` be the
conserved global invariants at `τ₁ = (τ₀ + T) / 2`:
1. Uniform ring avoidance: `0 < σMin := (48 M² / B)^(1/3) ≤ attachedSigma P (γ τ)` on `[τ₀, T)`;
2. Compact signed-radius confinement: `|attachedRadius P (γ τ) - attachedRadius P (γ τ₀)| ≤ C_rad (T - τ₀)`;
3. Global height confinement: `|attachedHeight P (γ τ)| ≤ M_H`;
4. Finite copy-index confinement: `|2 k| ≤ M_H + 2` for every EF chart copy visited on `[τ₀, T)`. -/
theorem kerr_geodesic_global_confinement_all_charts (P : C2KerrCornerAttachment.Parameters)
    {γ : ℝ → Attached P} {τ₀ T B : ℝ} (hτ : τ₀ < T) (hB : 0 < B)
    (hgeo : IsKerrGeodesic P γ τ₀ T)
    (hCurvAll : ∀ τ ∈ Ico τ₀ T, ∀ (a : Piece) (p : Sphere) (u : E4),
      u ∈ (allChart P a p).target → allParameter P a p u = γ τ →
      (allCoordKretschmann P a p u) ^ 2 + (allCoordDualKretschmann P a p u) ^ 2 ≤ B ^ 2) :
    let τ₁ := (τ₀ + T) / 2
    let γ' : ∀ t, GlobalNative P (γ t) := fun t => mfderiv 𝓘(ℝ, ℝ) ProductModel γ t 1
    let E := globalEnergy P (γ τ₁) (γ' τ₁)
    let Lz := globalAngularMomentum P (γ τ₁) (γ' τ₁)
    let μ := globalMassShell P (γ τ₁) (γ' τ₁)
    let Kc := globalCarterConstant P (γ τ₁) (γ' τ₁)
    let σMin := (48 * P.M ^ 2 / B) ^ ((1 : ℝ) / 3)
    let C_rad := carterSpeedBound P.M P.a E Lz μ Kc σMin
    let M_H := |attachedHeight P (γ τ₀)| + (C_rad / gap P.M P.a) * (T - τ₀)
    0 < σMin ∧
    (∀ τ ∈ Ico τ₀ T, σMin ≤ attachedSigma P (γ τ)) ∧
    (∀ τ ∈ Ico τ₀ T, |attachedRadius P (γ τ) - attachedRadius P (γ τ₀)| ≤ C_rad * (T - τ₀)) ∧
    (∀ τ ∈ Ico τ₀ T, |attachedHeight P (γ τ)| ≤ M_H) ∧
    (∀ τ ∈ Ico τ₀ T, ∀ (c' : Chart) (x' : Space),
      x' ∈ (parameter P (.ef c')).source → γ τ = parameter P (.ef c') x' →
      |2 * (c'.2.1 : ℝ)| ≤ M_H + 2) := by
  intro τ₁ γ' E Lz μ Kc σMin C_rad M_H
  have hτ₁ : τ₁ ∈ Ioo τ₀ T := ⟨by dsimp only [τ₁]; linarith, by dsimp only [τ₁]; linarith⟩
  have hCarter := isKerrGeodesic_carter_radial_equation_global P hgeo hτ₁
  have hCurvIco : ∀ τ ∈ Ico τ₀ T,
      (attachedKretschmann P (γ τ)) ^ 2 + (attachedDualKretschmann P (γ τ)) ^ 2 ≤ B ^ 2 := by
    intro τ hτm
    obtain ⟨a, p, u, hu, hq⟩ := all_point_parameter_cover P (γ τ)
    have hK := allCoordKretschmann_eq_attached P a p u hu
    have hD := (allCoordDualKretschmann_sq_eq_attached P a p u hu).1
    rw [hq] at hK hD
    rw [← hK, ← hD]
    exact hCurvAll τ hτm a p u hu hq
  exact kerr_global_confinement_and_C2_inextendibility_bridge P γ τ₀ T B E Lz μ Kc
    hτ hB hgeo.1 (isKerrGeodesic_radius_differentiableAt P hgeo) hCurvIco hCarter

/-- **Whole-Carrier `C²`-Inextendibility Contradiction Return Discharging Carter's Radial Law and
Curvature Contraction Identification from `hFirstExit` (`prop:stationary` ii):**
Composes Sections 1–6 directly into `GlobalCausalBridges.kerr_no_proper_C2_extension_of_confined_endpoint`:
- `hFirstExit` NO LONGER assumes Carter's radial law, `(E, L_z, μ, K_c)`, or shortcut curvature
  formulas — it supplies ONLY an intrinsic `IsKerrGeodesic P γ τ₀ T` with bounded actual 4D
  all-chart Levi-Civita curvature contractions `(allCoordKretschmann)² + (allCoordDualKretschmann)² ≤ B²`
  and no interior endpoint in `Attached P`.
- Global 5-invariant conservation across all charts (including poles and corner spheres), the exact
  Carter radial law, and all-chart curvature identification are derived automatically from the 4D
  Kerr metric and geodesic ODE. -/
theorem kerr_no_proper_C2_extension_from_intrinsic_geodesic
    (P : C2KerrCornerAttachment.Parameters) (ProperC2Ext : Prop)
    (hFirstExit : ProperC2Ext →
      ∃ (γ : ℝ → Attached P) (τ₀ T B : ℝ),
        τ₀ < T ∧ 0 < B ∧
        IsKerrGeodesic P γ τ₀ T ∧
        (∀ τ ∈ Ico τ₀ T, ∀ (a : Piece) (p : Sphere) (u : E4),
          u ∈ (allChart P a p).target → allParameter P a p u = γ τ →
          (allCoordKretschmann P a p u) ^ 2 + (allCoordDualKretschmann P a p u) ^ 2 ≤ B ^ 2) ∧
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
  refine kerr_no_proper_C2_extension_of_confined_endpoint P ProperC2Ext ?_ hConfinedHasEndpoint
  intro hExt
  obtain ⟨γ, τ₀, T, B, hτ, hB, hgeo, hCurvAll, hNoEnd⟩ := hFirstExit hExt
  let τ₁ : ℝ := (τ₀ + T) / 2
  have hτ₁ : τ₁ ∈ Ioo τ₀ T := ⟨by dsimp only [τ₁]; linarith, by dsimp only [τ₁]; linarith⟩
  let γ' : ∀ t, GlobalNative P (γ t) := fun t => mfderiv 𝓘(ℝ, ℝ) ProductModel γ t 1
  refine ⟨γ, τ₀, T, B, globalEnergy P (γ τ₁) (γ' τ₁), globalAngularMomentum P (γ τ₁) (γ' τ₁),
    globalMassShell P (γ τ₁) (γ' τ₁), globalCarterConstant P (γ τ₁) (γ' τ₁),
    hτ, hB, hgeo, ?_, isKerrGeodesic_carter_radial_equation_global P hgeo hτ₁, hNoEnd⟩
  intro τ hτm
  obtain ⟨a, p, u, hu, hq⟩ := all_point_parameter_cover P (γ τ)
  have hK := allCoordKretschmann_eq_attached P a p u hu
  have hD := (allCoordDualKretschmann_sq_eq_attached P a p u hu).1
  rw [hq] at hK hD
  rw [← hK, ← hD]
  exact hCurvAll τ hτm a p u hu hq

end SixBirdsBH.Singularity.C2.KerrCurvatureAndCarterODE

/-! ### Axiom Verification on Exported Theorems -/

section AxiomAudit
open SixBirdsBH.Singularity.C2.KerrCurvatureAndCarterODE

#print axioms kerrSigmaVal_eq_coord
#print axioms kerrRho_pos
#print axioms kerrRho_ne_zero
#print axioms kerrRho_sq
#print axioms kerrEta_symm
#print axioms kerrEta_mul_self
#print axioms kerrCoframe_metric_entry
#print axioms kerrCoframe_metric
#print axioms kerrCoframe_matches_signedKerr
#print axioms kerrCoframe_matches_attachedMetric
#print axioms kerrCoframe_mul_dualFrame
#print axioms kerrDualFrame_mul_coframe
#print axioms kerrCoframe_det
#print axioms kerrDualFrame_det
#print axioms kerrFullInverse_symm
#print axioms fullMetric_mul_kerrFullInverse
#print axioms kerrFullInverse_mul_fullMetric
#print axioms kerrSpinConnLow_antisymm
#print axioms kerrSpinConn_eq_sum
#print axioms kerrEta_mul_kerrSpinConn
#print axioms kerrSpinConn_metric_compatible
#print axioms coordinateD_kerrCoframe
#print axioms kerrSpinConn_torsion_free
#print axioms kerrCoframe_mul_christoffel
#print axioms kerrChristoffel_symm
#print axioms kerrChristoffel_metric_compat
#print axioms kerrChristoffel_eq_actualFirstKind
#print axioms kerrChristoffel_eq_raised_actualFirstKind
#print axioms kerrChristoffel_matches_nativeChristoffel
#print axioms coordRiemann_eq_cartanCurv
#print axioms coordRiemannLow_eq_cartanCurv
#print axioms cartanCurv_eq_frameRiemann
#print axioms coordRiemannLow_eq_frameRiemann
#print axioms leviCivita4_std
#print axioms sum_leviCivita4_mul_matrix
#print axioms frameRicci_eq_zero
#print axioms frameKretschmann_eq_eta_sum
#print axioms frameKretschmann_eq_kerrKretschmannCoord
#print axioms frameDualKretschmann_eq_kerrDualKretschmannCoord
#print axioms frame_two_invariant_identity
#print axioms frame_contractions_match_sphere_invariants
#print axioms coordRicci_eq_zero
#print axioms coordKretschmann_eq_kerrKretschmannCoord
#print axioms coordDualKretschmann_eq_kerrDualKretschmannCoord
#print axioms attachedEuler_curvature_contractions_match_global
#print axioms coord_curvature_contractions_tendsto_pole
#print axioms carterFrameTensor_symm
#print axioms carterCoordTensor_symm
#print axioms carterCoordTensor_eq_fiber
#print axioms kerr_invariants_transition_invariant
#print axioms kerr_carter_radial_identity_fiber
#print axioms carterFrameCovDeriv_cyclic
#print axioms carterFrameCovDeriv_pullback
#print axioms covDerivCarter_eq_frame
#print axioms carter_killing_tensor_equation
#print axioms kerr_killing_vector_equations
#print axioms isKerrEFGeodesicAt_iff_christoffel
#print axioms isKerrGeodesic_implies_EFGeodesic
#print axioms isKerrGeodesic_exists_euler_lift
#print axioms isKerrGeodesic_massShell_deriv_eq_zero
#print axioms geodesicMassShell_deriv_eq_zero
#print axioms geodesicEnergy_deriv_eq_zero
#print axioms geodesicAngularMomentum_deriv_eq_zero
#print axioms geodesicCarterConstant_deriv_eq_zero
#print axioms geodesicCarterQ_deriv_eq_zero
#print axioms geodesic_invariants_const_on_Ioo
#print axioms kerr_carter_radial_equation_coord
#print axioms kerr_geodesic_carter_radial_speed_bound
#print axioms kerr_geodesic_attached_global_confinement
#print axioms allCoordRicci_eq_zero
#print axioms allCoordKretschmann_eq_attached
#print axioms allCoordDualKretschmann_sq_eq_attached
#print axioms allCoord_two_invariant_identity
#print axioms outerCorner_invariants_ef_return
#print axioms innerCorner_invariants_ef_return
#print axioms globalInvariants_ef_return
#print axioms globalInvariants_corner_return
#print axioms allChart_killing_vector_equations
#print axioms allChart_carter_killing_tensor_equation
#print axioms isKerrGeodesic_all_invariants_deriv_eq_zero
#print axioms isKerrGeodesic_all_invariants_const_on_Ioo
#print axioms global_carter_radial_identity
#print axioms isKerrGeodesic_carter_radial_equation_global
#print axioms kerr_geodesic_global_confinement_all_charts
#print axioms kerr_no_proper_C2_extension_from_intrinsic_geodesic

end AxiomAudit
end
