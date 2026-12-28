import SixBirdsBH.Singularity.Calibration
import SixBirdsQGGR.Continuum.EFGlobalVolume
import SixBirdsQGGR.Continuum.KruskalNativePatches

/-! The original BH ingoing-EF source, its actual metric and H9 clock,
returned to the imported native full-sphere Kruskal target. This is a
Schwarzschild chart/source adapter. It neither identifies native path capacity
with a quantum information budget nor recognizes Hawking radiation, Kerr,
evaporation or the complete external C2 payload. The declared Euler window
is explicit, and its positive-V image does not contain the bifurcation sphere.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace SixBirdsBH.Singularity.C2.SchwarzschildSource
open SixBirdsQGGR.Continuum

abbrev Coord := Calibration.Coord

/-- A genuine coordinate window of the original source, with no target
profile or desired matching identity in its definition. -/
def sourceDomain : Set Coord := C2Kruskal.efDomain

theorem source_regular {x : Coord} (hx : x ∈ sourceDomain) :
    Calibration.regular x :=
  ⟨hx.1, ne_of_gt (C2Kruskal.angular_sin_positive hx.2)⟩

/-- Literal equality of the two independently defined source bilinear forms. -/
theorem source_metric_equal (M : ℝ) (x u v : Coord) :
    C2LorentzTargets.pairing (fun _ => M) x u v = Calibration.pairing M x u v := by
  simp [C2LorentzTargets.pairing, C2LorentzTargets.lapse,
    Calibration.pairing, Calibration.metric, Calibration.lapse, Fin.sum_univ_four]
  <;> ring

def toGlobal (M : ℝ) (x : Coord) : C2GlobalSphere.ProductSpace :=
  C2GlobalSphere.oldToProduct (C2Kruskal.efToK M x)

theorem toGlobal_in_domain (M : ℝ) (hM : 0 < M) {x : Coord}
    (hx : x ∈ sourceDomain) : toGlobal M x ∈ C2GlobalSphere.productDomain :=
  C2GlobalSphere.oldToProduct_in_domain (C2Kruskal.efToK_in_domain M hM hx)

def targetPoint (M : ℝ) (hM : 0 < M) (x : Coord) (hx : x ∈ sourceDomain) :
    C2GlobalSphere.FullTarget := ⟨toGlobal M x, toGlobal_in_domain M hM hx⟩

def targetTangent (M : ℝ) (x u : Coord) : C2GlobalSphere.Fiber (toGlobal M x) :=
  C2GlobalSphere.oldTangent (C2Kruskal.efToK M x) (C2Kruskal.efDerivative M x u)

def targetAmbient (M : ℝ) : Coord → C2GlobalSphere.E2 × C2GlobalSphere.E3 :=
  C2GlobalSphere.oldAmbientMap ∘ C2Kruskal.efToK M

/-- The transported tangent is the derivative of the actual map, not an
independently populated vector field or a presumed Jacobian. -/
theorem actual_tangent (M : ℝ) (hM : 0 < M) (x u : Coord) :
    fderiv ℝ (targetAmbient M) x u =
      ((targetTangent M x u).1, ((targetTangent M x u).2 : C2GlobalSphere.E3)) := by
  have h := (C2GlobalSphere.oldAmbient_hasFDerivAt (C2Kruskal.efToK M x)).comp x
    (C2Kruskal.ef_hasFDerivAt M hM x)
  unfold targetAmbient
  rw [h.fderiv]
  simpa only [(C2GlobalSphere.oldAmbient_hasFDerivAt (C2Kruskal.efToK M x)).fderiv]
    using C2GlobalSphere.oldTangent_actual_ambient (C2Kruskal.efToK M x)
      (C2Kruskal.efDerivative M x u)

theorem full_metric_return (M : ℝ) (hM : 0 < M) (x u v : Coord)
    (hx : x ∈ sourceDomain) :
    C2GlobalSphere.productPairing M hM (toGlobal M x)
      (targetTangent M x u) (targetTangent M x v) = Calibration.pairing M x u v := by
  unfold toGlobal targetTangent
  rw [C2GlobalSphere.old_Kruskal_metric_return, C2Kruskal.efDerivative_pullback M hM x u v hx]
  exact source_metric_equal M x u v

theorem areal_radius_return (M : ℝ) (hM : 0 < M) {x : Coord}
    (hx : x ∈ sourceDomain) : C2GlobalSphere.productRadius M hM (toGlobal M x) = x 1 :=
  C2Kruskal.efToK_radius M hM hx

theorem original_killing_normalization (M : ℝ) (hM : 0 < M) (x : Coord)
    (hx : x ∈ sourceDomain) (kappa : ℝ) :
    -C2GlobalSphere.productPairing M hM (toGlobal M x)
      (targetTangent M x Calibration.killing)
      (targetTangent M x (Calibration.inward kappa)) = kappa := by
  rw [full_metric_return M hM x _ _ hx]
  exact Calibration.inward_killing_normalization M kappa x

theorem chart_injective (M : ℝ) (hM : 0 < M) : Set.InjOn (toGlobal M) sourceDomain := by
  intro x hx y hy hxy
  apply C2Kruskal.efToK_injective M hM hx hy
  exact C2GlobalSphere.oldToProduct_injective_regular
    (C2Kruskal.efToK_in_domain M hM hx) (C2Kruskal.efToK_in_domain M hM hy) hxy

theorem positive_V (M : ℝ) (hM : 0 < M) (x : Coord) (hx : x ∈ sourceDomain) :
    0 < C2GlobalSphere.fullTargetV (targetPoint M hM x hx) :=
  C2Kruskal.efToK_V_positive M x

/-- A real scope control: this original ingoing chart cannot by itself
provide the global bifurcation sphere. The imported full target contains it. -/
theorem excludes_bifurcation (M : ℝ) (hM : 0 < M) (x : Coord)
    (hx : x ∈ sourceDomain) (p : C2GlobalSphere.Sphere) :
    targetPoint M hM x hx ≠ C2GlobalSphere.fullTargetBifurcation p := by
  intro he
  have hpos := positive_V M hM x hx
  rw [he] at hpos
  simpa [C2GlobalSphere.fullTargetV, C2GlobalSphere.fullTargetBifurcation,
    C2GlobalSphere.bifurcationSphere, C2GlobalSphere.angles] using hpos

/-- Same target and same parameters: transport the actual three-patch cover
to each original source point, without treating its rad patch as Hawking data. -/
theorem named_cover_return (M : ℝ) (hM : 0 < M) (delta : ℝ) (hd : 0 < delta)
    (x : Coord) (hx : x ∈ sourceDomain) :
    targetPoint M hM x hx ∈
      (C2NativePatches.U_ext ∪ C2NativePatches.U_infall delta) ∪ C2NativePatches.U_rad := by
  rw [C2NativePatches.named_cover delta hd]
  trivial

/-- Match the imported ACTUAL future-curve radius-escape readout. On this
ingoing overlap it agrees exactly with the original exterior radius test.
This uses the native finite-piece future-curve class, not an asserted
identification with conformal null infinity or all possible causal curves. -/
theorem native_escape_iff_original_exterior (M : ℝ) (hM : 0 < M)
    (x : Coord) (hx : x ∈ sourceDomain) :
    C2GlobalSphere.NativeRadiusEscapes M hM (toGlobal M x) ↔ 2*M < x 1 := by
  change targetPoint M hM x hx ∈
    {z : C2GlobalSphere.FullTarget | C2GlobalSphere.NativeRadiusEscapes M hM z.val} ↔ _
  rw [← C2NativePatches.rad_eq_native_escape M hM]
  change C2Kruskal.radialF M (x 1)*Real.exp (-(x 0/(4*M))) < 0 ∨
    Real.exp (x 0/(4*M)) < 0 ↔ 2*M < x 1
  have htwo : 0 < 2*M := by positivity
  constructor
  · rintro (hU | hV)
    · have ha : 1 - x 1/(2*M) < 0 := by
        by_contra hn
        have hnon : 0 ≤ C2Kruskal.radialF M (x 1)*Real.exp (-(x 0/(4*M))) :=
          mul_nonneg (mul_nonneg (le_of_not_gt hn) (Real.exp_pos _).le) (Real.exp_pos _).le
        exact (not_lt_of_ge hnon) hU
      have hr : (1 : ℝ) < x 1/(2*M) := by linarith
      simpa using (lt_div_iff₀ htwo).mp hr
    · exact ((not_lt_of_ge (Real.exp_pos _).le) hV).elim
  · intro hr
    have hq : (1 : ℝ) < x 1/(2*M) := (lt_div_iff₀ htwo).mpr (by simpa using hr)
    left
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by linarith : 1 - x 1/(2*M) < 0) (Real.exp_pos _))
      (Real.exp_pos _)

theorem radius_at_original_clock (M : ℝ) (hM : 0 < M)
    (r0 kappa v0 theta0 phi0 t : ℝ)
    (hx : Calibration.point r0 kappa v0 theta0 phi0 t ∈ sourceDomain) :
    C2GlobalSphere.productRadius M hM
      (toGlobal M (Calibration.point r0 kappa v0 theta0 phi0 t)) = r0 - kappa*t := by
  rw [areal_radius_return M hM hx, Calibration.point_radius]

/-- The imported native EF volume is the actual same source map. Its
readout theorem preserves every measurable nonnegative function, not merely
one total-volume number. The measure is restricted to the explicit image. -/
theorem native_box_measure_return (M : ℝ) (hM : 0 < M) :
    Measure.map (toGlobal M) (C2BorelVolume.coordinateVolume (fun _ => M)) =
      (C2GlobalSphereVolume.spacetimeMeasure M hM).restrict
        (C2EFGlobalVolume.nativeBoxImage M) :=
  C2EFGlobalVolume.native_box_metric_volume_transport M hM

/-- The actual optional-last H9 source event lies at the same radius and
clock in the native full target. The original affine error bound is retained. -/
theorem last_H9_source_return (p : Calibration.Sampling.Experiment)
    (htheta : p.theta0 ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hphi : p.phi0 ∈ Set.Ioo (-Real.pi) Real.pi) :
    ∃ j s, Calibration.Exit.lastIndex p = some j ∧
      Calibration.Exit.lastSample p = some s ∧
      Calibration.Sampling.sourceLens p (Calibration.Sampling.sourceTrace p j) = some s ∧
      ∃ z : C2GlobalSphere.FullTarget, z.val = toGlobal p.M s.position ∧
        C2GlobalSphere.productRadius p.M (by linarith [p.radius_pos, p.initially_trapped])
          z.val = p.r0 - p.kappa * Calibration.Exit.lastTime p ∧
        ¬C2GlobalSphere.NativeRadiusEscapes p.M
          (by linarith [p.radius_pos, p.initially_trapped]) z.val ∧
        0 < p.r0/p.kappa - Calibration.Exit.lastTime p ∧
        p.r0/p.kappa - Calibration.Exit.lastTime p ≤ p.delta/p.kappa := by
  obtain ⟨j,s,hj,hs,hsource,hstate,hpos,hmetric,htangent,hframe,hregular,ht,hafter⟩ :=
    Calibration.Exit.actual_last_event p
  have hM : 0 < p.M := by linarith [p.radius_pos, p.initially_trapped]
  have hx : s.position ∈ sourceDomain := by
    refine ⟨hregular.1, ?_⟩
    simpa [hpos, C2Kruskal.angularChart, Calibration.point] using And.intro htheta hphi
  have ht0 : 0 ≤ Calibration.Exit.lastTime p := by
    unfold Calibration.Exit.lastTime
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg p.mesh_pos.le p.normalization_pos.le)
  have hnot : ¬C2GlobalSphere.NativeRadiusEscapes p.M hM (toGlobal p.M s.position) := by
    rw [native_escape_iff_original_exterior p.M hM s.position hx, hpos, Calibration.point_radius]
    nlinarith [mul_nonneg p.normalization_pos.le ht0, p.initially_trapped]
  refine ⟨j,s,hj,hs,hsource,targetPoint p.M hM s.position hx,rfl,?_,
    hnot,(Calibration.Exit.lastTime_rate p).1,(Calibration.Exit.lastTime_rate p).2⟩
  change C2GlobalSphere.productRadius p.M _ (toGlobal p.M s.position) = _
  rw [areal_radius_return p.M hM hx,hpos,Calibration.point_radius]

/-- A constructed original H9 source, not just an implication over an
unpopulated matching record: its actual last radius is 3/8. -/
theorem rational_original_instance :
    ∃ j s, Calibration.Exit.lastIndex Calibration.Exit.rationalWitness = some j ∧
      Calibration.Exit.lastSample Calibration.Exit.rationalWitness = some s ∧
      ∃ z : C2GlobalSphere.FullTarget, z.val = toGlobal 1 s.position ∧
        C2GlobalSphere.productRadius 1 (by norm_num) z.val = 3/8 ∧
        ¬C2GlobalSphere.NativeRadiusEscapes 1 (by norm_num) z.val := by
  have htheta : Calibration.Exit.rationalWitness.theta0 ∈ Set.Ioo (0 : ℝ) Real.pi := by
    change 0 < Real.pi/2 ∧ Real.pi/2 < Real.pi
    constructor <;> linarith [Real.pi_pos]
  have hphi : Calibration.Exit.rationalWitness.phi0 ∈ Set.Ioo (-Real.pi) Real.pi := by
    have h : -Real.pi < (0 : ℝ) ∧ 0 < Real.pi := by
      constructor <;> linarith [Real.pi_pos]
    simpa [Calibration.Exit.rationalWitness, Calibration.Sampling.rationalExperiment] using h
  obtain ⟨j,s,hj,hs,hsource,z,hz,hrad,hnot,hgap,hupper⟩ :=
    last_H9_source_return Calibration.Exit.rationalWitness htheta hphi
  refine ⟨j,s,hj,hs,z,?_,?_,?_⟩
  · simpa [Calibration.Exit.rationalWitness, Calibration.Sampling.rationalExperiment] using hz
  · rw [Calibration.Exit.rational_witness_last.2] at hrad
    norm_num [Calibration.Exit.rationalWitness, Calibration.Sampling.rationalExperiment] at hrad
    exact hrad
  · simpa [Calibration.Exit.rationalWitness, Calibration.Sampling.rationalExperiment] using hnot

end SixBirdsBH.Singularity.C2.SchwarzschildSource
