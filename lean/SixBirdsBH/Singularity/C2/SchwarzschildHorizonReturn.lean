import SixBirdsBH.Singularity.C2.SchwarzschildSource
import SixBirdsBH.Singularity.C2.CausalCurveReturn
import SixBirdsQGGR.Continuum.KruskalTwoEndCausalGeometry

/-! Actual original-source readout return to the independently constructed
Schwarzschild two-end conformal completion. Native one-sided finite future
prefixes followed by genuine physical-exterior conformal tails have exactly
the same boundary-past readouts as the delivered global completion protocol.
Their no-escape frontier returns to its actual quotient frontier and full
bifurcation sphere. No equality of entire global curve classes is required.

The completion has its actual analytic metric, reciprocal-radius defining
function and regular future-null zero components. Their identification with
the physical frontier and infinite areal-radius limit is proved below.
This constructs the chosen conformal-completion future-null-infinity readout;
it does not assert unique completions, all curve conventions, maximality,
Lipschitz-class completeness, Kerr or evaporation.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Classical Topology

namespace SixBirdsBH.Singularity.C2.SchwarzschildHorizonReturn
open SixBirdsQGGR.Continuum
open C2GlobalSphere C2KruskalConformalEnd C2KruskalTwoEndOverlap
open CausalCurveReturn

/-- Actual physical native map of the chosen end. Left is the independently
proved native-swap metric/Future symmetry, not a new target carrier. -/
def endNative (M : ℝ) (b : Bool) (z : EndSpace) : ProductSpace :=
  if b then swapProduct (C2KruskalConformalEnd.toNative M z)
  else C2KruskalConformalEnd.toNative M z

/-- An actual one-sided finite source prefix, then an actual conformal tail:
C1 end curve, physical exterior on [0,1), actual derivatives/Future cone,
and actual terminal R=0. No coordinate sign, past or horizon is a field. -/
def SourceEndReach (M : ℝ) (hM : 0 < M) (b : Bool) (x : FullTarget) : Prop :=
  ∃ (y : FullTarget) (c : EndCurve M), OneSidedCausal M hM x y ∧
    endNative M b (c.curve 0) = y.val

/-- Consume the already-paid one-sided finite causal-class return at the
actual conformal-prefix interface; do not reprove its native invariant. -/
theorem source_right_iff_native_end (M : ℝ) (hM : 0 < M) (x : FullTarget) :
    SourceEndReach M hM false x ↔ ReachesRightEnd M hM x := by
  constructor
  · rintro ⟨y,c,hxy,he⟩
    exact ⟨y,c,(oneSidedCausal_iff_native M hM x y).mp hxy,he⟩
  · rintro ⟨y,c,hxy,he⟩
    exact ⟨y,c,(oneSidedCausal_iff_native M hM x y).mpr hxy,he⟩

theorem source_right_iff (M : ℝ) (hM : 0 < M) (x : FullTarget) :
    SourceEndReach M hM false x ↔ fullTargetU x < 0 :=
  (source_right_iff_native_end M hM x).trans (reachesRightEnd_iff M hM x)

/-- Literal left-end return on the original x, with the original finite
prefix x->y. Only the actual end map uses the native coordinate swap. -/
theorem source_left_iff (M : ℝ) (hM : 0 < M) (x : FullTarget) :
    SourceEndReach M hM true x ↔ fullTargetV x < 0 := by
  constructor
  · rintro ⟨y,c,hxy,he⟩
    have hy : fullTargetV y < 0 := by
      change y.val.1 1 < 0
      rw [← he]
      change -Real.exp (-((c.curve 0).1 0/(4*M))) < 0
      exact neg_neg_of_pos (Real.exp_pos _)
    exact (oneSidedCausal_invariant hxy).2.1.trans_lt hy
  · intro hx
    let y : FullTarget := ⟨(angles (max (fullTargetU x) 1) (fullTargetV x),x.val.2),by
      change max (fullTargetU x) 1 * fullTargetV x < 1
      have hp : 0 < max (fullTargetU x) 1 :=
        lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      exact (mul_neg_of_pos_of_neg hp hx).trans (by norm_num)⟩
    have hyV : fullTargetU (nativeSwap y) < 0 := by
      simpa [y,nativeSwap_U,fullTargetV,angles] using hx
    have hyU : 0 < fullTargetV (nativeSwap y) := by
      simpa [y,nativeSwap_V,fullTargetU,angles] using
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right (fullTargetU x) 1))
    let z := fromNative M hM (nativeSwap y)
    have hz : z ∈ exteriorDomain M := by
      have hr : 2*M < productRadius M hM (nativeSwap y).val :=
        (horizon_lt_productRadius_iff M hM (nativeSwap y).property).mpr
          (mul_neg_of_neg_of_pos hyV hyU)
      refine ⟨((native_inverse_return M hM).2 (nativeSwap y) hyV).1,?_⟩
      exact (inv_lt_inv₀ (productRadius_positive M hM (nativeSwap y).property)
        (by positivity : (0 : ℝ) < 2*M)).mpr hr
    refine ⟨y,radialEndCurve M z hz,?_,?_⟩
    · apply (oneSidedCausal_iff_native M hM x y).mpr
      apply nativeCausal_of_same_angle x y rfl
      · simpa [y,fullTargetU,angles] using le_max_left (fullTargetU x) 1
      · simp [y,fullTargetV,angles]
    · have he : (radialEndCurve M z hz).curve 0 = z := by
        change (z.1 + (0 : ℝ) • angles 0 (-omega z),z.2) = z
        simp
      change swapProduct (C2KruskalConformalEnd.toNative M ((radialEndCurve M z hz).curve 0)) = y.val
      have hreturn := ((native_inverse_return M hM).2 (nativeSwap y) hyV).2
      rw [he,hreturn]
      exact congrArg Subtype.val (nativeSwap_involutive y)

/-- Equality of the requested causal-past readouts, without the unnecessary
claim that all complete global causal relations/classes are identical. -/
theorem source_end_iff_actual_past (M : ℝ) (hM : 0 < M) (b : Bool) (x : FullTarget) :
    SourceEndReach M hM b x ↔ C2KruskalTwoEndCausalGeometry.ActualPast M hM b
      (C2KruskalTwoEndQuotient.intoNative M hM x) := by
  cases b
  · exact (source_right_iff M hM x).trans
      (C2KruskalTwoEndCausalGeometry.actual_right_causal_past_iff M hM x).symm
  · exact (source_left_iff M hM x).trans
      (C2KruskalTwoEndCausalGeometry.actual_left_causal_past_iff M hM x).symm

def SourceEscapes (M : ℝ) (hM : 0 < M) (x : FullTarget) : Prop :=
  SourceEndReach M hM false x ∨ SourceEndReach M hM true x

/-- Return the formerly merely native radius-escape readout to actual
right/left conformal-end reachability, on the WHOLE genuine native carrier. -/
theorem native_escape_iff_source_ends (M : ℝ) (hM : 0 < M) (x : FullTarget) :
    NativeRadiusEscapes M hM x.val ↔ SourceEscapes M hM x := by
  rw [nativeRadiusEscapes_iff M hM x.val x.property]
  exact (or_congr (source_right_iff M hM x).symm (source_left_iff M hM x).symm)

theorem native_escape_iff_actual_boundary_past (M : ℝ) (hM : 0 < M) (x : FullTarget) :
    NativeRadiusEscapes M hM x.val ↔
      C2KruskalTwoEndCausalGeometry.ActualRightPast M hM
        (C2KruskalTwoEndQuotient.intoNative M hM x) ∨
      C2KruskalTwoEndCausalGeometry.ActualLeftPast M hM
        (C2KruskalTwoEndQuotient.intoNative M hM x) :=
  (native_escape_iff_source_ends M hM x).trans
    (or_congr (source_end_iff_actual_past M hM false x)
      (source_end_iff_actual_past M hM true x))

/-- Independent source no-escape set; no sign/horizon clause is its definition. -/
def SourceBlackRegion (M : ℝ) (hM : 0 < M) : Set FullTarget :=
  {x | ¬ SourceEscapes M hM x}

theorem source_black_match (M : ℝ) (hM : 0 < M) :
    SourceBlackRegion M hM = C2KruskalTwoEndCausalGeometry.NativeBlackRegion M hM := by
  ext x
  change (¬(SourceEndReach M hM false x ∨ SourceEndReach M hM true x)) ↔ _
  rw [source_right_iff,source_left_iff,C2KruskalTwoEndCausalGeometry.actual_native_black_iff]
  simp only [not_or,not_lt]

/-- Exact frontier matching in the original native topology and the actual
two-end quotient topology, transported through the actual open embedding. -/
theorem source_frontier_match (M : ℝ) (hM : 0 < M) :
    frontier (SourceBlackRegion M hM) = C2KruskalTwoEndQuotient.intoNative M hM ⁻¹'
      C2KruskalTwoEndCausalGeometry.EventHorizon M hM := by
  rw [source_black_match]
  exact (C2KruskalTwoEndCausalGeometry.global_frontier_native_preimage M hM).symm

theorem source_global_event_frontier (M : ℝ) (hM : 0 < M) :
    C2KruskalTwoEndCausalGeometry.EventHorizon M hM =
      C2KruskalTwoEndQuotient.intoNative M hM '' frontier (SourceBlackRegion M hM) := by
  rw [source_black_match,C2KruskalTwoEndCausalGeometry.actual_native_black_frontier]
  exact C2KruskalTwoEndCausalGeometry.actual_global_event_horizon M hM

/-- The actual quotient frontier's two resulting future halves intersect
in the complete sphere, retaining every physical angle and both poles. -/
theorem actual_bifurcation_return (M : ℝ) (hM : 0 < M) :
    (C2KruskalTwoEndQuotient.intoNative M hM ''
      {x : FullTarget | fullTargetU x = 0 ∧ 0 ≤ fullTargetV x}) ∩
    (C2KruskalTwoEndQuotient.intoNative M hM ''
      {x : FullTarget | fullTargetV x = 0 ∧ 0 ≤ fullTargetU x}) =
      Set.range (fun q : Sphere => C2KruskalTwoEndQuotient.intoNative M hM
        (fullTargetBifurcation q)) :=
  C2KruskalTwoEndCausalGeometry.actual_global_horizon_intersection M hM

/-- An actually inhabited global frontier, not merely a conditional record. -/
theorem actual_event_frontier_nonempty (M : ℝ) (hM : 0 < M) :
    (C2KruskalTwoEndCausalGeometry.EventHorizon M hM).Nonempty := by
  refine ⟨C2KruskalTwoEndQuotient.intoNative M hM (fullTargetBifurcation north),?_⟩
  rw [C2KruskalTwoEndCausalGeometry.actual_global_event_horizon]
  refine ⟨fullTargetBifurcation north,Or.inl ?_,rfl⟩
  simp [fullTargetBifurcation,fullTargetU,fullTargetV,bifurcationSphere,angles]

/-- Literal original EF source readout, at the same mass/source point and
clock map already proved by SchwarzschildSource. The geometric receiver/end
is not thereby a Hawking-radiation observable. -/
theorem original_EF_boundary_past_iff_exterior (M : ℝ) (hM : 0 < M)
    (x : SchwarzschildSource.Coord) (hx : x ∈ SchwarzschildSource.sourceDomain) :
    (C2KruskalTwoEndCausalGeometry.ActualRightPast M hM
        (C2KruskalTwoEndQuotient.intoNative M hM (SchwarzschildSource.targetPoint M hM x hx)) ∨
      C2KruskalTwoEndCausalGeometry.ActualLeftPast M hM
        (C2KruskalTwoEndQuotient.intoNative M hM (SchwarzschildSource.targetPoint M hM x hx))) ↔
      2*M < x 1 :=
  (native_escape_iff_actual_boundary_past M hM (SchwarzschildSource.targetPoint M hM x hx)).symm.trans
    (SchwarzschildSource.native_escape_iff_original_exterior M hM x hx)

/-- Actual original source event-horizon readout at r=2M, on its explicit
positive-V Euler overlap. This chart does not contain the bifurcation sphere. -/
theorem original_EF_event_frontier_iff (M : ℝ) (hM : 0 < M)
    (x : SchwarzschildSource.Coord) (hx : x ∈ SchwarzschildSource.sourceDomain) :
    C2KruskalTwoEndQuotient.intoNative M hM (SchwarzschildSource.targetPoint M hM x hx) ∈
      C2KruskalTwoEndCausalGeometry.EventHorizon M hM ↔ x 1 = 2*M := by
  constructor
  · intro h
    rw [C2KruskalTwoEndCausalGeometry.actual_global_event_horizon] at h
    rcases h with ⟨y,hy,he⟩
    have heq : y = SchwarzschildSource.targetPoint M hM x hx :=
      (C2KruskalTwoEndQuotient.native_eq_iff M hM _ _).mp he
    subst y
    have hr : productRadius M hM (SchwarzschildSource.toGlobal M x) = 2*M := by
      apply product_horizon_radius
      exact hy.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    rw [SchwarzschildSource.areal_radius_return M hM hx] at hr
    exact hr
  · intro hr
    rw [C2KruskalTwoEndCausalGeometry.actual_global_event_horizon]
    refine ⟨SchwarzschildSource.targetPoint M hM x hx,Or.inl ⟨?_,
      (SchwarzschildSource.positive_V M hM x hx).le⟩,rfl⟩
    change C2Kruskal.radialF M (x 1) * Real.exp (-(x 0/(4*M))) = 0
    rw [hr]
    simp [C2Kruskal.radialF,ne_of_gt hM]

/-- The actual original last H9 event remains at its proved affine clock
and radius, and is outside BOTH actual quotient boundary pasts. -/
theorem original_last_H9_no_boundary_past (p : Calibration.Sampling.Experiment)
    (htheta : p.theta0 ∈ Ioo (0 : ℝ) Real.pi)
    (hphi : p.phi0 ∈ Ioo (-Real.pi) Real.pi) :
    ∃ j s, Calibration.Exit.lastIndex p = some j ∧
      Calibration.Exit.lastSample p = some s ∧
      Calibration.Sampling.sourceLens p (Calibration.Sampling.sourceTrace p j) = some s ∧
      ∃ z : FullTarget, z.val = SchwarzschildSource.toGlobal p.M s.position ∧
        productRadius p.M (by linarith [p.radius_pos,p.initially_trapped]) z.val =
          p.r0-p.kappa*Calibration.Exit.lastTime p ∧
        ¬ (C2KruskalTwoEndCausalGeometry.ActualRightPast p.M
          (by linarith [p.radius_pos,p.initially_trapped])
          (C2KruskalTwoEndQuotient.intoNative p.M (by linarith [p.radius_pos,p.initially_trapped]) z) ∨
          C2KruskalTwoEndCausalGeometry.ActualLeftPast p.M
          (by linarith [p.radius_pos,p.initially_trapped])
          (C2KruskalTwoEndQuotient.intoNative p.M (by linarith [p.radius_pos,p.initially_trapped]) z)) ∧
        0 < p.r0/p.kappa-Calibration.Exit.lastTime p ∧
        p.r0/p.kappa-Calibration.Exit.lastTime p ≤ p.delta/p.kappa := by
  obtain ⟨j,s,hj,hs,hsource,z,hz,hrad,hnot,hgap,hupper⟩ :=
    SchwarzschildSource.last_H9_source_return p htheta hphi
  have hM : 0 < p.M := by linarith [p.radius_pos,p.initially_trapped]
  exact ⟨j,s,hj,hs,hsource,z,hz,hrad,
    fun h => hnot ((native_escape_iff_actual_boundary_past p.M hM z).mpr h),hgap,hupper⟩

/-- The physical spacetime is the ACTUAL native image, independently of
any causal past or desired horizon. -/
def physicalImage (M : ℝ) (hM : 0 < M) : Set (C2KruskalTwoEndQuotient.Glued M hM) :=
  Set.range (C2KruskalTwoEndQuotient.intoNative M hM)

/-- The chosen asymptotic boundary is the actual boundary of the physical
image in the constructed conformal completion. Its null/future and infinite
radius meaning are earned below and by the imported genuine metric laws. -/
def futureNullInfinity (M : ℝ) (hM : 0 < M) : Set (C2KruskalTwoEndQuotient.Glued M hM) :=
  frontier (physicalImage M hM)

/-- Every point of either literal zero component is reached by an actual
future C1/nonzero true-velocity curve from the physical positive image.
This distinguishes these added FUTURE ends from arbitrary boundary labels. -/
theorem every_zero_point_future_approached (M : ℝ) (hM : 0 < M) (b : Bool)
    (a : C2KruskalTwoEndDefiningFunction.BoundaryParam) :
    ∃ c : C2KruskalTwoEndCausalBarriers.ActualFutureArc M hM,
      c.curve 1 = C2KruskalTwoEndCausalGeometry.endZero M hM b a ∧
      ∀ t ∈ Ico (0 : ℝ) 1, c.curve t ∈ physicalImage M hM := by
  let z : EndSpace := (angles a.1 1,a.2)
  have hz : 0 < omega z := by norm_num [z,omega,angles]
  have he : C2KruskalTwoEndCausalGeometry.endSegment z 1 =
      C2KruskalTwoEndDefiningFunction.zeroSection a := by
    apply Prod.ext
    · ext i
      fin_cases i <;>
        simp [C2KruskalTwoEndCausalGeometry.endSegment,z,
          C2KruskalTwoEndDefiningFunction.zeroSection,omega,angles]
    · rfl
  refine ⟨C2KruskalTwoEndCausalGeometry.radialActualArc M hM b z hz,?_,?_⟩
  · exact congrArg (C2KruskalTwoEndCausalGeometry.endMap M hM b) he
  · intro t ht
    rw [physicalImage,C2KruskalTwoEndDefiningFunction.physical_image_eq_positive]
    exact (C2KruskalTwoEndCausalGeometry.actual_radial_end_arc M hM b z hz).2.2 t ht

private theorem zero_point_mem_physical_closure (M : ℝ) (hM : 0 < M) (b : Bool)
    (a : C2KruskalTwoEndDefiningFunction.BoundaryParam) :
    C2KruskalTwoEndCausalGeometry.endZero M hM b a ∈ closure (physicalImage M hM) := by
  obtain ⟨c,he,hphysical⟩ := every_zero_point_future_approached M hM b a
  have hone : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨zero_le_one,le_rfl⟩
  have hm := mem_closure_image c.regular.continuous.continuousAt hone
  have hs : c.curve '' Ico (0 : ℝ) 1 ⊆ physicalImage M hM := by
    rintro _ ⟨t,ht,rfl⟩
    exact hphysical t ht
  rw [← he]
  exact closure_mono hs hm

/-- Actual physical completion, including its boundary; negative-R auxiliary
extension points are excluded by this proved closure equality. -/
theorem physical_image_closure (M : ℝ) (hM : 0 < M) :
    closure (physicalImage M hM) =
      {q | 0 ≤ C2KruskalTwoEndDefiningFunction.conformalFactor M hM q} := by
  have hc := (C2KruskalTwoEndDefiningFunction.actual_conformal_factor_descent M hM).1
  apply Subset.antisymm
  · apply closure_minimal
    · intro q hq
      have hp : 0 < C2KruskalTwoEndDefiningFunction.conformalFactor M hM q :=
        (Set.ext_iff.mp (C2KruskalTwoEndDefiningFunction.physical_image_eq_positive M hM) q).mp hq
      exact hp.le
    · exact isClosed_le continuous_const hc
  · intro q hq
    change 0 ≤ C2KruskalTwoEndDefiningFunction.conformalFactor M hM q at hq
    rcases lt_or_eq_of_le hq with hp | hz
    · exact subset_closure
        ((Set.ext_iff.mp (C2KruskalTwoEndDefiningFunction.physical_image_eq_positive M hM) q).mpr hp)
    · rcases (C2KruskalTwoEndDefiningFunction.zero_locus_point_return M hM q).mp hz.symm with
        ⟨a,rfl⟩ | ⟨a,rfl⟩
      · exact zero_point_mem_physical_closure M hM false a
      · exact zero_point_mem_physical_closure M hM true a

/-- The physical conformal boundary is EXACTLY the existing regular zero
locus, rather than a zero set merely named as an asymptotic boundary. -/
theorem physical_frontier_is_zero (M : ℝ) (hM : 0 < M) :
    futureNullInfinity M hM = C2KruskalTwoEndDefiningFunction.zeroLocus M hM := by
  have hc := (C2KruskalTwoEndDefiningFunction.actual_conformal_factor_descent M hM).1
  have ho : IsOpen (physicalImage M hM) := by
    rw [physicalImage,C2KruskalTwoEndDefiningFunction.physical_image_eq_positive]
    exact isOpen_lt continuous_const hc
  unfold futureNullInfinity
  rw [ho.frontier_eq,physical_image_closure]
  ext q
  change (0 ≤ C2KruskalTwoEndDefiningFunction.conformalFactor M hM q ∧
    q ∉ physicalImage M hM) ↔ C2KruskalTwoEndDefiningFunction.conformalFactor M hM q = 0
  rw [physicalImage,C2KruskalTwoEndDefiningFunction.physical_image_eq_positive]
  simp only [Set.mem_setOf_eq,not_lt]
  constructor
  · rintro ⟨hp,hn⟩
    exact le_antisymm hn hp
  · intro hz
    rw [hz]
    exact ⟨le_rfl,le_rfl⟩

theorem future_infinity_boundary_components (M : ℝ) (hM : 0 < M) :
    futureNullInfinity M hM = C2KruskalTwoEndDefiningFunction.rightBoundary M hM ∪
      C2KruskalTwoEndDefiningFunction.leftBoundary M hM :=
  (physical_frontier_is_zero M hM).trans
    (C2KruskalTwoEndDefiningFunction.zero_locus_eq M hM)

/-- Literal whole-end half-space/zero model of the chosen physical
completion: in BOTH genuine open end embeddings it is R>=0 with boundary
R=0, on the whole real retarded time and whole actual sphere. -/
theorem physical_end_boundary_model (M : ℝ) (hM : 0 < M) (b : Bool) :
    (C2KruskalTwoEndCausalGeometry.endMap M hM b ⁻¹' closure (physicalImage M hM) =
      {z : EndSpace | 0 ≤ omega z}) ∧
    (C2KruskalTwoEndCausalGeometry.endMap M hM b ⁻¹' futureNullInfinity M hM =
      C2KruskalConformalEnd.boundary) := by
  cases b <;> constructor <;> ext z <;>
    simp [physical_image_closure,physical_frontier_is_zero,
      C2KruskalTwoEndCausalGeometry.endMap,C2KruskalTwoEndDefiningFunction.zeroLocus,
      C2KruskalConformalEnd.boundary,C2KruskalTwoEndDefiningFunction.factor_right,
      C2KruskalTwoEndDefiningFunction.factor_left]

/-- Every native approach to this actual boundary has unbounded areal radius.
This uses the earned Omega=1/r identity; no infinity readout is a premise. -/
theorem native_radius_infinite_at_future_boundary {A : Type*} (M : ℝ) (hM : 0 < M)
    (l : Filter A) (f : A → FullTarget) (q : C2KruskalTwoEndQuotient.Glued M hM)
    (hq : q ∈ futureNullInfinity M hM)
    (hf : Tendsto (fun i => C2KruskalTwoEndQuotient.intoNative M hM (f i)) l (𝓝 q)) :
    Tendsto (fun i => productRadius M hM (f i).val) l atTop := by
  have hz : C2KruskalTwoEndDefiningFunction.conformalFactor M hM q = 0 := by
    rw [physical_frontier_is_zero] at hq
    exact hq
  have hc := (C2KruskalTwoEndDefiningFunction.actual_conformal_factor_descent M hM).1
  have ho : Tendsto (fun i => C2KruskalTwoEndDefiningFunction.conformalFactor M hM
      (C2KruskalTwoEndQuotient.intoNative M hM (f i))) l (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [hz] using (hc.tendsto q).comp hf
    · apply Filter.Eventually.of_forall
      intro i
      rw [C2KruskalTwoEndDefiningFunction.factor_native]
      exact inv_pos.mpr (productRadius_positive M hM (f i).property)
  simpa only [Function.comp_def,C2KruskalTwoEndDefiningFunction.factor_native,
    C2KruskalGluedConformalEnd.nativeOmega,inv_inv]
    using tendsto_inv_nhdsGT_zero.comp ho

/-- Actual causal past of the proved physical future-null boundary, in the
chosen genuine finite C1/nonzero/Omega>=0 completion curve convention. -/
def FutureInfinityPast (M : ℝ) (hM : 0 < M) (q : C2KruskalTwoEndQuotient.Glued M hM) : Prop :=
  ∃ y, y ∈ futureNullInfinity M hM ∧ C2KruskalTwoEndCausalGeometry.ActualCausal M hM q y

theorem future_infinity_past_iff_boundary_pasts (M : ℝ) (hM : 0 < M)
    (q : C2KruskalTwoEndQuotient.Glued M hM) :
    FutureInfinityPast M hM q ↔ C2KruskalTwoEndCausalGeometry.ActualRightPast M hM q ∨
      C2KruskalTwoEndCausalGeometry.ActualLeftPast M hM q := by
  constructor
  · rintro ⟨y,hy,hqy⟩
    rw [future_infinity_boundary_components] at hy
    rcases hy with hr | hl
    · exact Or.inl ⟨y,hr,hqy⟩
    · exact Or.inr ⟨y,hl,hqy⟩
  · rintro (⟨y,hy,hqy⟩ | ⟨y,hy,hqy⟩)
    · refine ⟨y,?_,hqy⟩
      rw [future_infinity_boundary_components]
      exact Or.inl hy
    · refine ⟨y,?_,hqy⟩
      rw [future_infinity_boundary_components]
      exact Or.inr hy

/-- Independent physical black set: closure of the actual physical image,
with no causal return to its proved future-null infinity. -/
def PhysicalBlackRegion (M : ℝ) (hM : 0 < M) : Set (C2KruskalTwoEndQuotient.Glued M hM) :=
  {q | q ∈ closure (physicalImage M hM) ∧ ¬ FutureInfinityPast M hM q}

def PhysicalEventHorizon (M : ℝ) (hM : 0 < M) : Set (C2KruskalTwoEndQuotient.Glued M hM) :=
  frontier (PhysicalBlackRegion M hM)

theorem physical_black_match (M : ℝ) (hM : 0 < M) :
    PhysicalBlackRegion M hM = C2KruskalTwoEndCausalGeometry.GlobalBlackRegion M hM := by
  ext q
  change (q ∈ closure (physicalImage M hM) ∧ ¬FutureInfinityPast M hM q) ↔
    (0 ≤ C2KruskalTwoEndDefiningFunction.conformalFactor M hM q ∧
      ¬(C2KruskalTwoEndCausalGeometry.ActualRightPast M hM q ∨
        C2KruskalTwoEndCausalGeometry.ActualLeftPast M hM q))
  rw [physical_image_closure,future_infinity_past_iff_boundary_pasts]
  rfl

theorem physical_event_horizon_match (M : ℝ) (hM : 0 < M) :
    PhysicalEventHorizon M hM = C2KruskalTwoEndCausalGeometry.EventHorizon M hM := by
  unfold PhysicalEventHorizon
  rw [physical_black_match]
  rfl

/-- Original source readout returned to the PROVED physical future boundary,
not just a renamed auxiliary zero-section predicate. -/
theorem original_EF_future_infinity_iff (M : ℝ) (hM : 0 < M)
    (x : SchwarzschildSource.Coord) (hx : x ∈ SchwarzschildSource.sourceDomain) :
    FutureInfinityPast M hM (C2KruskalTwoEndQuotient.intoNative M hM
      (SchwarzschildSource.targetPoint M hM x hx)) ↔ 2*M < x 1 :=
  (future_infinity_past_iff_boundary_pasts M hM _).trans
    (original_EF_boundary_past_iff_exterior M hM x hx)

theorem original_EF_physical_event_horizon_iff (M : ℝ) (hM : 0 < M)
    (x : SchwarzschildSource.Coord) (hx : x ∈ SchwarzschildSource.sourceDomain) :
    C2KruskalTwoEndQuotient.intoNative M hM (SchwarzschildSource.targetPoint M hM x hx) ∈
      PhysicalEventHorizon M hM ↔ x 1 = 2*M := by
  rw [physical_event_horizon_match]
  exact original_EF_event_frontier_iff M hM x hx

/-- The chosen physical event horizon is the actual two future half-axes;
their intersection is the complete bifurcation sphere returned above. -/
theorem physical_event_horizon_axes (M : ℝ) (hM : 0 < M) :
    PhysicalEventHorizon M hM = C2KruskalTwoEndQuotient.intoNative M hM ''
      {x : FullTarget | (fullTargetU x = 0 ∧ 0 ≤ fullTargetV x) ∨
        (fullTargetV x = 0 ∧ 0 ≤ fullTargetU x)} :=
  (physical_event_horizon_match M hM).trans
    (C2KruskalTwoEndCausalGeometry.actual_global_event_horizon M hM)

theorem native_escape_iff_future_infinity (M : ℝ) (hM : 0 < M) (x : FullTarget) :
    NativeRadiusEscapes M hM x.val ↔ FutureInfinityPast M hM
      (C2KruskalTwoEndQuotient.intoNative M hM x) :=
  (native_escape_iff_actual_boundary_past M hM x).trans
    (future_infinity_past_iff_boundary_pasts M hM _).symm

/-- Actual original-source black membership, not just a returned native
sign test. Equality includes the future horizon on the positive-V overlap. -/
theorem original_EF_physical_black_iff (M : ℝ) (hM : 0 < M)
    (x : SchwarzschildSource.Coord) (hx : x ∈ SchwarzschildSource.sourceDomain) :
    C2KruskalTwoEndQuotient.intoNative M hM (SchwarzschildSource.targetPoint M hM x hx) ∈
      PhysicalBlackRegion M hM ↔ x 1 ≤ 2*M := by
  constructor
  · intro h
    exact le_of_not_gt (fun hr => h.2 ((original_EF_future_infinity_iff M hM x hx).mpr hr))
  · intro hr
    refine ⟨subset_closure ⟨SchwarzschildSource.targetPoint M hM x hx,rfl⟩,?_⟩
    intro h
    exact not_lt_of_ge hr ((original_EF_future_infinity_iff M hM x hx).mp h)

/-- Concrete H9 return to the chosen physical black set: the actual last
source sample, old affine radius/clock and both original error bounds are
retained while the end-past readout now refers to the proved physical frontier. -/
theorem original_last_H9_physical_black (p : Calibration.Sampling.Experiment)
    (htheta : p.theta0 ∈ Ioo (0 : ℝ) Real.pi)
    (hphi : p.phi0 ∈ Ioo (-Real.pi) Real.pi) :
    ∃ j s, Calibration.Exit.lastIndex p = some j ∧
      Calibration.Exit.lastSample p = some s ∧
      Calibration.Sampling.sourceLens p (Calibration.Sampling.sourceTrace p j) = some s ∧
      ∃ z : FullTarget, z.val = SchwarzschildSource.toGlobal p.M s.position ∧
        productRadius p.M (by linarith [p.radius_pos,p.initially_trapped]) z.val =
          p.r0-p.kappa*Calibration.Exit.lastTime p ∧
        C2KruskalTwoEndQuotient.intoNative p.M (by all_goals linarith [p.radius_pos,p.initially_trapped]) z ∈
          PhysicalBlackRegion p.M (by linarith [p.radius_pos,p.initially_trapped]) ∧
        0 < p.r0/p.kappa-Calibration.Exit.lastTime p ∧
        p.r0/p.kappa-Calibration.Exit.lastTime p ≤ p.delta/p.kappa := by
  obtain ⟨j,s,hj,hs,hsource,z,hz,hrad,hnot,hgap,hupper⟩ :=
    original_last_H9_no_boundary_past p htheta hphi
  have hM : 0 < p.M := by linarith [p.radius_pos,p.initially_trapped]
  refine ⟨j,s,hj,hs,hsource,z,hz,hrad,⟨subset_closure ⟨z,rfl⟩,?_⟩,hgap,hupper⟩
  intro h
  exact hnot ((future_infinity_past_iff_boundary_pasts p.M hM _).mp h)

end SixBirdsBH.Singularity.C2.SchwarzschildHorizonReturn
