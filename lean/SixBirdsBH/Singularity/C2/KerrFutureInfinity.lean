import SixBirdsBH.Singularity.C2.KerrCapacityConsumer

/-! A genuine conformal collar for the chosen LEFT Kerr future null infinity.
The physical map uses incoming native EF (true,(0,true)), whose native future
has negative EF-time orientation. Its future outgoing nulls have constant
incoming native w and increasing physical r. The collar uses R=1/r, genuine
S² and its actual tangent fibers, including both poles and either spin sign.

The signed extension through R=0 is used to prove analytic regularity; only
R>=0 belongs to the completed physical collar. The local metric, actual
inversion differential, native pullback, null boundary and future approaches
are constructed below. The global native gluing with a positive cutoff
conformal factor is derived in the companion note, not assumed as a field. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 1500
noncomputable section
open Set Function Filter
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace BigOperators

namespace SixBirdsBH.Singularity.C2.KerrFutureInfinity
open SixBirdsQGGR.Continuum
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
open C2KerrAttachedHausdorff C2KerrAttachedRadius
open C2CarterRegularEF.Patches

abbrev Collar := ProductSpace
abbrev Native (x : Collar) := TangentSpace ProductModel x
def incoming : Chart := (true,(0,true))
def outgoing : Chart := (false,(0,false))

theorem chosen_end_partner : other .exterior outgoing = incoming := rfl

def R (x : Collar) : ℝ := x.1 1
def B (a : ℝ) (x : Collar) : ℝ := 1+a^2*(R x)^2*((x.2 : E3) 2)^2
def Hhat (M a : ℝ) (x : Collar) : ℝ := 2*M*R x/B a x

theorem B_ge_one (a : ℝ) (x : Collar) : 1 ≤ B a x := by
  unfold B
  nlinarith [sq_nonneg (a * R x * ((x.2 : E3) 2))]

theorem B_positive (a : ℝ) (x : Collar) : 0 < B a x :=
  lt_of_lt_of_le (by norm_num) (B_ge_one a x)

/-- Explicit conformal null coframe. No inverse radius occurs in it. -/
def N (a : ℝ) (x : Collar) (u : Fiber x) : ℝ := u.1 0-a*axial x.2 u.2
def L (M a : ℝ) (x : Collar) (u : Fiber x) : ℝ :=
  u.1 1+a*(R x)^2*axial x.2 u.2+(R x)^2*(1-Hhat M a x)/2*N a x u
def metric (M a : ℝ) (x : Collar) (u v : Fiber x) : ℝ :=
  B a x*round x.2 u.2 v.2-(N a x u*L M a x v+L M a x u*N a x v)

theorem metric_symmetric (M a : ℝ) (x : Collar) (u v : Fiber x) :
    metric M a x u v = metric M a x v u := by
  rw [metric,metric,round_symmetric]
  ring

def coframe (M a : ℝ) (x : Collar) (u : Fiber x) : Fiber x :=
  (angles (N a x u) (-L M a x u),u.2)
def inverseCoframe (M a : ℝ) (x : Collar) (y : Fiber x) : Fiber x :=
  (angles (y.1 0+a*axial x.2 y.2)
    (-y.1 1-a*(R x)^2*axial x.2 y.2-(R x)^2*(1-Hhat M a x)/2*y.1 0),y.2)

theorem coframe_inverse (M a : ℝ) (x : Collar) (y : Fiber x) :
    coframe M a x (inverseCoframe M a x y) = y := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp only [coframe,inverseCoframe,N,L,angles,
      Matrix.cons_val_zero,Matrix.cons_val_one] <;> ring <;> simp
  · rfl

theorem inverse_coframe (M a : ℝ) (x : Collar) (u : Fiber x) :
    inverseCoframe M a x (coframe M a x u) = u := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp only [coframe,inverseCoframe,N,L,angles,
      Matrix.cons_val_zero,Matrix.cons_val_one] <;> ring <;> simp
  · rfl

/-- Actual invertible null coframe on each genuine four-dimensional fiber.
No smooth global angular orthonormal frame is asserted or needed. -/
def coframeEquiv (M a : ℝ) (x : Collar) : Fiber x ≃ₗ[ℝ] Fiber x where
  toFun := coframe M a x
  invFun := inverseCoframe M a x
  left_inv := inverse_coframe M a x
  right_inv := coframe_inverse M a x
  map_add' := by
    intro u v
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [coframe,N,L,map_add,angles] <;> ring
    · rfl
  map_smul' := by
    intro c u
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [coframe,N,L,map_smul,angles,smul_eq_mul] <;> ring
    · rfl

theorem coframe_metric (M a : ℝ) (x : Collar) (u v : Fiber x) :
    metric M a x u v = Null.pairing x.2 0 1 (Real.sqrt (B a x)) 1
      (coframe M a x u) (coframe M a x v) := by
  simp only [metric,Null.pairing,Null.L,Null.N,coframe,angles,
    Matrix.cons_val_zero,Matrix.cons_val_one,LinearMap.zero_apply,
    sub_zero,one_mul,sub_self,zero_div,zero_mul,mul_zero]
  rw [Real.sq_sqrt (B_positive a x).le]
  ring

theorem metric_nondegenerate (M a : ℝ) (x : Collar) (u : Fiber x)
    (hu : ∀ v : Fiber x, metric M a x u v = 0) : u = 0 := by
  have hz : coframe M a x u = 0 := by
    apply Null.pairing_nondegenerate x.2 0 1 (Real.sqrt (B a x)) 1
      (Real.sqrt_pos.mpr (B_positive a x)) (by norm_num)
    intro y
    have h := hu (inverseCoframe M a x y)
    rw [coframe_metric,coframe_inverse] at h
    exact h
  apply (coframeEquiv M a x).injective
  simpa only [map_zero] using hz

def lorentzFrame (M a : ℝ) (x : Collar) : Null.Coord ≃ₗ[ℝ] Fiber x :=
  (Null.frameEquiv x.2 0 1 (Real.sqrt (B a x)) 1
    (Real.sqrt_pos.mpr (B_positive a x)) (by norm_num)).trans (coframeEquiv M a x).symm

theorem lorentz_signature (M a : ℝ) (x : Collar) (y z : Null.Coord) :
    metric M a x (lorentzFrame M a x y) (lorentzFrame M a x z) =
      -y 0*z 0+y 1*z 1+y 2*z 2+y 3*z 3 := by
  rw [coframe_metric]
  change Null.pairing x.2 0 1 (Real.sqrt (B a x)) 1
    ((coframeEquiv M a x) ((coframeEquiv M a x).symm _))
    ((coframeEquiv M a x) ((coframeEquiv M a x).symm _)) = _
  rw [(coframeEquiv M a x).apply_symm_apply,(coframeEquiv M a x).apply_symm_apply]
  exact Null.frame_pairing x.2 0 1 (Real.sqrt (B a x)) 1
    (Real.sqrt_pos.mpr (B_positive a x)) (by norm_num) y z

/-! Analytic coefficients in ACTUAL stereographic inverse-derivative frames.
The arbitrary pointwise Lorentz frame above is not used for this claim. -/
abbrev Stereo := C2GlobalSphere.StereoCoordinates
def angularVector (i : Fin 4) : E2 := angles (Null.basisVector i 2) (Null.basisVector i 3)
def chartN (a : ℝ) (p : Sphere) (z : Stereo) (i : Fin 4) : ℝ :=
  Null.basisVector i 0-a*stereoAxial p (angularVector i) z.2
def chartL (M a : ℝ) (p : Sphere) (z : Stereo) (i : Fin 4) : ℝ :=
  Null.basisVector i 1+a*(z.1 1)^2*stereoAxial p (angularVector i) z.2+
    (z.1 1)^2*(1-Hhat M a (C2GlobalSphereVolume.spacetimeStereo p z))/2*chartN a p z i
def chartEntry (M a : ℝ) (p : Sphere) (z : Stereo) (i j : Fin 4) : ℝ :=
  metric M a (C2GlobalSphereVolume.spacetimeStereo p z)
    (Null.stereoBasis p z.2 i) (Null.stereoBasis p z.2 j)

theorem chart_B_analytic (a : ℝ) (p : Sphere) (z : Stereo) :
    AnalyticAt ℝ (fun y : Stereo => B a (C2GlobalSphereVolume.spacetimeStereo p y)) z := by
  have hr : AnalyticAt ℝ (fun y : Stereo => y.1 1) z :=
    ((angleProj 1).analyticAt _).comp' (f := fun y : Stereo => y.1) analyticAt_fst
  have ha : AnalyticAt ℝ (fun y : Stereo => ambientInverse p y.2) z :=
    (C2KerrOuterBifurcation.ambientInverse_analytic p z.2).comp'
      (f := fun y : Stereo => y.2) analyticAt_snd
  have hp : AnalyticAt ℝ (fun y : Stereo => (ambientInverse p y.2) 2) z :=
    ((PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) 2).analyticAt _).comp' ha
  have he : (fun y : Stereo => B a (C2GlobalSphereVolume.spacetimeStereo p y)) =
      (fun y : Stereo => 1+a^2*(y.1 1)^2*((ambientInverse p y.2) 2)^2) := by
    funext y
    change 1+a^2*(y.1 1)^2*(((chart p).symm y.2 : E3) 2)^2 = _
    rw [chart_inverse_ambient]
  rw [he]
  exact analyticAt_const.add ((analyticAt_const.mul (hr.pow 2)).mul (hp.pow 2))

theorem chart_Hhat_analytic (M a : ℝ) (p : Sphere) (z : Stereo) :
    AnalyticAt ℝ (fun y : Stereo => Hhat M a (C2GlobalSphereVolume.spacetimeStereo p y)) z := by
  have hr : AnalyticAt ℝ (fun y : Stereo => y.1 1) z :=
    ((angleProj 1).analyticAt _).comp' (f := fun y : Stereo => y.1) analyticAt_fst
  exact (analyticAt_const.mul hr).div (chart_B_analytic a p z)
    (ne_of_gt (B_positive a _))

theorem chart_N_analytic (a : ℝ) (p : Sphere) (z : Stereo) (i : Fin 4) :
    AnalyticAt ℝ (fun y : Stereo => chartN a p y i) z := by
  have ha := (C2KerrOuterBifurcation.stereoAxial_analytic p (angularVector i) z.2).comp'
    (f := fun y : Stereo => y.2) analyticAt_snd
  exact analyticAt_const.sub (analyticAt_const.mul ha)

theorem chart_L_analytic (M a : ℝ) (p : Sphere) (z : Stereo) (i : Fin 4) :
    AnalyticAt ℝ (fun y : Stereo => chartL M a p y i) z := by
  have hr : AnalyticAt ℝ (fun y : Stereo => y.1 1) z :=
    ((angleProj 1).analyticAt _).comp' (f := fun y : Stereo => y.1) analyticAt_fst
  have ha := (C2KerrOuterBifurcation.stereoAxial_analytic p (angularVector i) z.2).comp'
    (f := fun y : Stereo => y.2) analyticAt_snd
  exact (analyticAt_const.add ((analyticAt_const.mul (hr.pow 2)).mul ha)).add
    ((((hr.pow 2).mul (analyticAt_const.sub (chart_Hhat_analytic M a p z))).div
      analyticAt_const (by norm_num)).mul (chart_N_analytic a p z i))

theorem chartEntry_formula (M a : ℝ) (p : Sphere) (z : Stereo) (i j : Fin 4) :
    chartEntry M a p z i j =
      B a (C2GlobalSphereVolume.spacetimeStereo p z)*C2GlobalSphereVolume.lambda z.2*
        inner ℝ (angularVector i) (angularVector j)-
      (chartN a p z i*chartL M a p z j+chartL M a p z i*chartN a p z j) := by
  have ha (v : E2) : axial ((chart p).symm z.2) (inverseTangentMap p z.2 v) =
      stereoAxial p v z.2 := rfl
  have hr (v w : E2) : C2GlobalSphere.round ((chart p).symm z.2)
      (inverseTangentMap p z.2 v) (inverseTangentMap p z.2 w) =
      C2GlobalSphereVolume.lambda z.2*inner ℝ v w := intrinsic_stereographic_return p z.2 v w
  unfold chartEntry
  change metric M a (z.1,(chart p).symm z.2)
    (Null.stereoBasis p z.2 i) (Null.stereoBasis p z.2 j) = _
  simp only [metric,N,L,chartN,chartL,Null.stereoBasis,angularVector,
    C2GlobalSphereVolume.spacetimeStereo,C2GlobalSphereVolume.stereo,Prod.map,id_eq,R,
    angles,Matrix.cons_val_zero,Matrix.cons_val_one,ha,hr]
  ring

theorem chartEntry_analytic (M a : ℝ) (p : Sphere) (z : Stereo) (i j : Fin 4) :
    AnalyticAt ℝ (fun y : Stereo => chartEntry M a p y i j) z := by
  simp_rw [chartEntry_formula]
  have hl := (C2KerrOuterBifurcation.lambda_analytic z.2).comp'
    (f := fun y : Stereo => y.2) analyticAt_snd
  exact ((chart_B_analytic a p z).mul hl |>.mul analyticAt_const).sub
    (((chart_N_analytic a p z i).mul (chart_L_analytic M a p z j)).add
      ((chart_L_analytic M a p z i).mul (chart_N_analytic a p z j)))

/-! Actual inversion map and differential, with its return to the unchanged
native Attached metric. No global physical conformal factor is set to 1/r. -/
def invertRadial (z : E2) : E2 := angles (z 0) (z 1)⁻¹
def physicalPoint (x : Collar) : Collar := (invertRadial x.1,x.2)
def nativePoint (P : Parameters) (x : Collar) : Attached P :=
  parameter P (.ef incoming) (physicalPoint x)

private abbrev toE2 : (Fin 2 → ℝ) →L[ℝ] E2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
def inversionDifferential (z : E2) : E2 →L[ℝ] E2 :=
  toE2.comp (ContinuousLinearMap.pi (fun i =>
    ![angleProj 0,-((z 1)^2)⁻¹ • angleProj 1] i))

theorem inversionDifferential_apply (z u : E2) :
    inversionDifferential z u = angles (u 0) (-((z 1)^2)⁻¹*u 1) := by
  ext i
  fin_cases i <;> simp [inversionDifferential,toE2,angles,angleProj,smul_eq_mul]

theorem inversion_hasFDerivAt (z : E2) (hz : z 1 ≠ 0) :
    HasFDerivAt invertRadial (inversionDifferential z) z := by
  have hi : HasFDerivAt (fun y : E2 => (y 1)⁻¹)
      (-((z 1)^2)⁻¹ • angleProj 1) z :=
    (hasDerivAt_inv hz).comp_hasFDerivAt z (angleProj 1).hasFDerivAt
  have hp : HasFDerivAt (fun y : E2 => ![y 0,(y 1)⁻¹])
      (ContinuousLinearMap.pi (fun i => ![angleProj 0,-((z 1)^2)⁻¹ • angleProj 1] i)) z := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (angleProj 0).hasFDerivAt
    · exact hi
  exact toE2.hasFDerivAt.comp z hp

def push (x : Collar) (u : Fiber x) : Fiber (physicalPoint x) :=
  (inversionDifferential x.1 u.1,u.2)

theorem actual_inversion_differential (x : Collar) (hx : R x ≠ 0) (X : Native x) :
    actualProductTangentEquiv (physicalPoint x)
      (mfderiv ProductModel ProductModel physicalPoint x X) =
      push x (actualProductTangentEquiv x X) := by
  have hf := inversion_hasFDerivAt x.1 hx
  change actualProductTangentEquiv (physicalPoint x)
    (mfderiv ProductModel ProductModel (Prod.map invertRadial id) x X) = _
  rw [mfderiv_prodMap hf.differentiableAt.mdifferentiableAt mdifferentiableAt_id,
    mfderiv_eq_fderiv,hf.fderiv,mfderiv_id]
  rfl

theorem physicalPoint_regular (P : Parameters) (x : Collar) (hx : R x ≠ 0) :
    physicalPoint x ∈ C2CarterRegularEF.regularSet
      (C2KerrPuncturedCollarEmbeddings.regularParameters P) := by
  apply C2CarterRegularEF.regular_of_radius_ne_zero
  exact inv_ne_zero hx

theorem inversion_involutive (x : Collar) : physicalPoint (physicalPoint x) = x := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [physicalPoint,invertRadial,angles]
  · rfl

theorem native_radius_return (P : Parameters) (x : Collar) (hx : R x ≠ 0) :
    attachedRadius P (nativePoint P x) = (R x)⁻¹ := by
  exact C2KerrStationaryBHConsumer.ef_radius_return P incoming (physicalPoint x)
    (by rw [parameter_source]; exact physicalPoint_regular P x hx)

theorem rhoSq_native (a : ℝ) (x : Collar) (hx : R x ≠ 0) :
    (R x)^2*rhoSq a (physicalPoint x) = B a x := by
  unfold rhoSq physicalPoint invertRadial B R at *
  simp only [angles,Matrix.cons_val_one,Matrix.cons_val_zero]
  field_simp [hx]
  <;> ring

theorem Hhat_native (M a : ℝ) (x : Collar) (hx : R x ≠ 0) :
    kerrH M a (physicalPoint x) = Hhat M a x := by
  have hb := ne_of_gt (B_positive a x)
  have hrho : rhoSq a (physicalPoint x) = B a x/(R x)^2 := by
    apply (eq_div_iff (pow_ne_zero 2 hx)).mpr
    nlinarith [rhoSq_native a x hx]
  unfold kerrH
  rw [hrho]
  change 2*M*(R x)⁻¹/(B a x/(R x)^2) = Hhat M a x
  unfold Hhat
  field_simp [hx,hb]
  <;> ring

/-- Full bilinear conformal identity on every genuine angular tangent,
proved from the explicit metric and the actual inversion differential. -/
theorem conformal_signed_metric (M a : ℝ) (x : Collar) (hx : R x ≠ 0)
    (u v : Fiber x) :
    metric M a x u v = (R x)^2*signedKerr 1 M a (physicalPoint x) (push x u) (push x v) := by
  have hH := Hhat_native M a x hx
  have hS := rhoSq_native a x hx
  simp only [metric,N,L,signedKerr,push,inversionDifferential_apply,
    angles,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul]
  rw [hH]
  have he : rhoSq a (physicalPoint x) = B a x/(R x)^2 := by
    apply (eq_div_iff (pow_ne_zero 2 hx)).mpr
    nlinarith [hS]
  rw [he]
  change _ = (R x)^2 * _
  dsimp only [physicalPoint,invertRadial,angles,Matrix.cons_val_zero,Matrix.cons_val_one]
  dsimp only [R] at hx ⊢
  field_simp [hx]
  <;> ring

theorem nativePoint_mDifferentiableAt (P : Parameters) (x : Collar) (hx : R x ≠ 0) :
    MDifferentiableAt ProductModel ProductModel (nativePoint P) x := by
  have hi : MDifferentiableAt ProductModel ProductModel physicalPoint x :=
    (inversion_hasFDerivAt x.1 hx).differentiableAt.mdifferentiableAt.prodMap
      (mdifferentiableAt_id : MDifferentiableAt (𝓡 2) (𝓡 2) (id : Sphere → Sphere) x.2)
  exact ((parameter_analyticAt P (.ef incoming) (physicalPoint x)
    (by rw [parameter_source]; exact physicalPoint_regular P x hx)).mdifferentiableAt
      (by simp)).comp x hi

/-- The native physical metric on the SAME Attached P is the pullback target.
This equality uses actual mfderiv twice and is not an identification field. -/
theorem actual_native_conformal_metric (P : Parameters) (x : Collar) (hx : R x ≠ 0)
    (X Y : Native x) :
    metric P.M P.a x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y) =
      (R x)^2*C2KerrAttachedMetric.metric P (nativePoint P x)
        (mfderiv ProductModel ProductModel (nativePoint P) x X)
        (mfderiv ProductModel ProductModel (nativePoint P) x Y) := by
  have hi : MDifferentiableAt ProductModel ProductModel physicalPoint x :=
    (inversion_hasFDerivAt x.1 hx).differentiableAt.mdifferentiableAt.prodMap
      (mdifferentiableAt_id : MDifferentiableAt (𝓡 2) (𝓡 2) (id : Sphere → Sphere) x.2)
  have hp := (parameter_analyticAt P (.ef incoming) (physicalPoint x)
    (by rw [parameter_source]; exact physicalPoint_regular P x hx)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp x hp hi
  change mfderiv ProductModel ProductModel (nativePoint P) x = _ at hd
  rw [hd]
  change metric P.M P.a x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y) =
    (R x)^2*C2KerrAttachedMetric.metric P (parameter P (.ef incoming) (physicalPoint x))
      (mfderiv ProductModel ProductModel (parameter P (.ef incoming)) (physicalPoint x)
        (mfderiv ProductModel ProductModel physicalPoint x X))
      (mfderiv ProductModel ProductModel (parameter P (.ef incoming)) (physicalPoint x)
        (mfderiv ProductModel ProductModel physicalPoint x Y))
  rw [oldEF_metric_return P incoming (physicalPoint x) (physicalPoint_regular P x hx),
    actual_inversion_differential x hx X,actual_inversion_differential x hx Y]
  exact conformal_signed_metric P.M P.a x hx _ _

/-! Regular null boundary and its explicitly oriented future approaches. -/
def physicalHalf : Set Collar := {x | 0 < R x}
def completedHalf : Set Collar := {x | 0 ≤ R x}
def futureInfinity : Set Collar := {x | R x = 0}
def boundaryPoint (w : ℝ) (p : Sphere) : Collar := (angles w 0,p)
def radialApproach (w : ℝ) (p : Sphere) (r : ℝ) : Collar := (angles w r,p)
def futureApproach (w : ℝ) (p : Sphere) (t : ℝ) : Collar :=
  (angles w 0+t • angles 0 (-1),p)
def generator (x : Collar) : Fiber x := (angles (-1) 0,0)
def approachVector (x : Collar) : Fiber x := (angles 0 (-1),0)
def orientation (M a : ℝ) (x : Collar) : Fiber x :=
  (angles (-1) (((R x)^2*(1-Hhat M a x)-1)/2),0)
def Future (M a : ℝ) (x : Collar) (u : Fiber x) : Prop :=
  u ≠ 0 ∧ metric M a x u u ≤ 0 ∧ metric M a x u (orientation M a x) < 0

theorem orientation_unit (M a : ℝ) (x : Collar) :
    metric M a x (orientation M a x) (orientation M a x) = -1 := by
  simp [metric,N,L,orientation,angles,C2GlobalSphere.round]
  <;> ring

theorem approach_null_future (M a : ℝ) (x : Collar) : Future M a x (approachVector x) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    have he := congrArg (fun u : Fiber x => u.1 1) h
    norm_num [approachVector,angles] at he
  · simp [metric,N,L,approachVector,angles,C2GlobalSphere.round]
  · simp [metric,N,L,approachVector,orientation,angles,C2GlobalSphere.round]
    <;> ring_nf
    <;> norm_num

theorem boundary_metric (M a : ℝ) (x : Collar) (hx : x ∈ futureInfinity)
    (u v : Fiber x) :
    metric M a x u v = round x.2 u.2 v.2-
      (u.1 0*v.1 1+u.1 1*v.1 0)+
      a*(axial x.2 u.2*v.1 1+u.1 1*axial x.2 v.2) := by
  change R x = 0 at hx
  simp only [metric,B,N,L,hx,pow_two,zero_mul,mul_zero,add_zero,zero_div,sub_zero,one_mul]
  ring

/-- dR is nonzero and its actual metric dual is the tangent null generator
−∂w. This checks the contraction against EVERY genuine sphere tangent. -/
theorem boundary_raised_R (M a : ℝ) (x : Collar) (hx : x ∈ futureInfinity)
    (u : Fiber x) : metric M a x (generator x) u = u.1 1 := by
  rw [boundary_metric M a x hx]
  simp [generator,angles,C2GlobalSphere.round]

theorem boundary_generator_future (M a : ℝ) (x : Collar) (hx : x ∈ futureInfinity) :
    Future M a x (generator x) ∧ (generator x).1 1 = 0 := by
  change R x = 0 at hx
  refine ⟨⟨?_,?_,?_⟩,rfl⟩
  · intro h
    have he := congrArg (fun u : Fiber x => u.1 0) h
    norm_num [generator,angles] at he
  · rw [boundary_raised_R M a x hx]
    norm_num [generator,angles]
  · rw [boundary_raised_R M a x hx]
    norm_num [orientation,hx,angles]

theorem defining_covector_nonzero (x : Collar) :
    ∃ u : Fiber x, u.1 1 ≠ 0 :=
  ⟨(angles 0 1,0),by change (1 : ℝ) ≠ 0; norm_num⟩

theorem actual_R_differential (x : Collar) (X : Native x) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) R x X = X.1 1 :=
  C2KerrAttachedRadius.coordinate_mfderiv 1 x X

theorem actual_defining_function_regular (x : Collar) :
    ∃ X : Native x, mfderiv ProductModel 𝓘(ℝ,ℝ) R x X = 1 := by
  refine ⟨(angles 0 1,0),?_⟩
  rw [actual_R_differential]
  rfl

theorem futureApproach_coordinates (w : ℝ) (p : Sphere) (t : ℝ) :
    (futureApproach w p t).1 0 = w ∧ R (futureApproach w p t) = -t := by
  constructor <;> simp [futureApproach,R,angles,smul_eq_mul]

theorem futureApproach_endpoint (w : ℝ) (p : Sphere) :
    futureApproach w p 0 = boundaryPoint w p := by
  simp [futureApproach,boundaryPoint]

theorem futureApproach_physical (w : ℝ) (p : Sphere) (t : ℝ) (ht : t < 0) :
    futureApproach w p t ∈ physicalHalf := by
  change 0 < R (futureApproach w p t)
  rw [(futureApproach_coordinates w p t).2]
  exact neg_pos.mpr ht

theorem futureApproach_smooth (w : ℝ) (p : Sphere) :
    ContMDiff 𝓘(ℝ,ℝ) ProductModel ∞ (futureApproach w p) := by
  have hr : ContDiff ℝ ∞ (fun t : ℝ => angles w 0+t • angles 0 (-1)) := by fun_prop
  exact hr.contMDiff.prodMk contMDiff_const

/-- Actual full native product-manifold velocity, including the boundary. -/
theorem futureApproach_actual_velocity (w : ℝ) (p : Sphere) (t : ℝ) :
    actualProductTangentEquiv (futureApproach w p t)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (futureApproach w p) t 1) =
      approachVector (futureApproach w p t) := by
  have hr : HasDerivAt (fun s : ℝ => angles w 0+s • angles 0 (-1)) (angles 0 (-1)) t := by
    simpa only [zero_add,one_smul] using
      (hasDerivAt_const t (angles w 0)).add ((hasDerivAt_id t).smul_const (angles 0 (-1)))
  let D : ℝ →L[ℝ] (E2 × TangentSpace (𝓡 2) p) :=
    ContinuousLinearMap.prod ((1 : ℝ →L[ℝ] ℝ).smulRight (angles 0 (-1)))
      (0 : ℝ →L[ℝ] TangentSpace (𝓡 2) p)
  have hd : mfderiv 𝓘(ℝ,ℝ) ProductModel (futureApproach w p) t = D :=
    (hr.hasFDerivAt.hasMFDerivAt.prodMk (hasMFDerivAt_const p t)).mfderiv
  rw [hd]
  apply Prod.ext
  · change (1 : ℝ) • angles 0 (-1) = angles 0 (-1)
    exact one_smul _ _
  · change manifoldTangentEquiv p 0 = 0
    exact (manifoldTangentEquiv p).map_zero

theorem futureApproach_future (M a w : ℝ) (p : Sphere) (t : ℝ) :
    Future M a (futureApproach w p t)
      (actualProductTangentEquiv (futureApproach w p t)
        (mfderiv 𝓘(ℝ,ℝ) ProductModel (futureApproach w p) t 1)) := by
  rw [futureApproach_actual_velocity]
  exact approach_null_future M a _

/-! The left-end orientation is checked against the ACTUAL accepted native
global field, rather than being declared by naming the collar future. -/
def nativeRadial (x : Collar) (c : ℝ) : Native x := (angles 0 c,0)

theorem nativeRadial_fiber (x : Collar) (c : ℝ) :
    actualProductTangentEquiv x (nativeRadial x c) = (angles 0 c,0) := by
  apply Prod.ext
  · rfl
  · exact (manifoldTangentEquiv x.2).map_zero

theorem native_radial_future (P : Parameters) (x : Collar)
    (hx : x ∈ C2CarterRegularEF.regularSet
      (C2KerrPuncturedCollarEmbeddings.regularParameters P)) (c : ℝ) (hc : 0 < c) :
    C2KerrNativeLocalOrders.Future P (parameter P (.ef incoming) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef incoming)) x (nativeRadial x c)) := by
  have hn : C2KerrRadialCausalBarriers.nativeSignedMetric 1 P.M P.a x
      (nativeRadial x c) (nativeRadial x c) = 0 := by
    unfold C2KerrRadialCausalBarriers.nativeSignedMetric
    rw [nativeRadial_fiber]
    simp [signedKerr,angles,C2GlobalSphere.round]
  have h0 : nativeRadial x c ≠ 0 := by
    intro he
    have h := congrArg (fun X : Native x => X.1 1) he
    exact (ne_of_gt hc) h
  have hp : C2KerrRadialCausalBarriers.nativeSignedMetric 1 P.M P.a x
      (nativeRadial x c)
      (C2KerrActualTimeOrientation.nativeEFOrientation
        (C2KerrPuncturedCollarEmbeddings.regularParameters P) incoming x) < 0 := by
    unfold C2KerrRadialCausalBarriers.nativeSignedMetric
    rw [nativeRadial_fiber,C2KerrActualTimeOrientation.nativeEFOrientation_return]
    simp [C2KerrActualTimeOrientation.efOrientation,incoming,orientationSign,sheetSign,
      Null.orientation,C2KerrActualTimeOrientation.efSign,signedKerr,angles,C2GlobalSphere.round,smul_eq_mul]
    linarith
  have hfuture := (C2KerrAttachedFutureCone.global_future_iff_old_native_reference
    P incoming x hx (nativeRadial x c) (le_of_eq hn) h0).mpr hp
  have hs : x ∈ (parameter P (.ef incoming)).source := by rwa [parameter_source]
  refine ⟨?_,?_,hfuture⟩
  · intro he
    apply h0
    apply (parameter_derivative_bijective P (.ef incoming) x hs).1
    simpa only [map_zero] using he
  · rw [oldEF_metric_return P incoming x hx]
    exact le_of_eq hn

theorem actual_native_approach_future (P : Parameters) (x : Collar) (hx : R x ≠ 0) :
    C2KerrNativeLocalOrders.Future P (nativePoint P x)
      (mfderiv ProductModel ProductModel (nativePoint P) x (nativeRadial x (-1))) := by
  have hi : MDifferentiableAt ProductModel ProductModel physicalPoint x :=
    (inversion_hasFDerivAt x.1 hx).differentiableAt.mdifferentiableAt.prodMap
      (mdifferentiableAt_id : MDifferentiableAt (𝓡 2) (𝓡 2) (id : Sphere → Sphere) x.2)
  have hp := (parameter_analyticAt P (.ef incoming) (physicalPoint x)
    (by rw [parameter_source]; exact physicalPoint_regular P x hx)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp x hp hi
  change mfderiv ProductModel ProductModel (nativePoint P) x = _ at hd
  have hv : mfderiv ProductModel ProductModel physicalPoint x (nativeRadial x (-1)) =
      nativeRadial (physicalPoint x) ((R x)^2)⁻¹ := by
    apply (actualProductTangentEquiv (physicalPoint x)).injective
    rw [actual_inversion_differential x hx,nativeRadial_fiber,nativeRadial_fiber]
    simp [push,inversionDifferential_apply,R,angles]
  rw [hd]
  change C2KerrNativeLocalOrders.Future P (parameter P (.ef incoming) (physicalPoint x))
    (mfderiv ProductModel ProductModel (parameter P (.ef incoming)) (physicalPoint x)
      (mfderiv ProductModel ProductModel physicalPoint x (nativeRadial x (-1))))
  rw [hv]
  exact native_radial_future P (physicalPoint x) (physicalPoint_regular P x hx)
    ((R x)^2)⁻¹ (inv_pos.mpr (sq_pos_of_ne_zero hx))

/-- Every boundary point is reached by a genuine smooth future-null physical
approach with constant native incoming time and constant genuine sphere point. -/
theorem futureApproach_native_future (P : Parameters) (w : ℝ) (p : Sphere)
    (t : ℝ) (ht : t < 0) :
    C2KerrNativeLocalOrders.Future P (nativePoint P (futureApproach w p t))
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (fun s => nativePoint P (futureApproach w p s)) t 1) := by
  have hx : R (futureApproach w p t) ≠ 0 :=
    ne_of_gt (futureApproach_physical w p t ht)
  have hd := mfderiv_comp t (nativePoint_mDifferentiableAt P _ hx)
    ((futureApproach_smooth w p).mdifferentiable (by simp) t)
  change mfderiv 𝓘(ℝ,ℝ) ProductModel (fun s => nativePoint P (futureApproach w p s)) t = _ at hd
  rw [hd,ContinuousLinearMap.comp_apply]
  have hv : mfderiv 𝓘(ℝ,ℝ) ProductModel (futureApproach w p) t 1 =
      nativeRadial (futureApproach w p t) (-1) := by
    apply (actualProductTangentEquiv _).injective
    rw [futureApproach_actual_velocity,nativeRadial_fiber]
    rfl
  rw [hv]
  exact actual_native_approach_future P _ hx

theorem R_continuous : Continuous R :=
  (angleProj 1).continuous.comp continuous_fst

theorem physicalHalf_open : IsOpen physicalHalf := isOpen_lt continuous_const R_continuous

theorem radialApproach_tendsto (w : ℝ) (p : Sphere) :
    Tendsto (radialApproach w p) (𝓝[>] (0 : ℝ)) (𝓝 (boundaryPoint w p)) := by
  have he : radialApproach w p = fun r : ℝ => (angles w 0+r • angles 0 1,p) := by
    funext r
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [radialApproach,angles,smul_eq_mul]
    · rfl
  rw [he]
  have hc : Continuous (fun r : ℝ => (angles w 0+r • angles 0 1,p)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
  simpa only [zero_smul,add_zero,boundaryPoint] using
    hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

theorem boundary_in_closure (w : ℝ) (p : Sphere) :
    boundaryPoint w p ∈ closure physicalHalf := by
  apply mem_closure_of_tendsto (radialApproach_tendsto w p)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact hr

/-- The physical frontier is precisely R=0. The analytic R<0 extension
is not an additional physical exterior or a substitute infinity. -/
theorem physical_frontier : frontier physicalHalf = futureInfinity := by
  rw [physicalHalf_open.frontier_eq]
  ext x
  constructor
  · rintro ⟨hc,hn⟩
    have hclosed : IsClosed completedHalf := isClosed_le continuous_const R_continuous
    have hsub : closure physicalHalf ⊆ completedHalf := closure_minimal
      (show physicalHalf ⊆ completedHalf from fun z hz => (show 0 ≤ R z from (show 0 < R z from hz).le)) hclosed
    have hle : 0 ≤ R x := hsub hc
    exact le_antisymm (le_of_not_gt hn) hle
  · intro hx
    have he : x = boundaryPoint (x.1 0) x.2 := by
      apply Prod.ext
      · ext i
        fin_cases i
        · rfl
        · exact hx
      · rfl
    refine ⟨?_,?_⟩
    · rw [he]
      exact boundary_in_closure _ _
    · change ¬ 0 < R x
      rw [show R x = 0 from hx]
      exact lt_irrefl _

theorem native_radius_tendsto (P : Parameters) (w : ℝ) (p : Sphere) :
    Tendsto (fun r : ℝ => attachedRadius P (nativePoint P (radialApproach w p r)))
      (𝓝[>] (0 : ℝ)) atTop := by
  apply (tendsto_inv_nhdsGT_zero : Tendsto (fun r : ℝ => r⁻¹) (𝓝[>] (0 : ℝ)) atTop).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (native_radius_return P (radialApproach w p r) (ne_of_gt hr)).symm

/-- Radius escape is independent of the tangential coordinates or of the
particular net approaching the physical side of the conformal boundary. -/
theorem native_radius_tendsto_of_R {ι : Type*} (P : Parameters) (l : Filter ι)
    (f : ι → Collar) (hR : Tendsto (fun i => R (f i)) l (𝓝[>] (0 : ℝ))) :
    Tendsto (fun i => attachedRadius P (nativePoint P (f i))) l atTop := by
  apply (tendsto_inv_nhdsGT_zero.comp hR).congr'
  filter_upwards [hR.eventually self_mem_nhdsWithin] with i hi
  exact (native_radius_return P (f i) (ne_of_gt hi)).symm

/-- The native radius prevents a conformal boundary approach from having
a finite native limit. This is the separating mechanism in the global gluing. -/
theorem no_finite_native_limit (P : Parameters) (w : ℝ) (p : Sphere) (z : Attached P) :
    ¬ Tendsto (fun r : ℝ => nativePoint P (radialApproach w p r))
      (𝓝[>] (0 : ℝ)) (𝓝 z) := by
  intro h
  exact not_tendsto_atTop_of_tendsto_nhds ((attachedRadius_continuous P).tendsto z |>.comp h)
    (native_radius_tendsto P w p)

theorem no_finite_native_limit_of_R {ι : Type*} (P : Parameters) (l : Filter ι) [NeBot l]
    (f : ι → Collar) (hR : Tendsto (fun i => R (f i)) l (𝓝[>] (0 : ℝ)))
    (z : Attached P) : ¬ Tendsto (fun i => nativePoint P (f i)) l (𝓝 z) := by
  intro h
  exact not_tendsto_atTop_of_tendsto_nhds ((attachedRadius_continuous P).tendsto z |>.comp h)
    (native_radius_tendsto_of_R P l f hR)

/-- The overlap for gluing is an ACTUAL native incoming-EF end. The extra
unit in the cutoff is arbitrary and keeps it strictly beyond 2M. -/
def chosenPhysicalCollar (P : Parameters) : Set Collar :=
  {x | 0 < R x ∧ 2*P.M+1 < (R x)⁻¹}

theorem chosenPhysicalCollar_native_return (P : Parameters) (x : Collar)
    (hx : x ∈ chosenPhysicalCollar P) :
    physicalPoint x ∈ (parameter P (.ef incoming)).source ∧
    2*P.M < attachedRadius P (nativePoint P x) := by
  refine ⟨?_,?_⟩
  · rw [parameter_source]
    exact physicalPoint_regular P x (ne_of_gt hx.1)
  · rw [native_radius_return P x (ne_of_gt hx.1)]
    linarith [hx.2]

end SixBirdsBH.Singularity.C2.KerrFutureInfinity
