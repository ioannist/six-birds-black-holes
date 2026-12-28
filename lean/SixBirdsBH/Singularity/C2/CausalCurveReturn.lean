import SixBirdsQGGR.Continuum.KruskalCausalBridges

/-! Return from actual one-sided differentiable finite future segments to
native Kruskal endpoint reachability. Both classes use the SAME full-sphere
ProductSpace, metric, orientation and ProductFuture cone. The endpoint-fixing
cubic repairs the ambient endpoint derivative contract. This is a statement
about causal endpoints and finite concatenations, not preservation of affine,
proper-time or normalized H9 clocks. Zero endpoint velocity is lawful here.
No Lipschitz, infinite-future, conformal-infinity or maximality claim is made.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace SixBirdsBH.Singularity.C2.CausalCurveReturn
open SixBirdsQGGR.Continuum.C2GlobalSphere

/-- Actual source segment with within derivatives at the two endpoints.
There are no order, monotonicity, escape or desired-return fields. -/
structure OneSidedFutureArc (M : ℝ) (hM : 0 < M) where
  curve : ℝ → ProductSpace
  velocity : ∀ t, Fiber (curve t)
  inside : ∀ t ∈ Icc (0 : ℝ) 1, curve t ∈ productDomain
  derivativeU : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun s => (curve s).1 0) ((velocity t).1 0) (Icc 0 1) t
  derivativeV : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun s => (curve s).1 1) ((velocity t).1 1) (Icc 0 1) t
  derivativeAngular : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun s => ((curve s).2 : E3)) ((velocity t).2 : E3) (Icc 0 1) t
  future : ∀ t ∈ Icc (0 : ℝ) 1, ProductFuture M hM (curve t) (velocity t)

/-- Endpoint-preserving staging; this polynomial is not the source clock. -/
def endpointTime (t : ℝ) : ℝ := 3*t^2-2*t^3

def endpointSpeed (t : ℝ) : ℝ := 6*t*(1-t)

@[simp] theorem endpointTime_zero : endpointTime 0 = 0 := by norm_num [endpointTime]
@[simp] theorem endpointTime_one : endpointTime 1 = 1 := by norm_num [endpointTime]
@[simp] theorem endpointSpeed_zero : endpointSpeed 0 = 0 := by norm_num [endpointSpeed]
@[simp] theorem endpointSpeed_one : endpointSpeed 1 = 0 := by norm_num [endpointSpeed]

theorem endpointTime_hasDerivAt (t : ℝ) :
    HasDerivAt endpointTime (endpointSpeed t) t := by
  convert (((hasDerivAt_id t).pow 2).const_mul (3 : ℝ)).sub
    (((hasDerivAt_id t).pow 3).const_mul (2 : ℝ)) using 1 <;>
    simp [endpointTime,endpointSpeed] <;> ring

/-- An OPEN parameter neighborhood of the whole source interval maps into
that interval. This supplies ambient endpoint derivatives without a clamp. -/
theorem endpointTime_mem_of_mem_neighborhood {t : ℝ}
    (ht : t ∈ Ioo (-(1 : ℝ)/2) (3/2)) : endpointTime t ∈ Icc (0 : ℝ) 1 := by
  have hleft : 0 ≤ t^2*(3-2*t) :=
    mul_nonneg (sq_nonneg t) (by linarith [ht.2])
  have hright : 0 ≤ (1-t)^2*(1+2*t) :=
    mul_nonneg (sq_nonneg (1-t)) (by linarith [ht.1])
  dsimp [endpointTime]
  constructor <;> nlinarith

theorem endpointTime_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    endpointTime t ∈ Icc (0 : ℝ) 1 := by
  apply endpointTime_mem_of_mem_neighborhood
  constructor <;> linarith [ht.1,ht.2]

theorem endpointSpeed_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ endpointSpeed t :=
  mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)

theorem endpointTime_eventually_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ u in 𝓝 t, endpointTime u ∈ Icc (0 : ℝ) 1 := by
  have hn : Ioo (-(1 : ℝ)/2) (3/2) ∈ 𝓝 t :=
    isOpen_Ioo.mem_nhds (by constructor <;> linarith [ht.1,ht.2])
  filter_upwards [hn] with u hu
  exact endpointTime_mem_of_mem_neighborhood hu

theorem endpointTime_tendsto_within {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto endpointTime (𝓝 t) (𝓝[Icc (0 : ℝ) 1] (endpointTime t)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(endpointTime_hasDerivAt t).continuousAt,endpointTime_eventually_mem ht⟩

/-- Actual bilinear homogeneity, keeping the full round-sphere tangent. -/
theorem productPairing_smul_left (M : ℝ) (hM : 0 < M) (x : ProductSpace)
    (u v : Fiber x) (c : ℝ) :
    productPairing M hM x (c • u) v = c * productPairing M hM x u v := by
  simp [productPairing,SixBirdsQGGR.Continuum.C2GlobalSphere.round,inner_smul_left] <;> ring

theorem productPairing_smul_right (M : ℝ) (hM : 0 < M) (x : ProductSpace)
    (u v : Fiber x) (c : ℝ) :
    productPairing M hM x u (c • v) = c * productPairing M hM x u v := by
  simp [productPairing,SixBirdsQGGR.Continuum.C2GlobalSphere.round,inner_smul_right] <;> ring

/-- The genuine causal/time-oriented cone admits nonnegative scaling,
including zero. No coordinate-order surrogate replaces this predicate. -/
theorem productFuture_nonneg_smul (M : ℝ) (hM : 0 < M) (x : ProductSpace)
    (u : Fiber x) (hu : ProductFuture M hM x u) (c : ℝ) (hc : 0 ≤ c) :
    ProductFuture M hM x (c • u) := by
  constructor
  · rw [productPairing_smul_left,productPairing_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hc (mul_nonpos_of_nonneg_of_nonpos hc hu.1)
  · rw [productPairing_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hc hu.2

namespace OneSidedFutureArc
variable {M : ℝ} {hM : 0 < M}

/-- Composition earns genuine ambient derivatives even at 0 and 1.
All source spacetime/angular data are retained along the cubic time change. -/
def toNative (c : OneSidedFutureArc M hM) : NativeFutureArc M hM where
  curve := c.curve ∘ endpointTime
  velocity := fun t => endpointSpeed t • c.velocity (endpointTime t)
  inside := fun t ht => c.inside (endpointTime t) (endpointTime_mem ht)
  derivativeU := by
    intro t ht
    have h := (c.derivativeU (endpointTime t) (endpointTime_mem ht)).comp_hasDerivAt t
      (endpointTime_hasDerivAt t) (endpointTime_eventually_mem ht)
    simpa [Function.comp_def,mul_comm] using h
  derivativeV := by
    intro t ht
    have h := (c.derivativeV (endpointTime t) (endpointTime_mem ht)).comp_hasDerivAt t
      (endpointTime_hasDerivAt t) (endpointTime_eventually_mem ht)
    simpa [Function.comp_def,mul_comm] using h
  derivativeAngular := by
    intro t ht
    have h : HasDerivAt ((fun u => ((c.curve u).2 : E3)) ∘ endpointTime)
        (endpointSpeed t • ((c.velocity (endpointTime t)).2 : E3)) t :=
      HasDerivAtFilter.scomp t
        (c.derivativeAngular (endpointTime t) (endpointTime_mem ht))
        (endpointTime_hasDerivAt t) (endpointTime_tendsto_within ht)
    simpa [Function.comp_def] using h
  future := fun t ht => productFuture_nonneg_smul M hM (c.curve (endpointTime t))
    (c.velocity (endpointTime t)) (c.future (endpointTime t) (endpointTime_mem ht))
    (endpointSpeed t) (endpointSpeed_nonneg ht)

@[simp] theorem toNative_start (c : OneSidedFutureArc M hM) :
    c.toNative.curve 0 = c.curve 0 := by simp [toNative]

@[simp] theorem toNative_finish (c : OneSidedFutureArc M hM) :
    c.toNative.curve 1 = c.curve 1 := by simp [toNative]

/-- Endpoint flattening is lawful because ProductFuture admits zero. -/
theorem toNative_endpoint_velocity_zero (c : OneSidedFutureArc M hM) :
    c.toNative.velocity 0 = 0 ∧ c.toNative.velocity 1 = 0 := by
  constructor <;> simp [toNative]

end OneSidedFutureArc

/-- Reverse class inclusion needs only restriction of actual derivatives. -/
def ofNative {M : ℝ} {hM : 0 < M} (c : NativeFutureArc M hM) : OneSidedFutureArc M hM where
  curve := c.curve
  velocity := c.velocity
  inside := c.inside
  derivativeU := fun t ht => (c.derivativeU t ht).hasDerivWithinAt
  derivativeV := fun t ht => (c.derivativeV t ht).hasDerivWithinAt
  derivativeAngular := fun t ht => (c.derivativeAngular t ht).hasDerivWithinAt
  future := c.future

/-- Actual source endpoint steps, with endpoints in the same FullTarget. -/
def OneSidedArcStep (M : ℝ) (hM : 0 < M) (x y : FullTarget) : Prop :=
  ∃ c : OneSidedFutureArc M hM, c.curve 0 = x.val ∧ c.curve 1 = y.val

/-- Exact endpoint readout equivalence; no monotonicity premise is added. -/
theorem oneSidedArcStep_iff_native (M : ℝ) (hM : 0 < M) (x y : FullTarget) :
    OneSidedArcStep M hM x y ↔ NativeArcStep M hM x y := by
  constructor
  · rintro ⟨c,hx,hy⟩
    exact ⟨c.toNative,(c.toNative_start).trans hx,(c.toNative_finish).trans hy⟩
  · rintro ⟨c,hx,hy⟩
    exact ⟨ofNative c,hx,hy⟩

/-- Finite concatenations of the actual source segments, including the empty
path. No infinite extension or conformal endpoint is implicit. -/
def OneSidedCausal (M : ℝ) (hM : 0 < M) : FullTarget → FullTarget → Prop :=
  Relation.ReflTransGen (OneSidedArcStep M hM)

/-- Actual finite-piece causal-class return on the genuine Kruskal target. -/
theorem oneSidedCausal_iff_native (M : ℝ) (hM : 0 < M) (x y : FullTarget) :
    OneSidedCausal M hM x y ↔ NativeCausal M hM x y := by
  constructor
  · exact Relation.ReflTransGen.mono
      (fun a b h => (oneSidedArcStep_iff_native M hM a b).mp h)
  · exact Relation.ReflTransGen.mono
      (fun a b h => (oneSidedArcStep_iff_native M hM a b).mpr h)

/-- Accepted native causal invariants now return to every admitted source
finite path. They are conclusions, not fields in the one-sided source class. -/
theorem oneSidedCausal_invariant {M : ℝ} {hM : 0 < M} {x y : FullTarget}
    (h : OneSidedCausal M hM x y) :
    x.val.1 0 ≤ y.val.1 0 ∧ x.val.1 1 ≤ y.val.1 1 ∧
      (x.val.1 0 = y.val.1 0 → x.val.1 1 = y.val.1 1 → x = y) :=
  nativeCausal_invariant ((oneSidedCausal_iff_native M hM x y).mp h)

/-- Clock control: endpoints are fixed but an interior source clock value
changes. Thus endpoint reachability is not an affine/H9 clock identification. -/
theorem endpointTime_not_source_clock : endpointTime (1/4) ≠ (1/4 : ℝ) := by
  norm_num [endpointTime]

/-- Endpoint-kink control on the actual full-sphere carrier. The angular
point is arbitrary and fixed; U=max(0,t), V=0 is future null on [0,1]. -/
def kinkCurve (q : Sphere) (t : ℝ) : ProductSpace := (angles (max 0 t) 0,q)

def kinkSource (M : ℝ) (hM : 0 < M) (q : Sphere) : OneSidedFutureArc M hM where
  curve := kinkCurve q
  velocity := fun t => productRadialTangent (kinkCurve q t) 1 0
  inside := fun t _ => by norm_num [kinkCurve,productDomain,angles]
  derivativeU := by
    intro t ht
    change HasDerivWithinAt (fun u : ℝ => max 0 u) 1 (Icc 0 1) t
    exact (hasDerivAt_id t).hasDerivWithinAt.congr_of_mem
      (fun u hu => max_eq_right hu.1) ht
  derivativeV := by
    intro t _
    simpa [kinkCurve,angles,productRadialTangent] using
      (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := Icc 0 1)
  derivativeAngular := by
    intro t _
    simpa [kinkCurve,productRadialTangent] using
      (hasDerivAt_const t (q : E3)).hasDerivWithinAt (s := Icc 0 1)
  future := fun t _ => (productRadialTangent_future_iff M hM (kinkCurve q t)
    (by norm_num [kinkCurve,productDomain,angles]) 1 0).mpr ⟨by norm_num,le_rfl⟩

/-- The original endpoint kink really fails the native ambient derivative
contract. Its admitted within derivative is not an ambient one in disguise. -/
theorem kink_not_ambient_differentiable (q : Sphere) :
    ¬ DifferentiableAt ℝ (fun t => (kinkCurve q t).1 0) 0 := by
  change ¬ DifferentiableAt ℝ (fun t : ℝ => max 0 t) 0
  intro h
  have ha : DifferentiableAt ℝ (fun t : ℝ => 2*max 0 t-t) 0 :=
    (h.const_mul 2).sub differentiableAt_id
  apply not_differentiableAt_abs_zero
  convert ha using 1
  funext t
  by_cases ht : 0 ≤ t
  · simp only [max_eq_right ht,abs_of_nonneg ht]
    ring
  · have hn : t ≤ 0 := le_of_not_ge ht
    simp only [max_eq_left hn,abs_of_nonpos hn]
    ring

/-- A real source outside the old ambient endpoint contract acquires a
lawful native endpoint witness with the same spacetime endpoints. -/
theorem kink_repaired_endpoints (M : ℝ) (hM : 0 < M) (q : Sphere) :
    ∃ c : NativeFutureArc M hM,
      c.curve 0 = (angles 0 0,q) ∧ c.curve 1 = (angles 1 0,q) ∧
      c.velocity 0 = 0 ∧ c.velocity 1 = 0 := by
  refine ⟨(kinkSource M hM q).toNative,?_,?_,
    (OneSidedFutureArc.toNative_endpoint_velocity_zero _).1,
    (OneSidedFutureArc.toNative_endpoint_velocity_zero _).2⟩
  · simp [kinkSource,kinkCurve]
  · simp [kinkSource,kinkCurve]

end SixBirdsBH.Singularity.C2.CausalCurveReturn
