import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Finite-cap agreement at the early detector (1987). The loss
perturbs the product `BC` in the settled optical coordinate. Its
negative advance cost integrates to a finite bound even through an
arbitrarily long retarded past. -/

open Set

namespace SixBirdsBH.Singularity

/-- In (1951), take the held lapse to be `exp(-depth)`, the mass to be
`m`, and the loss fraction to be `loss * switch`. This is the bound on
the actual optical product needed for the cone inequality (1954). -/
theorem early_retarded_optical_product {r m maxMass depth lapseCap c loss switch : ℝ}
    (hr : 1 ≤ r) (hm : 0 ≤ m) (hmCap : m ≤ maxMass)
    (hd : 0 ≤ depth) (hdCap : depth ≤ lapseCap / r)
    (hc : 0 < c) (hC : c ≤ 1 - 2*m/r)
    (hLoss : loss ∈ Icc 0 1) (hSwitch : switch ∈ Icc 0 1) :
    Real.exp (-(1-loss*switch)*depth) * (1-2*(1-loss*switch)*m/r) /
        (Real.exp (-depth) * (1-2*m/r)) - 1
      ≤ Real.exp lapseCap * (lapseCap + 2*maxMass/c) * loss/r := by
  have hr0 : 0 < r := by linarith
  have hC0 : 0 < 1 - 2*m/r := hc.trans_le hC
  have hL0 : 0 ≤ lapseCap := by
    simpa using (le_div_iff₀ hr0).mp (hd.trans hdCap)
  have hZ : 0 ≤ loss*switch := mul_nonneg hLoss.1 hSwitch.1
  have hZle : loss*switch ≤ loss := by
    simpa using mul_le_mul_of_nonneg_left hSwitch.2 hLoss.1
  have hx0 : 0 ≤ loss*switch*depth := mul_nonneg hZ hd
  have hx : loss*switch*depth ≤ loss*(lapseCap/r) :=
    mul_le_mul hZle hdCap hd hLoss.1
  have hxCap : loss*switch*depth ≤ lapseCap := by
    refine hx.trans ?_
    have hb : 0 ≤ lapseCap/r := div_nonneg hL0 hr0.le
    calc
      loss*(lapseCap/r) ≤ 1*(lapseCap/r) := mul_le_mul_of_nonneg_right hLoss.2 hb
      _ ≤ lapseCap := by rw [one_mul]; exact div_le_self hL0 hr
  have hy : loss*switch*(2*m/(r*(1-2*m/r))) ≤ loss*(2*maxMass/(r*c)) := by
    apply mul_le_mul hZle _ (by positivity) hLoss.1
    calc
      2*m/(r*(1-2*m/r)) ≤ 2*m/(r*c) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hr0 hc)
          (mul_le_mul_of_nonneg_left hC hr0.le)
      _ ≤ 2*maxMass/(r*c) := div_le_div_of_nonneg_right (by linarith) (by positivity)
  let x := loss*switch*depth
  let y := loss*switch*(2*m/(r*(1-2*m/r)))
  have hExp : Real.exp x - 1 ≤ Real.exp x * x := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith only [h, show Real.exp x * (-x + 1) = Real.exp x - Real.exp x*x by ring]
  have hRatio :
      Real.exp (-(1-loss*switch)*depth) * (1-2*(1-loss*switch)*m/r) /
          (Real.exp (-depth) * (1-2*m/r)) = Real.exp x * (1+y) := by
    rw [mul_div_mul_comm, ← Real.exp_sub]
    congr 1
    · congr 1
      dsimp [x]
      ring
    · dsimp [y]
      apply (div_eq_iff hC0.ne').2
      have hMassCancel : 2*m/(r*(1-2*m/r))*(1-2*m/r) = 2*m/r := by
        rw [← div_div, div_mul_cancel₀ _ hC0.ne']
      rw [add_mul, one_mul, mul_assoc (loss*switch), hMassCancel]
      ring
  rw [hRatio]
  have hx_y : x+y ≤ (lapseCap+2*maxMass/c)*loss/r := by
    calc
      x+y ≤ loss*(lapseCap/r)+loss*(2*maxMass/(r*c)) := add_le_add hx hy
      _ = _ := by ring
  calc
    Real.exp x * (1+y) - 1 ≤ Real.exp x * (x+y) := by
      rw [mul_add, mul_one, mul_add]
      linarith only [hExp]
    _ ≤ Real.exp lapseCap * ((lapseCap+2*maxMass/c)*loss/r) := by
      exact mul_le_mul (Real.exp_le_exp.mpr hxCap) hx_y (by dsimp [x,y]; positivity)
        (Real.exp_pos _).le
    _ = _ := by ring

/-- The retarded cone and held optical relation `V=u+2x_+(r)`
give the inverse-square price, including tangents with `du=0`. -/
theorem early_retarded_cone_price {u r du dr dV BC stockProduct K epsilon c : ℝ}
    (hu : u < 0) (hc : 0 < c) (hR : c*(-u) ≤ r)
    (hK : 0 ≤ K) (hEps : 0 ≤ epsilon) (hStock : 0 < stockProduct)
    (hU : 0 ≤ du) (hCone : -(BC*du)/2 ≤ dr)
    (hClock : dV = du+2/stockProduct*dr)
    (hOptical : BC/stockProduct-1 ≤ K*(epsilon/(-u))/r) :
    -((K*epsilon/c)*du/u^2) ≤ dV := by
  have hNegU : 0 < -u := neg_pos.mpr hu
  have hPrice : K*(epsilon/(-u))/r ≤ (K*epsilon/c)/u^2 := by
    calc
      _ ≤ K*(epsilon/(-u))/(c*(-u)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hc hNegU) hR
      _ = _ := by field_simp [hc.ne', hu.ne]
  have hConeMul := mul_le_mul_of_nonneg_left hCone
    (show 0 ≤ 2/stockProduct by positivity)
  have hNorm : 2/stockProduct*(-(BC*du)/2) = -(BC/stockProduct)*du := by ring
  rw [hNorm] at hConeMul
  have hDiff := mul_le_mul_of_nonneg_right (hOptical.trans hPrice) hU
  have hNormDiff : (BC/stockProduct-1)*du = (BC/stockProduct)*du-du := by ring
  have hNormPrice : (K*epsilon/c/u^2)*du = (K*epsilon/c)*du/u^2 := by ring
  rw [hClock]
  linarith only [hDiff, hConeMul, hNormDiff, hNormPrice]

/-- On the common far seam `y=2`, the derivative of the splice
label is positive for every nonzero future causal tangent. This also
covers the incoming null direction with zero advanced derivative. -/
theorem early_retarded_seam_direction {r alpha BC dv dr : ℝ} (hr : 1 ≤ r)
    (hα : 0 < alpha) (hαOne : alpha < 1) (hBCOne : BC ≤ 1)
    (hv : 0 ≤ dv) (hCone : dr ≤ BC*dv/2) (hIngoing : dv = 0 → dr < 0) :
    0 < dv - 2*alpha*r^(alpha-1)*dr := by
  have hr0 : 0 < r := by linarith
  have hCoeff : 0 < 2*alpha*r^(alpha-1) := by positivity
  rcases hv.eq_or_lt with hnil | hvpos
  · rw [← hnil, zero_sub]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hCoeff (hIngoing hnil.symm))
  · have hPow := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith : alpha-1 ≤ 0)
    have hFactor : alpha*r^(alpha-1)*BC ≤ alpha := by
      calc
        _ ≤ alpha*r^(alpha-1)*1 :=
          mul_le_mul_of_nonneg_left hBCOne (by positivity)
        _ = alpha*r^(alpha-1) := mul_one _
        _ ≤ alpha := by
          simpa using mul_le_mul_of_nonneg_left hPow hα.le
    have hRadial := mul_le_mul_of_nonneg_left hCone hCoeff.le
    have hStock := mul_le_mul_of_nonneg_right hFactor hv
    have hProduct : 2*alpha*r^(alpha-1)*(BC*dv/2) = alpha*r^(alpha-1)*BC*dv := by ring
    have hStrict : 0 < (1-alpha)*dv := mul_pos (sub_pos.mpr hαOne) hvpos
    rw [hProduct] at hRadial
    nlinarith only [hRadial, hStock, hStrict]

/-- The causal cone across the sublinear loss gives an inverse-square
decline bound for the old advance. Use the corrected advance directly;
no division by the retarded velocity is needed at an outgoing tangent. -/
theorem early_retarded_advance_bound {a b age price : ℝ} (hab : a ≤ b)
    (hAge : 0 < age) (hPrice : 0 ≤ price) {u advance du dAdvance : ℝ → ℝ}
    (hLabel : ∀ t ∈ Icc a b, u t ≤ -age)
    (hUderiv : ∀ t ∈ Icc a b, HasDerivAt u (du t) t)
    (hVderiv : ∀ t ∈ Icc a b, HasDerivAt advance (dAdvance t) t)
    (hConeCost : ∀ t ∈ Icc a b, -(price*du t/(u t)^2) ≤ dAdvance t) :
    ∀ t ∈ Icc a b, advance t ≤ advance b + price/age := by
  let corrected := fun t => advance t - price * (u t)⁻¹
  have hDeriv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt corrected (dAdvance t + price*du t/(u t)^2) t := by
    have hu : u t ≠ 0 := by linarith [hLabel t ht]
    have hBase := (hVderiv t ht).sub (((hUderiv t ht).inv hu).const_mul price)
    convert hBase using 1
    ring
  have hMono : MonotoneOn corrected (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hDeriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hDeriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => by linarith [hConeCost t (interior_subset ht)])
  intro t ht
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hCorr := hMono ht hb ht.2
  have ht0 : u t ≤ 0 := by linarith [hLabel t ht]
  have hTpart : price * (u t)⁻¹ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hPrice (inv_nonpos.mpr ht0)
  have hBpart : -price * (u b)⁻¹ ≤ price/age := by
    calc
      -price * (u b)⁻¹ = price/(-u b) := by rw [div_eq_mul_inv, inv_neg]; ring
      _ ≤ price/age := div_le_div_of_nonneg_left hPrice hAge (by linarith [hLabel b hb])
  dsimp [corrected] at hCorr
  linarith

/-- On the part of the actual causal past where its metric differs
from the reference, the switch needs advance at least `c*r^alpha`.
The shared upper advance budget and the optical radius bound place
that entire difference on the unit plateau of the finite cap. -/
theorem early_retarded_cap_plateau {r R V x lower A c alpha P : ℝ}
    (hr : 0 ≤ r) (hc : 0 < c) (hα : 0 < alpha)
    (hAdvanceLower : lower ≤ V) (hAdvanceBound : V-lower ≤ A*(1+R))
    (hSwitchSupport : c*r^alpha ≤ V-lower) {opticalSlope offset : ℝ}
    (hSlope : 0 ≤ opticalSlope) (hOptical : x ≤ opticalSlope*r+offset)
    (hP : 2*(opticalSlope*((A*(1+R)/c)^(1/alpha))+offset)-lower ≤ P) :
    -P ≤ V-2*x := by
  have hrad : r^alpha ≤ A*(1+R)/c := (le_div_iff₀ hc).2 (by linarith)
  have hbound := Real.rpow_le_rpow (Real.rpow_nonneg hr _) hrad
    (div_nonneg zero_le_one hα.le : 0 ≤ (1 : ℝ)/alpha)
  rw [one_div, Real.rpow_rpow_inv hr hα.ne'] at hbound
  rw [one_div] at hP
  have hopt := mul_le_mul_of_nonneg_left hbound hSlope
  linarith

/-- The project uses a finite dyadic cap beyond the padded cutoff.
This keeps the two test supports and all local stress jets on the same
unit plateau. -/
theorem early_retarded_finite_cap_index {first threshold : ℝ} (hf : 0 < first) :
    ∃ j : ℕ, threshold < first * (2 : ℝ)^j := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (threshold/first) (show (1 : ℝ) < 2 by norm_num)
  exact ⟨j, by simpa [mul_comm] using (div_lt_iff₀ hf).mp hj⟩

/-- Reuse the actual advanced test solution in the cap operator. It
has zero jet outside its causal past and the density coefficients
agree on that past. The old lower canonical rows can then be applied
to the very same two test solutions. -/
theorem early_retarded_cap_covariance {Point Coefficient Jet Test Wave Lower Value : Type*}
    {actualCoefficient capCoefficient : Point → Coefficient}
    {actual cap : Test → Wave} {past : Test → Set Point}
    {source : Test → Point → ℝ} {jet : Wave → Point → Jet} {zeroJet : Jet}
    {densityOperator : Coefficient → Jet → ℝ} {futureZero : Wave → Prop}
    (lowerRows : Wave → Lower) (covariance : Lower → Lower → Value)
    (hZero : ∀ c, densityOperator c zeroJet = 0)
    (hSupport : ∀ f p, p ∉ past f → jet (actual f) p = zeroJet)
    (hAgreement : ∀ f p, p ∈ past f → capCoefficient p = actualCoefficient p)
    (hActual : ∀ f p, densityOperator (actualCoefficient p) (jet (actual f) p) = source f p)
    (hFuture : ∀ f, futureZero (actual f))
    (hUnique : ∀ f w, (∀ p, densityOperator (capCoefficient p) (jet w p) = source f p) →
      futureZero w → w = cap f) :
    ∀ f g, covariance (lowerRows (cap f)) (lowerRows (cap g)) =
      covariance (lowerRows (actual f)) (lowerRows (actual g)) := by
  have hSame (f : Test) : actual f = cap f := by
    refine hUnique f (actual f) (fun p => ?_) (hFuture f)
    by_cases h : p ∈ past f
    · rw [hAgreement f p h]
      exact hActual f p
    · rw [← hActual f p, hSupport f p h, hZero, hZero]
  intro f g
  rw [← hSame f, ← hSame g]

#print axioms early_retarded_optical_product
#print axioms early_retarded_cone_price
#print axioms early_retarded_seam_direction
#print axioms early_retarded_advance_bound
#print axioms early_retarded_cap_plateau
#print axioms early_retarded_finite_cap_index
#print axioms early_retarded_cap_covariance

end SixBirdsBH.Singularity
