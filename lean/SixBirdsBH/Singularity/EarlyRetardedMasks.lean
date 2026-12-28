import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two inserted sources in (2003) see different scales. The
exterior mark starts with advance of order `P^alpha`. An inner mark
can only exit the unsettled region with an outgoing label of order
`-P^alpha`, while the exterior mark has label at most `-P`. -/

open Filter Set Topology

namespace SixBirdsBH.Singularity

/-- In the weak ordinary chart, a future causal radial slope is
at least `-1-4e`. Angular motion only increases the squared norm used
in the test. The actual held optical coordinate has derivative
`1+x' dr/dt`, so its negative rate costs at most `6e`. -/
theorem early_dyadic_weak_advance_rate {e A W H slope xPrime angular : ℝ}
    (he : 0 ≤ e) (heSmall : e ≤ 1/8) (hA : A ≤ 1+e)
    (hW : W ≤ e) (hH : 1-e ≤ H)
    (hX : xPrime ∈ Icc (1-e) (1+e)) (hAngular : 0 ≤ angular)
    (hCausal : -A + 2*W*slope + H*slope^2 + angular ≤ 0) :
    -1-4*e ≤ slope ∧ -6*e ≤ 1+xPrime*slope := by
  have hSlope : -1-4*e ≤ slope := by
    by_contra! hBad
    let q := -slope
    let q0 := 1+4*e
    have hq : q0 < q := by dsimp [q,q0]; linarith
    have hq0 : 1 ≤ q0 := by dsimp [q0]; linarith
    have hqPos : 0 ≤ q := by linarith
    have hLower : (1-e)*q^2 - 2*e*q - (1+e) ≤ 0 := by
      have hShift := mul_le_mul_of_nonneg_right hW hqPos
      have hSqr := mul_le_mul_of_nonneg_right hH (sq_nonneg q)
      dsimp [q] at hShift hSqr ⊢
      nlinarith only [hShift, hSqr, hAngular, hCausal, hA]
    have hFloor : 0 ≤ (1-e)*q0^2 - 2*e*q0 - (1+e) := by
      have hHalf : 0 ≤ 1/8-e := by linarith
      have hTwo : 0 ≤ 1-4*e^2 := by nlinarith only [heSmall, mul_nonneg he hHalf]
      calc
        0 ≤ 4*e*(1-4*e^2) := mul_nonneg (by positivity) hTwo
        _ = _ := by dsimp [q0]; ring
    have hSum := mul_le_mul_of_nonneg_left (show 2 ≤ q+q0 by linarith)
      (show 0 ≤ 1-e by linarith)
    have hBracket : 0 < (1-e)*(q+q0)-2*e := by linarith
    have hRise := mul_pos (sub_pos.mpr hq) hBracket
    nlinarith only [hRise, hFloor, hLower]
  have hXp : 0 ≤ xPrime := (show 0 ≤ 1-e by linarith).trans hX.1
  have hCross := mul_le_mul_of_nonneg_left hSlope hXp
  have hBound := mul_le_mul_of_nonneg_right hX.2 (show 0 ≤ 1+4*e by linarith)
  have hSquare := mul_nonneg he (show 0 ≤ 1-4*e by linarith)
  exact ⟨hSlope, by nlinarith only [hCross, hBound, hSquare]⟩

/-- On the unsettled leg the ordinary time interval is bounded. One
uniform weak-cone allowance along the radial guard integrates to a
single cost for the complete leg. -/
theorem early_dyadic_unsettled_budget {a b e : ℝ} (hab : a ≤ b)
    {V dV : ℝ → ℝ} (hV : ∀ t ∈ Icc a b, HasDerivAt V (dV t) t)
    (hRate : ∀ t ∈ Icc a b, -6*e ≤ dV t) :
    V a - V b ≤ 6*e*(b-a) := by
  have hDiff (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s => V s + (6*e)*s) (dV t+6*e) t := by
    simpa only [id_eq, mul_one] using (hV t ht).add ((hasDerivAt_id t).const_mul (6*e))
  have hMono : MonotoneOn (fun s => V s + (6*e)*s) (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hDiff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hDiff t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => by linarith [hRate t (interior_subset ht)])
  have h := hMono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  dsimp only at h
  linarith

/-- On the settled cap and mask variants the relative optical change
is bounded by `const/r`. This yields a logarithmic loss from the
original entry label to the detector, also when the retarded label
has zero derivative. -/
theorem early_dyadic_settled_budget {a b price : ℝ} (hab : a ≤ b)
    {u V dU dV : ℝ → ℝ} (hLabel : ∀ t ∈ Icc a b, u t < 0)
    (hU : ∀ t ∈ Icc a b, HasDerivAt u (dU t) t)
    (hV : ∀ t ∈ Icc a b, HasDerivAt V (dV t) t)
    (hCost : ∀ t ∈ Icc a b, price*dU t/u t ≤ dV t) :
    V a - V b ≤ price * (Real.log (-u a) - Real.log (-u b)) := by
  let corrected := fun t => V t - price*Real.log (-u t)
  have hDeriv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt corrected (dV t - price*dU t/u t) t := by
    have hLog := ((Real.hasDerivAt_log (x := -u t) (by linarith [hLabel t ht])).comp t
      (hU t ht).neg).const_mul price
    have h := (hV t ht).sub hLog
    convert h using 1
    rw [inv_neg]
    ring
  have hMono : MonotoneOn corrected (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hDeriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hDeriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => sub_nonneg.mpr (hCost t (interior_subset ht)))
  have h := hMono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  dsimp only [corrected] at h
  linarith

/-- The far settled face is crossed only forward by all four masks.
With a common positive lower bound for `BC` and `Gamma`, its fractional
contribution dominates the old `1/r` optical error. -/
theorem early_dyadic_settled_seam {alpha face minA minGamma maxGamma minX error : ℝ}
    (hα : 0 < alpha) (hαOne : alpha < 1) (hFace : 0 < face)
    (hA0 : 0 < minA) (hG0 : 0 < minGamma) (hG1 : 0 < maxGamma) (hX0 : 0 < minX) :
    ∀ᶠ r : ℝ in atTop, ∀ {A Gamma xPrime du dr : ℝ},
      minA ≤ A → minGamma ≤ Gamma → Gamma ≤ maxGamma → minX ≤ xPrime →
      -(error/r) ≤ 1 - xPrime*A → 0 ≤ du → -(A*du)/2 ≤ dr →
      (du = 0 → 0 < dr) →
      0 < du/Gamma + (2*xPrime/Gamma-alpha*face*r^(alpha-1))*dr := by
  have hFirst : Tendsto (fun r : ℝ => error*r^(-alpha)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hα).const_mul error
  have hSecond : Tendsto (fun r : ℝ => alpha*face*r^(alpha-1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hαOne)).const_mul (alpha*face)
    simpa only [mul_zero, neg_sub] using h
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hFirst.eventually (gt_mem_nhds (show 0 < alpha*face*minGamma*minA/2 by positivity)),
    hSecond.eventually (gt_mem_nhds (show 0 < 2*minX/maxGamma by positivity))]
    with r hr hDecay hSlope
  intro A Gamma xPrime du dr hA hG hGmax hX hError hdu hCone hNull
  have hGamma : 0 < Gamma := hG0.trans_le hG
  have hRate : 0 < 2*xPrime/Gamma-alpha*face*r^(alpha-1) := by
    refine sub_pos.mpr (hSlope.trans_le ?_)
    calc
      2*minX/maxGamma ≤ 2*minX/Gamma :=
        div_le_div_of_nonneg_left (by positivity) hGamma hGmax
      _ ≤ 2*xPrime/Gamma := div_le_div_of_nonneg_right (by linarith) hGamma.le
  rcases hdu.eq_or_lt with hnil | hpos
  · rw [← hnil, zero_div, zero_add]
    exact mul_pos hRate (hNull hnil.symm)
  · have hAdd := mul_le_mul hG hA hA0.le hGamma.le
    have hScale : 0 < r^(alpha-1) := Real.rpow_pos_of_pos hr _
    have hCompare := mul_lt_mul_of_pos_right hDecay hScale
    have hDecayNorm : r^(-alpha)*r^(alpha-1) = r⁻¹ := by
      rw [← Real.rpow_add hr, show -alpha+(alpha-1) = -1 by ring, Real.rpow_neg_one]
    rw [mul_assoc, hDecayNorm, ← div_eq_mul_inv] at hCompare
    have hReserve :
        0 < 1-xPrime*A + alpha*face*Gamma*A/2*r^(alpha-1) := by
      have h := mul_le_mul_of_nonneg_left hAdd (show 0 ≤ alpha*face/2*r^(alpha-1) by positivity)
      nlinarith only [h, hCompare, hError]
    have hBound := mul_le_mul_of_nonneg_left hCone hRate.le
    have hLower : ( (1-xPrime*A + alpha*face*Gamma*A/2*r^(alpha-1))*du)/Gamma
        ≤ du/Gamma+(2*xPrime/Gamma-alpha*face*r^(alpha-1))*dr := by
      calc
        _ = du/Gamma+(2*xPrime/Gamma-alpha*face*r^(alpha-1))*(-(A*du)/2) := by
          field_simp [hGamma.ne']
          ring
        _ ≤ _ := add_le_add (le_refl _) hBound
    exact lt_of_lt_of_le (div_pos (mul_pos hReserve hpos) hGamma) hLower

private theorem dyadic_log_power_ratio {b a : ℝ} (hba : b < a) :
    Tendsto (fun p : ℝ => p^b * (1+Real.log p)/p^a) atTop (𝓝 0) := by
  have hd : 0 < a-b := sub_pos.mpr hba
  have hLog := (isLittleO_log_rpow_atTop hd).tendsto_div_nhds_zero
  have hInv := tendsto_rpow_neg_atTop hd
  have h := hInv.add hLog
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  change p^(-(a-b)) + Real.log p/p^(a-b) = p^b*(1+Real.log p)/p^a
  rw [Real.rpow_neg hp.le, div_eq_mul_inv (Real.log p), ← one_add_mul,
    ← Real.rpow_neg hp.le, show -(a-b) = b-a by ring, Real.rpow_sub hp]
  ring

/-- The two integrated losses and the optical logarithms are smaller
than the initial `P^alpha` advance. The ordinary-time lower bound for
an inner mark remains strictly later than the unsettled exterior mark,
and its outgoing label at settling remains strictly above `-P`. -/
theorem early_dyadic_joint_reserves {alpha initial unsettled settled inner separation : ℝ}
    (hα : 3/4 < alpha) (hαOne : alpha < 1) (hInitial : 0 < initial)
    (hSeparation : 0 < separation) :
    ∀ᶠ P : ℝ in atTop,
      1 ≤ P ∧
      unsettled * P^(1-alpha^2) * (1+Real.log P) + settled*(1+Real.log P)
        < initial/4 * P^alpha ∧
      5*inner*P^alpha < min 1 (5*separation) * P := by
  have hExponent : 1-alpha^2 < alpha := by
    nlinarith only [hα, sq_nonneg (alpha-3/4)]
  have hα0 : 0 < alpha := by linarith
  have hUnsettled := (dyadic_log_power_ratio hExponent).const_mul unsettled
  have hSettled := (dyadic_log_power_ratio (b := 0) hα0).const_mul settled
  have hTotal : Tendsto (fun P : ℝ =>
      (unsettled*P^(1-alpha^2)*(1+Real.log P)+settled*(1+Real.log P))/P^alpha)
      atTop (𝓝 0) := by
    convert hUnsettled.add hSettled using 1
    · ext P
      rw [Real.rpow_zero]
      ring
    · simp
  have hInner : Tendsto (fun P : ℝ => 5*inner*P^(-(1-alpha))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show 0 < 1-alpha by linarith)).const_mul (5*inner)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hTotal.eventually (gt_mem_nhds (show 0 < initial/4 by positivity)),
    hInner.eventually (gt_mem_nhds (lt_min (by norm_num) (by positivity) : (0 : ℝ) < min 1 (5*separation)))]
    with P hP hBudget hInnerSmall
  have hP0 : 0 < P := by linarith
  refine ⟨hP, (div_lt_iff₀ (Real.rpow_pos_of_pos hP0 _)).mp hBudget, ?_⟩
  rw [show -(1-alpha) = alpha-1 by ring, Real.rpow_sub hP0, Real.rpow_one, ← mul_div_assoc] at hInnerSmall
  simpa using (div_lt_iff₀ hP0).mp hInnerSmall

/-- At the inward guard, the exterior mark has positive settled label.
Its common ordinary time is strictly later than every point of the
inner mask that can still contribute to the early detector. -/
theorem early_dyadic_exterior_guard {scale initial optical advance innerTime detectorLabel : ℝ}
    (hScale : 0 < scale) (hInitial : 0 < initial)
    (hAdvance : 3*initial/4*scale ≤ advance)
    (hOptical : optical ≤ initial/8*scale)
    (hDetector : detectorLabel < 0) (hInner : innerTime ≤ optical+detectorLabel) :
    0 < advance-2*optical ∧ innerTime < advance-optical := by
  have hPos : 0 < initial*scale := mul_pos hInitial hScale
  exact ⟨by linarith, by linarith⟩

/-- A path from the inner mask starts late in the common time. It
misses the unsettled exterior mark. At its first settled crossing,
`time <= -radius/2` and `x_+ <= 2*radius` keep its outgoing label
strictly above the exterior mark's last label `-P`. -/
theorem early_dyadic_inner_exit {P initialTime unsettledMark exitTime radius optical separation : ℝ}
    (hInner : -P < 5*initialTime) (hInnerOrdinary : -separation*P < initialTime)
    (hUnsettled : unsettledMark ≤ -separation*P) (hTime : initialTime ≤ exitTime)
    (hFace : exitTime ≤ -radius/2) (hOptical : optical ≤ 2*radius) :
    unsettledMark < initialTime ∧ -P < exitTime-optical := by
  exact ⟨by linarith, by linarith⟩

/-- The checked two-way separation sets both opposite insertions
to zero on advanced waves with the appropriate causal support.
These are precisely the two inputs used in (2004). -/
theorem early_dyadic_opposite_insertions {Point Jet Value : Type*} [Zero Value]
    {inner outer pastInner pastOuter : Set Point} {zeroJet : Jet}
    {innerInsertion outerInsertion : Point → Jet → Value}
    {outerResponse innerResponse : Point → Jet}
    (hInnerSep : Disjoint inner pastOuter) (hOuterSep : Disjoint outer pastInner)
    (hInnerMark : ∀ p j, p ∉ inner → innerInsertion p j = 0)
    (hOuterMark : ∀ p j, p ∉ outer → outerInsertion p j = 0)
    (hInnerZero : ∀ p, innerInsertion p zeroJet = 0)
    (hOuterZero : ∀ p, outerInsertion p zeroJet = 0)
    (hInnerSupport : ∀ p, p ∉ pastInner → innerResponse p = zeroJet)
    (hOuterSupport : ∀ p, p ∉ pastOuter → outerResponse p = zeroJet) :
    (∀ p, innerInsertion p (outerResponse p) = 0) ∧
    (∀ p, outerInsertion p (innerResponse p) = 0) := by
  constructor
  · intro p
    by_cases h : p ∈ inner
    · rw [hOuterSupport p (fun hp => Set.disjoint_left.mp hInnerSep h hp), hInnerZero]
    · exact hInnerMark _ _ h
  · intro p
    by_cases h : p ∈ outer
    · rw [hInnerSupport p (fun hp => Set.disjoint_left.mp hOuterSep h hp), hOuterZero]
    · exact hOuterMark _ _ h

#print axioms early_dyadic_weak_advance_rate
#print axioms early_dyadic_unsettled_budget
#print axioms early_dyadic_settled_budget
#print axioms early_dyadic_settled_seam
#print axioms early_dyadic_joint_reserves
#print axioms early_dyadic_exterior_guard
#print axioms early_dyadic_inner_exit
#print axioms early_dyadic_opposite_insertions

end SixBirdsBH.Singularity
