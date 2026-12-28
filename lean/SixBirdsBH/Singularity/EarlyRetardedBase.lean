import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Lagrange

/-! Finite-detector interpolation for the first early-retarded cap.
The cap's weak distribution comparison and the radial convergence
comparison act on the same pair of tests. Their combined bound can
be evaluated through signed moment tests without exchanging the
large-radius and coincidence limits. -/

open Filter Finset Polynomial Topology

namespace SixBirdsBH.Singularity

/-- Dilation of any compact unit-mass smooth profile multiplies its
order-`k` moment by the scale to the power `k`. These weights cancel
every positive-order moment through `M` on each detector coordinate,
without having to know the moments of the original profile. -/
theorem early_base_moment_weights {M : ℕ} {scale : Fin (M+1) → ℝ}
    (hScale : Function.Injective scale) :
    ∃ weights : Fin (M+1) → ℝ, ∀ k ≤ M,
      (∑ i, weights i * (scale i)^k) = (0 : ℝ)^k := by
  let domain : Finset (Fin (M+1)) := univ
  refine ⟨fun i => (Lagrange.basis domain scale i).eval 0, fun k hk => ?_⟩
  have hDegree : ((Polynomial.X : ℝ[X]) ^ k).degree < (domain.card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast (show k < domain.card by simpa [domain] using Nat.lt_succ_of_le hk)
  have h := Lagrange.eq_interpolate (s := domain) hScale.injOn hDegree
  have hEval := congrArg (Polynomial.eval (0 : ℝ)) h.symm
  simpa [Lagrange.interpolate_apply, domain, Polynomial.eval_finset_sum, mul_comm] using hEval

/-- The two bounds (2032) apply to the same raw comparison. The
same-metric local replacement is included before taking coincidence.
For any individual ordered pair of tests, the result is (2033) with
both its small cutoff and its radial decay. -/
theorem early_base_matched_test {raw outgoing smooth δ X b b0 massBound radialBound
    localBound testCost : ℝ}
    (hδ : 0 < δ) (hδOne : δ ≤ 1) (hX : 1 ≤ X) (hb0 : b0 ≤ b/2)
    (hb0One : b0 ≤ 1) (hM : 0 ≤ massBound) (hR : 0 ≤ radialBound)
    (hL : 0 ≤ localBound) (hTest : 0 ≤ testCost)
    (hWeak : |raw| + |outgoing| ≤ massBound*δ*testCost)
    (hRadial : |raw-outgoing| ≤ radialBound*X^(-b)*testCost)
    (hLocal : |smooth-raw| ≤ localBound*δ*X⁻¹*testCost) :
    |smooth-outgoing| ≤ (Real.sqrt (massBound*radialBound)+localBound) *
      δ^(1/2 : ℝ)*X^(-b0)*testCost := by
  have hx : 0 < X := by linarith
  have hAbs := (abs_sub_le _ _ _ : |raw-outgoing| ≤ |raw-(0 : ℝ)|+|0-outgoing|)
  simp only [sub_zero, zero_sub, abs_neg] at hAbs
  have hSq : |raw-outgoing|^2 ≤
      (massBound*δ*testCost)*(radialBound*X^(-b)*testCost) := by
    rw [sq]
    exact mul_le_mul (hAbs.trans hWeak) hRadial (abs_nonneg _) (by positivity)
  have hGeom : |raw-outgoing| ≤ Real.sqrt (massBound*radialBound) *
      δ^(1/2 : ℝ)*X^(-b/2)*testCost := by
    have h := Real.le_sqrt_of_sq_le hSq
    have hProduct : (massBound*δ*testCost)*(radialBound*X^(-b)*testCost) =
        (massBound*radialBound)*δ*(X^(-b))*testCost^2 := by ring
    rw [hProduct, Real.sqrt_mul (by positivity : 0 ≤ (massBound*radialBound)*δ*X^(-b)),
      Real.sqrt_mul (by positivity : 0 ≤ (massBound*radialBound)*δ),
      Real.sqrt_mul (mul_nonneg hM hR), Real.sqrt_sq_eq_abs, abs_of_nonneg hTest] at h
    rw [Real.sqrt_eq_rpow δ, Real.sqrt_eq_rpow (X^(-b)), ← Real.rpow_mul hx.le] at h
    rw [show -b*(1/2 : ℝ) = -b/2 by ring] at h
    exact h
  have hXpow : X^(-b/2) ≤ X^(-b0) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hXlocal : X⁻¹ ≤ X^(-b0) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hδlocal : δ ≤ δ^(1/2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδOne (show (1/2 : ℝ) ≤ 1 by norm_num)
  have hLocalPrice : |smooth-raw| ≤ localBound*δ^(1/2 : ℝ)*X^(-b0)*testCost :=
    hLocal.trans (by gcongr)
  have hWeakPrice : |raw-outgoing| ≤
      Real.sqrt (massBound*radialBound)*δ^(1/2 : ℝ)*X^(-b0)*testCost :=
    hGeom.trans (by gcongr)
  have hTriangle := abs_sub_le smooth raw outgoing
  calc
    |smooth-outgoing| ≤ _ := hTriangle
    _ ≤ _ := add_le_add hLocalPrice hWeakPrice
    _ = _ := by ring

/-- The width in (2033) simultaneously pays the loss in the test
norm and the growth of the Taylor remainder. The latter is the
remainder after the signed moments have removed all lower powers. -/
theorem early_base_point_split {δ X b0 A H B point smoothTest outgoingTest : ℝ}
    {D M : ℕ} (hδ : 0 < δ) (hδOne : δ ≤ 1) (hX : 1 ≤ X) (hb : 0 < b0)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (letWidth : ∀ w : ℝ, w = δ^(1/(8*((D : ℝ)+1))) * X^(-b0/(2*((D : ℝ)+1))) →
      |smoothTest-outgoingTest| ≤ A*δ^(1/2 : ℝ)*X^(-b0)*w^(-(D : ℝ)) ∧
      |point-smoothTest| ≤ H*(1+X)^3*w^M)
    (hOrderδ : 1/4 ≤ (M : ℝ)/(8*((D : ℝ)+1)))
    (hOrderX : 3 ≤ b0*(M : ℝ)/(2*((D : ℝ)+1)))
    (hOutgoing : |outgoingTest| ≤ B*δ) :
    |point| ≤ (A+8*H+B)*δ^(1/4 : ℝ) := by
  let ν : ℝ := 1/(8*((D : ℝ)+1))
  let γ : ℝ := b0/(2*((D : ℝ)+1))
  let w := δ^ν * X^(-γ)
  have hx : 0 < X := by linarith
  have hD1 : 0 < (D : ℝ)+1 := by positivity
  have hνD : ν*D ≤ 1/8 := by
    dsimp [ν]
    have h : (D : ℝ)/(8*((D : ℝ)+1)) ≤ 1/8 :=
      (div_le_iff₀ (by positivity)).2 (by linarith)
    simpa [div_eq_mul_inv, mul_comm] using h
  have hγD : γ*D ≤ b0 := by
    dsimp [γ]
    have h : b0*D/(2*((D : ℝ)+1)) ≤ b0 :=
      (div_le_iff₀ (by positivity)).2 (by nlinarith only [hb, mul_nonneg hb.le (Nat.cast_nonneg D)])
    simpa [div_eq_mul_inv, mul_right_comm] using h
  have hδOrder : 1/4 ≤ ν*M := by
    simpa [ν, div_eq_mul_inv, mul_comm] using hOrderδ
  have hXOrder : 3 ≤ γ*M := by
    simpa [γ, div_eq_mul_inv, mul_right_comm] using hOrderX
  obtain ⟨hWeak, hHigh⟩ := letWidth w (by simp [w, ν, γ, neg_div])
  have hWeakPrice : |smoothTest-outgoingTest| ≤ A*δ^(1/4 : ℝ) := by
    refine hWeak.trans ?_
    have hδPrice : δ^(1/2-ν*(D : ℝ)) ≤ δ^(1/4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδOne (by linarith)
    have hXPrice : X^(-b0+γ*(D : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX
        (show -b0+γ*(D : ℝ) ≤ 0 by linarith)
    calc
      _ = A * δ^(1/2-ν*(D : ℝ)) * X^(-b0+γ*(D : ℝ)) := by
        dsimp only [w]
        rw [Real.mul_rpow (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hx.le _),
          ← Real.rpow_mul hδ.le, ← Real.rpow_mul hx.le, Real.rpow_sub hδ, Real.rpow_add hx]
        simp only [mul_neg, neg_mul, neg_neg, div_eq_mul_inv, Real.rpow_neg hδ.le]
        ring
      _ ≤ _ := by
        simpa using mul_le_mul (mul_le_mul_of_nonneg_left hδPrice hA) hXPrice
          (Real.rpow_nonneg hx.le _) (by positivity)
  have hHighPrice : |point-smoothTest| ≤ 8*H*δ^(1/4 : ℝ) := by
    have hCube := pow_le_pow_left₀ (show 0 ≤ 1+X by positivity)
      (show 1+X ≤ 2*X by linarith) 3
    refine hHigh.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hCube hH) (pow_nonneg (by dsimp [w]; positivity) _)).trans ?_)
    have hδPrice : δ^(ν*(M : ℝ)) ≤ δ^(1/4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδOne hδOrder
    have hXPrice : X^(3-γ*(M : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX
        (show 3-γ*(M : ℝ) ≤ 0 by linarith)
    calc
      _ = 8*H * δ^(ν*(M : ℝ)) * X^(3-γ*(M : ℝ)) := by
        dsimp only [w]
        rw [← Real.rpow_natCast (δ^ν*X^(-γ)), Real.mul_rpow (Real.rpow_nonneg hδ.le _)
          (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hδ.le, ← Real.rpow_mul hx.le,
          Real.rpow_sub hx, neg_mul, Real.rpow_neg hx.le, Real.rpow_ofNat]
        ring
      _ ≤ _ := by
        simpa using mul_le_mul (mul_le_mul_of_nonneg_left hδPrice (show 0 ≤ 8*H by positivity))
          hXPrice (Real.rpow_nonneg hx.le _) (by positivity)
  have hOutgoingPrice : |outgoingTest| ≤ B*δ^(1/4 : ℝ) := by
    refine hOutgoing.trans (mul_le_mul_of_nonneg_left ?_ hB)
    simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδOne (show (1/4 : ℝ) ≤ 1 by norm_num)
  have ht := abs_sub_le point smoothTest 0
  have hs := abs_sub_le smoothTest outgoingTest 0
  simp only [sub_zero] at ht hs
  linarith only [ht, hs, hHighPrice, hWeakPrice, hOutgoingPrice,
    show (A+8*H+B)*δ^(1/4 : ℝ) = A*δ^(1/4 : ℝ)+8*H*δ^(1/4 : ℝ)+B*δ^(1/4 : ℝ) by ring]

/-- In the first cap, `delta=P⁻¹` and the area-weighted physical
readout converts by `hbar P⁻²`. A fixed graph loss of at most `1/8`
leaves the strict `P⁻¹/8` reserve against the original `d⁻²` current.
The cap remains on the original observing age `d`. -/
theorem early_base_physical_margin {P d κ hbar C price : ℝ}
    (hP : 1 ≤ P) (hd : 0 ≤ d) (hFirst : 4*d ≤ P) (hκ : κ ≤ 1/8)
    (hHbar : 0 ≤ hbar) (hC : 0 ≤ C)
    (hPrice : |price| ≤ hbar*P^(-(2 : ℝ))*(C*P^κ*(P⁻¹)^(1/4 : ℝ))) :
    d^2 * |price| ≤ (hbar*C/16) * P^(-(1/8 : ℝ)) := by
  have hp0 : 0 < P := by linarith
  have hPow : P^(-(2 : ℝ))*(C*P^κ*(P⁻¹)^(1/4 : ℝ)) =
      C*P^(κ-9/4) := by
    rw [Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le]
    calc
      _ = C*(P^(-(2 : ℝ))*P^κ*P^(-(1/4 : ℝ))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hp0, ← Real.rpow_add hp0]
        congr 2
        ring
  rw [mul_assoc hbar, hPow, ← mul_assoc] at hPrice
  have hDec := Real.rpow_le_rpow_of_exponent_le hP
    (show κ-9/4 ≤ -(17/8 : ℝ) by linarith)
  have hFinal : |price| ≤ hbar*C*P^(-(17/8 : ℝ)) := by
    exact hPrice.trans (mul_le_mul_of_nonneg_left hDec (mul_nonneg hHbar hC))
  have hdPow : d^2 ≤ (P/4)^2 := by
    exact pow_le_pow_left₀ hd (by linarith) 2
  calc
    _ ≤ (P/4)^2*(hbar*C*P^(-(17/8 : ℝ))) :=
      mul_le_mul hdPow hFinal (abs_nonneg _) (by positivity)
    _ = hbar*C/16*(P^(2 : ℝ)*P^(-(17/8 : ℝ))) := by
      rw [Real.rpow_ofNat]
      ring
    _ = _ := by
      rw [← Real.rpow_add hp0]
      norm_num

/-- The stationary reference term at the actual radius is negligible
relative to the `d⁻²` current, uniformly over the far early band.
Only the old stationary stress bound is needed as input. -/
theorem early_base_reference_uniform {α : ℝ} (hα : 0 < α) (hαOne : α < 1) :
    ∀ tolerance > 0, ∀ᶠ d : ℝ in atTop, ∀ R ≥ 1, d ≤ (7/4 : ℝ)*R^α →
      d^2 * R^(-(2 : ℝ)) * (1+Real.log R) < tolerance := by
  intro tolerance htol
  let power : ℝ := 2-2*α
  have hp : 0 < power := by dsimp [power]; linarith
  have hDecay : Tendsto (fun R : ℝ => R^(-power)*(1+Real.log R)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hp).add (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    change R^(-power)+Real.log R/R^power = R^(-power)*(1+Real.log R)
    rw [Real.rpow_neg hR.le]
    ring
  have hScaled : Tendsto (fun R : ℝ => (49/16 : ℝ)*(R^(-power)*(1+Real.log R))) atTop (𝓝 0) := by
    simpa using hDecay.const_mul (49/16 : ℝ)
  obtain ⟨R0, hR0⟩ := eventually_atTop.1 (hScaled.eventually (gt_mem_nhds htol))
  let threshold := max 1 R0
  have hThreshold : 0 ≤ threshold := zero_le_one.trans (le_max_left _ _)
  filter_upwards [eventually_gt_atTop ((7/4 : ℝ)*threshold^α)] with d hd
  intro R hR hBand
  have hRpos : 0 < R := by linarith
  have hdpos : 0 ≤ d := (by positivity : 0 ≤ (7/4 : ℝ)*threshold^α).trans hd.le
  have hLarge : R0 ≤ R := by
    by_contra! hSmall
    have hBound := Real.rpow_le_rpow hRpos.le (hSmall.le.trans (le_max_right 1 R0)) hα.le
    linarith
  have hSq := pow_le_pow_left₀ hdpos hBand 2
  have hLog : 0 ≤ 1+Real.log R := by linarith [Real.log_nonneg hR]
  calc
    _ ≤ ((7/4 : ℝ)*R^α)^2 * R^(-(2 : ℝ))*(1+Real.log R) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hSq (Real.rpow_nonneg hRpos.le _)) hLog
    _ = (49/16 : ℝ)*(R^(-power)*(1+Real.log R)) := by
      rw [mul_pow, ← Real.rpow_natCast (R^α), ← Real.rpow_mul hRpos.le]
      have hFactor : R^(α*2)*R^(-(2 : ℝ)) = R^(-power) := by
        rw [← Real.rpow_add hRpos]
        congr 1
        dsimp [power]
        ring
      calc
        _ = (49/16 : ℝ)*((R^(α*2)*R^(-(2 : ℝ)))*(1+Real.log R)) := by ring_nf
        _ = _ := by rw [hFactor]
    _ < tolerance := hR0 R hLarge

/-- The absolute first-cap outgoing stress uses the stationary
reference on the same physical radius and subtraction. From the
divided coincidence estimate and the reference bound, its physical
area-weighted stress is uniformly small against the original current. -/
theorem early_base_absolute_nn {α hbar κ C referenceC current : ℝ}
    (hα : 0 < α) (hαOne : α < 1) (hHbar : 0 ≤ hbar)
    (hκ : κ ≤ 1/8) (hC : 0 ≤ C) (hReferenceC : 0 ≤ referenceC)
    (hCurrent : 0 < current) {reference : ℝ → ℝ} {cap : ℝ → ℝ → ℝ}
    (hReference : ∀ R ≥ 1, |reference R| ≤ referenceC*R^(-(2 : ℝ))*(1+Real.log R))
    (hCompare : ∀ d ≥ 1, ∀ R ≥ 1, d ≤ (7/4 : ℝ)*R^α →
      ∃ P : ℝ, 4*d ≤ P ∧
        |cap d R - reference R| ≤ hbar*P^(-(2 : ℝ))*(C*P^κ*(P⁻¹)^(1/4 : ℝ))) :
    ∀ tolerance > 0, ∀ᶠ d : ℝ in atTop, ∀ R ≥ 1, d ≤ (7/4 : ℝ)*R^α →
      d^2 * |cap d R| / current < tolerance := by
  intro tolerance htol
  let bound := current*tolerance/2
  have hBound : 0 < bound := by dsimp [bound]; positivity
  have hSmallBase : Tendsto (fun d : ℝ => hbar*C/16 * d^(-(1/8 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/8 by norm_num)).const_mul (hbar*C/16)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hSmallBase.eventually (gt_mem_nhds hBound),
    early_base_reference_uniform hα hαOne (bound/(1+referenceC)) (by positivity)]
    with d hd hBase hRef
  intro R hR hBand
  obtain ⟨P, hP, hPrice⟩ := hCompare d hd R hR hBand
  have hDec := early_base_physical_margin (show 1 ≤ P by linarith) (show 0 ≤ d by linarith)
    hP hκ hHbar hC hPrice
  have hDiff : d^2*|cap d R-reference R| < bound :=
    hDec.trans_lt (by
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < d) (by linarith : d ≤ P)
          (by norm_num : -(1/8 : ℝ) ≤ 0)) (by positivity : 0 ≤ hbar*C/16)).trans_lt hBase)
  have hRefPrice := mul_le_mul_of_nonneg_left (hReference R hR) (sq_nonneg d)
  have hRefScaled := (lt_div_iff₀ (by linarith : 0 < 1+referenceC)).mp (hRef R hR hBand)
  have hRefNonneg : 0 ≤ d^2*R^(-(2 : ℝ))*(1+Real.log R) := by
    exact mul_nonneg (by positivity) (by linarith [Real.log_nonneg hR])
  have hRefDiff : d^2*|reference R| < bound := by nlinarith only [hRefPrice, hRefScaled, hRefNonneg]
  have hTriangle : |cap d R| ≤ |cap d R-reference R|+|reference R| := by
    simpa using abs_sub_le (cap d R) (reference R) 0
  apply (div_lt_iff₀ hCurrent).mpr
  have hTotal := mul_le_mul_of_nonneg_left hTriangle (sq_nonneg d)
  dsimp [bound] at hDiff hRefDiff
  nlinarith only [hTotal, hDiff, hRefDiff]

#print axioms early_base_moment_weights
#print axioms early_base_matched_test
#print axioms early_base_point_split
#print axioms early_base_physical_margin
#print axioms early_base_reference_uniform
#print axioms early_base_absolute_nn

end SixBirdsBH.Singularity
