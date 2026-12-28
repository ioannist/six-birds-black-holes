import SixBirdsBH.Thermodynamics.Shells

/-! Exact FINITE fixed-charge RN inverse-temperature sign. The threshold is
the three-radius finite threshold, not the continuum value r²/3. This leaf
consumes the SAME shell entropy/mass readouts, leaves area scale free, and
includes a strictly outer charged decreasing-branch control.
Source only; root owns focused compilation and routine repairs. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Thermodynamics.Sign.Charged
open SixBirdsBH.Thermodynamics.Shells

def finiteThreshold (r0 r1 r2 : ℝ) : ℝ := r0*r1*r2/(r0+r1+r2)

private theorem increment_pos (r0 r1 Q : ℝ) (h0 : 0 < r0) (h01 : r0 < r1)
    (hQ : |Q| < r0) : 0 < rnMass r1 Q-rnMass r0 Q := by
  have h1 : 0 < r1 := lt_trans h0 h01
  have hi := rn_inner_lt r0 Q h0 hQ
  have hsq : Q^2 < r0*r1 := by
    have hh := (div_lt_iff₀ h0).mp hi
    have hp := mul_lt_mul_of_pos_left h01 h0
    nlinarith
  rw [rn_mass_difference r0 r1 Q h0 h1]
  exact mul_pos (div_pos (sub_pos.mpr h01) (by norm_num))
    (sub_pos.mpr ((div_lt_one (mul_pos h0 h1)).2 hsq))

private theorem squared_grid_concave (r0 r1 r2 : ℝ)
    (h0 : 0 < r0) (h01 : r0 < r1) (h12 : r1 < r2)
    (hgrid : r0^2+r2^2 = 2*r1^2) : r0-2*r1+r2 < 0 := by
  have h1 : 0 < r1 := lt_trans h0 h01
  have h2 : 0 < r2 := lt_trans h1 h12
  have h02 : r0 < r2 := lt_trans h01 h12
  have hs : 0 < (r2-r0)^2 := sq_pos_of_pos (sub_pos.mpr h02)
  by_contra hn
  have hm : 0 ≤ (r0+r2-2*r1)*(r0+r2+2*r1) :=
    mul_nonneg (by linarith) (by positivity)
  nlinarith

/-- Exact second difference for equal squared-radius steps. -/
theorem rn_second_difference (r0 r1 r2 Q : ℝ)
    (h0 : 0 < r0) (h1 : 0 < r1) (h2 : 0 < r2)
    (hgrid : r0^2+r2^2 = 2*r1^2) :
    (rnMass r2 Q-rnMass r1 Q)-(rnMass r1 Q-rnMass r0 Q) =
      (r0-2*r1+r2)/2*(1-Q^2*(r0+r1+r2)/(r0*r1*r2)) := by
  have hg : Q^2*(r0^2-2*r1^2+r2^2) = 0 := by
    have hz : r0^2-2*r1^2+r2^2 = 0 := by linarith
    rw [hz,mul_zero]
  unfold rnMass
  field_simp [ne_of_gt h0,ne_of_gt h1,ne_of_gt h2]
  nlinarith [hg]

/-- Both inequalities are strict for every ordered positive triple. -/
theorem finite_threshold_bounds (r0 r1 r2 : ℝ)
    (h0 : 0 < r0) (h01 : r0 < r1) (h12 : r1 < r2) :
    r0^2/3 < finiteThreshold r0 r1 r2 ∧ finiteThreshold r0 r1 r2 < r2^2/3 := by
  have h1 : 0 < r1 := lt_trans h0 h01
  have h2 : 0 < r2 := lt_trans h1 h12
  have h02 : r0 < r2 := lt_trans h01 h12
  have hsum : 0 < r0+r1+r2 := by positivity
  have ha : r0*r0 < r1*r2 := by
    have hh := mul_lt_mul_of_pos_left h01 h0
    have hk := mul_lt_mul_of_pos_right h02 h1
    nlinarith
  have hb : r0*r1 < r1*r2 := by
    nlinarith [mul_lt_mul_of_pos_right h02 h1]
  have hc : r0*r2 < r1*r2 := mul_lt_mul_of_pos_right h01 h2
  have hd : r0*r1 < r2*r2 :=
    lt_trans (mul_lt_mul_of_pos_right h02 h1) (mul_lt_mul_of_pos_left h12 h2)
  have he : r0*r1 < r0*r2 := mul_lt_mul_of_pos_left h12 h0
  have hf : r0*r1 < r1*r2 := hb
  have hl : r0*r0+r0*r1+r0*r2 < 3*r1*r2 := by linarith
  have hu : 3*r0*r1 < r2*r2+r0*r2+r1*r2 := by linarith
  have hlmul := mul_lt_mul_of_pos_left hl h0
  have humul := mul_lt_mul_of_pos_left hu h2
  constructor
  · unfold finiteThreshold
    apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hsum).2
    nlinarith
  · unfold finiteThreshold
    apply (div_lt_div_iff₀ hsum (by norm_num : (0 : ℝ) < 3)).2
    nlinarith

/-- Exact FINITE classification. The positive entropy increment cancels;
the mass denominators are earned from the lower strict outer condition. -/
theorem finite_beta_sign (r0 r1 r2 Q sigma : ℝ)
    (h0 : 0 < r0) (h01 : r0 < r1) (h12 : r1 < r2)
    (hgrid : r0^2+r2^2 = 2*r1^2) (hQ : |Q| < r0) (hsigma : 0 < sigma) :
    (sigma/(rnMass r1 Q-rnMass r0 Q) < sigma/(rnMass r2 Q-rnMass r1 Q) ↔
      Q^2 < finiteThreshold r0 r1 r2) ∧
    (sigma/(rnMass r1 Q-rnMass r0 Q) = sigma/(rnMass r2 Q-rnMass r1 Q) ↔
      Q^2 = finiteThreshold r0 r1 r2) ∧
    (sigma/(rnMass r2 Q-rnMass r1 Q) < sigma/(rnMass r1 Q-rnMass r0 Q) ↔
      finiteThreshold r0 r1 r2 < Q^2) := by
  let d0 := rnMass r1 Q-rnMass r0 Q
  let d1 := rnMass r2 Q-rnMass r1 Q
  let A := (r0-2*r1+r2)/2
  let P := r0*r1*r2
  let S := r0+r1+r2
  let c := 1-Q^2*S/P
  have h1 : 0 < r1 := lt_trans h0 h01
  have h2 : 0 < r2 := lt_trans h1 h12
  have hd0 : 0 < d0 := increment_pos r0 r1 Q h0 h01 hQ
  have hd1 : 0 < d1 := increment_pos r1 r2 Q h1 h12 (lt_trans hQ h01)
  have hA : A < 0 := div_neg_of_neg_of_pos
    (squared_grid_concave r0 r1 r2 h0 h01 h12 hgrid) (by norm_num)
  have hP : 0 < P := mul_pos (mul_pos h0 h1) h2
  have hS : 0 < S := by dsimp [S]; positivity
  have hsecond : d1-d0 = A*c := rn_second_difference r0 r1 r2 Q h0 h1 h2 hgrid
  have hcross : P*c = P-Q^2*S := by
    dsimp [c]
    field_simp [ne_of_gt hP]
    <;> ring
  have hcpos : 0 < c ↔ Q^2 < finiteThreshold r0 r1 r2 := by
    calc
      0 < c ↔ 0 < P*c := (mul_pos_iff_of_pos_left hP).symm
      _ ↔ Q^2*S < P := by rw [hcross,sub_pos]
      _ ↔ Q^2 < finiteThreshold r0 r1 r2 := (lt_div_iff₀ hS).symm
  have hczero : c = 0 ↔ Q^2 = finiteThreshold r0 r1 r2 := by
    calc
      c = 0 ↔ P*c = 0 := by simp [ne_of_gt hP]
      _ ↔ Q^2*S = P := by rw [hcross]; constructor <;> intro h <;> linarith
      _ ↔ Q^2 = finiteThreshold r0 r1 r2 := (eq_div_iff (ne_of_gt hS)).symm
  have hcneg : c < 0 ↔ finiteThreshold r0 r1 r2 < Q^2 := by
    calc
      c < 0 ↔ P*c < 0 := by simp [mul_neg_iff,hP,not_lt_of_ge hP.le]
      _ ↔ P < Q^2*S := by rw [hcross,sub_neg]
      _ ↔ finiteThreshold r0 r1 r2 < Q^2 := (div_lt_iff₀ hS).symm
  have hdlt : d1 < d0 ↔ Q^2 < finiteThreshold r0 r1 r2 := by
    calc
      d1 < d0 ↔ d1-d0 < 0 := sub_neg.symm
      _ ↔ A*c < 0 := by rw [hsecond]
      _ ↔ 0 < c := by simp [mul_neg_iff,hA,not_lt_of_ge hA.le]
      _ ↔ Q^2 < finiteThreshold r0 r1 r2 := hcpos
  have hdeq : d0 = d1 ↔ Q^2 = finiteThreshold r0 r1 r2 := by
    calc
      d0 = d1 ↔ d1-d0 = 0 := by constructor <;> intro h <;> linarith
      _ ↔ A*c = 0 := by rw [hsecond]
      _ ↔ c = 0 := by simp [ne_of_lt hA]
      _ ↔ Q^2 = finiteThreshold r0 r1 r2 := hczero
  have hdgt : d0 < d1 ↔ finiteThreshold r0 r1 r2 < Q^2 := by
    calc
      d0 < d1 ↔ 0 < d1-d0 := sub_pos.symm
      _ ↔ 0 < A*c := by rw [hsecond]
      _ ↔ c < 0 := by simp [mul_pos_iff,hA,not_lt_of_ge hA.le]
      _ ↔ finiteThreshold r0 r1 r2 < Q^2 := hcneg
  have hbeq : sigma/d0 = sigma/d1 ↔ d0 = d1 := by
    constructor
    · intro he
      have hh := (div_eq_div_iff (ne_of_gt hd0) (ne_of_gt hd1)).mp he
      exact (mul_left_cancel₀ (ne_of_gt hsigma) hh).symm
    · intro he
      rw [he]
  exact ⟨(div_lt_div_iff_of_pos_left hsigma hd0 hd1).trans hdlt,
    hbeq.trans hdeq,(div_lt_div_iff_of_pos_left hsigma hd1 hd0).trans hdgt⟩

private def firstRadius {K C : ℕ} (a : ℝ) (i : Fin K) (q : Fin (C+1)) : ℝ :=
  radius a ((i.castSucc.castSucc,q) : Sector (K+1) C)

private def middleRadius {K C : ℕ} (a : ℝ) (i : Fin K) (q : Fin (C+1)) : ℝ :=
  radius a ((i.succ.castSucc,q) : Sector (K+1) C)

private def lastRadius {K C : ℕ} (a : ℝ) (i : Fin K) (q : Fin (C+1)) : ℝ :=
  radius a ((i.succ.succ,q) : Sector (K+1) C)

def shellThreshold {K C : ℕ} (a : ℝ) (i : Fin K) (q : Fin (C+1)) : ℝ :=
  finiteThreshold (firstRadius a i q) (middleRadius a i q) (lastRadius a i q)

private theorem shell_grid {K C : ℕ} (a : ℝ) (ha : 0 < a)
    (i : Fin K) (q : Fin (C+1)) :
    0 < firstRadius a i q ∧ firstRadius a i q < middleRadius a i q ∧
      middleRadius a i q < lastRadius a i q ∧
      (firstRadius a i q)^2+(lastRadius a i q)^2 = 2*(middleRadius a i q)^2 ∧
      (lastRadius a i q)^2-(firstRadius a i q)^2 = 2*(a/(4*Real.pi)) := by
  have hmid : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  have h0 := radius_step_sq a ha i.castSucc q
  have h1 := radius_step_sq a ha i.succ q
  have hp0 := radius_step_pos a ha i.castSucc q
  have hp1 := radius_step_pos a ha i.succ q
  rw [hmid] at h0 hp0
  refine ⟨radius_pos a ha _,hp0,hp1,?_,?_⟩
  · change (radius a ((i.castSucc.castSucc,q) : Sector (K+1) C))^2 +
        (radius a ((i.succ.succ,q) : Sector (K+1) C))^2 =
      2*(radius a ((i.succ.castSucc,q) : Sector (K+1) C))^2
    linarith
  · change (radius a ((i.succ.succ,q) : Sector (K+1) C))^2 -
        (radius a ((i.castSucc.castSucc,q) : Sector (K+1) C))^2 =
      2*(a/(4*Real.pi))
    linarith

/-- Actual original finite shell edges at the SAME fixed charge label. -/
theorem shell_beta_sign {K C : ℕ} (a h : ℝ) (ha : 0 < a)
    (i : Fin K) (q : Fin (C+1))
    (hQ : |h*(q.val : ℝ)| < radius a ((i.castSucc.castSucc,q) : Sector (K+1) C)) :
    (directionalInverseTemperature (K:=K+1) a h i.castSucc q <
      directionalInverseTemperature (K:=K+1) a h i.succ q ↔
      (h*(q.val : ℝ))^2 < shellThreshold a i q) ∧
    (directionalInverseTemperature (K:=K+1) a h i.castSucc q =
      directionalInverseTemperature (K:=K+1) a h i.succ q ↔
      (h*(q.val : ℝ))^2 = shellThreshold a i q) ∧
    (directionalInverseTemperature (K:=K+1) a h i.succ q <
      directionalInverseTemperature (K:=K+1) a h i.castSucc q ↔
      shellThreshold a i q < (h*(q.val : ℝ))^2) := by
  obtain ⟨h0,h01,h12,hgrid,_⟩ := shell_grid a ha i q
  have hmid : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  have hh := finite_beta_sign (firstRadius a i q) (middleRadius a i q)
    (lastRadius a i q) (h*(q.val : ℝ)) (Real.log 2) h0 h01 h12 hgrid hQ
    (Real.log_pos (by norm_num))
  simpa only [directionalInverseTemperature,entropy_difference_log_two,
    massDifference,mass,charge,firstRadius,middleRadius,lastRadius,hmid,shellThreshold] using hh

/-- Sufficient increasing branch, scoped to the actual source direction.
It is stronger than necessary at finite spacing because tau > r0²/3. -/
theorem shell_beta_increases_far {K C : ℕ} (a h : ℝ) (ha : 0 < a)
    (i : Fin K) (q : Fin (C+1))
    (hfar : 3*(h*(q.val : ℝ))^2 ≤
      (radius a ((i.castSucc.castSucc,q) : Sector (K+1) C))^2) :
    directionalInverseTemperature (K:=K+1) a h i.castSucc q <
      directionalInverseTemperature (K:=K+1) a h i.succ q := by
  obtain ⟨h0,h01,h12,_,_⟩ := shell_grid a ha i q
  change 3*(h*(q.val : ℝ))^2 ≤ (firstRadius a i q)^2 at hfar
  have hQsq : (h*(q.val : ℝ))^2 < (firstRadius a i q)^2 := by
    nlinarith [sq_pos_of_pos h0,sq_nonneg (h*(q.val : ℝ))]
  have hQ : |h*(q.val : ℝ)| < firstRadius a i q :=
    abs_lt.mpr ⟨by nlinarith,by nlinarith⟩
  apply (shell_beta_sign a h ha i q hQ).1.mpr
  have hb := (finite_threshold_bounds _ _ _ h0 h01 h12).1
  change (firstRadius a i q)^2/3 < shellThreshold a i q at hb
  nlinarith

/-- Quantified finite-to-continuum comparison. The final error is normalized
by r0²; normalization by the continuum THRESHOLD r0²/3 is three times larger. -/
theorem shell_threshold_error {K C : ℕ} (a : ℝ) (ha : 0 < a)
    (i : Fin K) (q : Fin (C+1)) :
    let r0 := radius a ((i.castSucc.castSucc,q) : Sector (K+1) C)
    0 < shellThreshold a i q-r0^2/3 ∧
      shellThreshold a i q-r0^2/3 < 2*(a/(4*Real.pi))/3 ∧
      (shellThreshold a i q-r0^2/3)/r0^2 <
        2/(3*(quanta ((i.castSucc.castSucc,q) : Sector (K+1) C) : ℝ)) := by
  dsimp only
  obtain ⟨h0,h01,h12,_,hspan⟩ := shell_grid a ha i q
  obtain ⟨hlo,hhi⟩ := finite_threshold_bounds _ _ _ h0 h01 h12
  change (firstRadius a i q)^2/3 < shellThreshold a i q at hlo
  change shellThreshold a i q < (lastRadius a i q)^2/3 at hhi
  have he0 : 0 < shellThreshold a i q-(firstRadius a i q)^2/3 := sub_pos.mpr hlo
  have he1 : shellThreshold a i q-(firstRadius a i q)^2/3 <
      2*(a/(4*Real.pi))/3 := by linarith
  have hn : (0 : ℝ) < (quanta ((i.castSucc.castSucc,q) : Sector (K+1) C) : ℝ) := by
    exact_mod_cast quanta_positive ((i.castSucc.castSucc,q) : Sector (K+1) C)
  have hs : (firstRadius a i q)^2 =
      (quanta ((i.castSucc.castSucc,q) : Sector (K+1) C) : ℝ)*(a/(4*Real.pi)) := by
    dsimp only [firstRadius]
    rw [radius_sq a ha,area]
    ring
  refine ⟨he0,he1,?_⟩
  change (shellThreshold a i q-(firstRadius a i q)^2/3)/(firstRadius a i q)^2 <
    2/(3*(quanta ((i.castSucc.castSucc,q) : Sector (K+1) C) : ℝ))
  apply (div_lt_div_iff₀ (sq_pos_of_pos h0) (mul_pos (by norm_num) hn)).2
  have hm := mul_lt_mul_of_pos_right he1 hn
  nlinarith

/-- Concrete strictly outer source with DECREASING beta. This is the original
shell family n=1,2,3, not a substituted continuum sign criterion. -/
theorem initial_strict_outer_decrease :
    (|(9/10 : ℝ)| * (1 : ℝ) < Real.sqrt ((4*Real.pi)/(4*Real.pi))) ∧
    directionalInverseTemperature (K:=2) (C:=1) (4*Real.pi) (9/10) (1 : Fin 2) (1 : Fin 2) <
      directionalInverseTemperature (K:=2) (C:=1) (4*Real.pi) (9/10) (0 : Fin 2) (1 : Fin 2) := by
  have ha : (0 : ℝ) < 4*Real.pi := by positivity
  have hbound : |(9/10 : ℝ)| * (1 : ℝ) < Real.sqrt ((4*Real.pi)/(4*Real.pi)) := by
    rw [div_self (ne_of_gt ha)]
    norm_num
  let i : Fin 1 := 0
  let q : Fin 2 := 1
  let r0 := firstRadius (4*Real.pi) i q
  let r1 := middleRadius (4*Real.pi) i q
  let r2 := lastRadius (4*Real.pi) i q
  obtain ⟨hp0,h01,h12,_,_⟩ := shell_grid (4*Real.pi) ha i q
  have hp1 : 0 < r1 := lt_trans hp0 h01
  have hp2 : 0 < r2 := lt_trans hp1 h12
  have hs0 : r0^2 = 1 := by
    dsimp [r0,firstRadius]
    rw [radius_sq _ ha]
    norm_num [area,quanta,i,q] <;> field_simp [ne_of_gt Real.pi_pos]
  have hs1 : r1^2 = 2 := by
    dsimp [r1,middleRadius]
    rw [radius_sq _ ha]
    norm_num [area,quanta,i,q] <;> field_simp [ne_of_gt Real.pi_pos]
  have hs2 : r2^2 = 3 := by
    dsimp [r2,lastRadius]
    rw [radius_sq _ ha]
    norm_num [area,quanta,i,q] <;> field_simp [ne_of_gt Real.pi_pos]
  have hr0 : r0 = 1 := by nlinarith
  have hu1 : r1 < 3/2 := by nlinarith
  have hu2 : r2 < 7/4 := by nlinarith
  have hl1 : 4/3 < r1 := by nlinarith
  have hl2 : 5/3 < r2 := by nlinarith
  have hp : r1*r2 < (3/2 : ℝ)*(7/4) :=
    lt_trans (mul_lt_mul_of_pos_right hu1 hp2)
      (mul_lt_mul_of_pos_left hu2 (by norm_num))
  have hsum : 0 < r0+r1+r2 := by positivity
  have hthreshold : shellThreshold (4*Real.pi) i q < ((9/10 : ℝ)*(q.val : ℝ))^2 := by
    change finiteThreshold r0 r1 r2 < _
    unfold finiteThreshold
    apply (div_lt_iff₀ hsum).2
    norm_num [q]
    rw [hr0]
    nlinarith
  have hQ := catalog_strict_outer (K:=2) (C:=1) (4*Real.pi) (9/10) ha
    (by simpa only [Nat.cast_one] using hbound)
    ((i.castSucc.castSucc,q) : Sector 2 1)
  have hb := (shell_beta_sign (4*Real.pi) (9/10) ha i q hQ).2.2.mpr hthreshold
  exact ⟨hbound,by simpa only [i,q] using hb⟩

#print axioms finiteThreshold
#print axioms rn_second_difference
#print axioms finite_threshold_bounds
#print axioms finite_beta_sign
#print axioms shellThreshold
#print axioms shell_beta_sign
#print axioms shell_beta_increases_far
#print axioms shell_threshold_error
#print axioms initial_strict_outer_decrease

end SixBirdsBH.Thermodynamics.Sign.Charged
