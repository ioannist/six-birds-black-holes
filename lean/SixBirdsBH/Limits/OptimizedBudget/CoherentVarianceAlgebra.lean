import Mathlib.Tactic

/-! Real algebra for the ACTUAL coherent pair second-moment envelope.
The scalar second expression is exactly the orbit-card/rank-count expression;
no probability, variance estimate, independence or limiting law is a premise.
The physical carrier/cast identifications belong to CoherentPairVariance. -/
noncomputable section
namespace SixBirdsBH.Limits.OptimizedBudget.CoherentVarianceAlgebra

def antiSize (q : ℝ) : ℝ := q*(q-1)/2

def decoratedSize (q : ℝ) : ℝ := antiSize q*(q/4-1)

def decoratedTwoSize (q : ℝ) : ℝ := antiSize q*(q/4-1)*(q/8-2)

def scalarMean (q R M : ℝ) : ℝ := R^2*M/antiSize q

def rootSum (E0 E1 E2 : ℝ) : ℝ := Real.sqrt E0+Real.sqrt E1+Real.sqrt E2

/-- Exact real analogue of secondEnvelope: the X difference preserves Z,
so the order of rank-one energies is E1,E0,E2, as in the physical theorem. -/
def scalarSecond (q R M E0 E1 E2 : ℝ) : ℝ :=
  R^2*(M/antiSize q+
    (R-1)*(E1/decoratedSize q+E0/decoratedSize q+E2/decoratedSize q)+
    (R-1)*(R-2)*((M^2+Real.sqrt q*(rootSum E0 E1 E2)^2+6*q*M)/16)/
      decoratedTwoSize q)

def rawEnvelope (q R M E0 E1 E2 : ℝ) : ℝ :=
  (scalarSecond q R M E0 E1 E2-(scalarMean q R M)^2)/(scalarMean q R M)^2

def rankWeight (R : ℝ) : ℝ := (R-1)*(R-2)/R^2

def orbitFactor (q : ℝ) : ℝ := q*(q-1)/((q-4)*(q-16))

/-- The multiplicity of rank-two differences is at most all ordered indices.
This is earned for real R>=4, not inserted as a moment/probability field. -/
theorem rank_weight_bounds (R : ℝ) (hR : 4≤R) :
    0≤rankWeight R ∧ rankWeight R≤1 := by
  have hr : 0<R := by linarith
  have hs : 0<R^2 := sq_pos_of_pos hr
  constructor
  · unfold rankWeight
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hs.le
  · unfold rankWeight
    apply (div_le_iff₀ hs).mpr
    nlinarith

theorem orbit_factor_pos (q : ℝ) (hq : 16<q) : 0<orbitFactor q := by
  unfold orbitFactor
  exact div_pos (mul_pos (by linarith) (by linarith))
    (mul_pos (by linarith) (by linarith))

/-- Three-term Cauchy--Schwarz, including zero energies. -/
private theorem three_root_bound (E0 E1 E2 : ℝ)
    (h0 : 0≤E0) (h1 : 0≤E1) (h2 : 0≤E2) :
    (rootSum E0 E1 E2)^2≤3*(E0+E1+E2) := by
  unfold rootSum
  nlinarith [Real.sq_sqrt h0,Real.sq_sqrt h1,Real.sq_sqrt h2,
    sq_nonneg (Real.sqrt E0-Real.sqrt E1),
    sq_nonneg (Real.sqrt E0-Real.sqrt E2),
    sq_nonneg (Real.sqrt E1-Real.sqrt E2)]

/-- Exact identity before the rank coefficient is enlarged. The 1/16 from
four characters and the two decorated orbit sizes earn K, rather than
supplying K as a normalized-moment hypothesis. -/
private theorem raw_decomposition (q R M E0 E1 E2 : ℝ)
    (hq : 16<q) (hR : 0<R) (hM : 0<M) :
    rawEnvelope q R M E0 E1 E2 =
      antiSize q/(R^2*M)+
      antiSize q*(R-1)/(R^2*(q/4-1))*((E0+E1+E2)/M^2)+
      rankWeight R*orbitFactor q*
        (1+Real.sqrt q*(rootSum E0 E1 E2)^2/M^2+6*q/M)-1 := by
  have hq0 : q≠0 := ne_of_gt (by linarith : 0<q)
  have hq1 : q-1≠0 := ne_of_gt (by linarith : 0<q-1)
  have hq4 : q-4≠0 := ne_of_gt (by linarith : 0<q-4)
  have hq16 : q-16≠0 := ne_of_gt (by linarith : 0<q-16)
  have hd3 : q/4-1≠0 := ne_of_gt (by linarith : 0<q/4-1)
  have hd4 : q/8-2≠0 := ne_of_gt (by linarith : 0<q/8-2)
  unfold rawEnvelope scalarSecond scalarMean decoratedSize decoratedTwoSize
    antiSize rankWeight orbitFactor
  field_simp [hq0,hq1,hq4,hq16,hd3,hd4,ne_of_gt hR,ne_of_gt hM] <;> ring_nf <;>
    field_simp [show (-16+q)≠0 by linarith,show (-4+q)≠0 by linarith] <;> ring

/-- Direct scalar cleanup of the earned physical no-hit envelope. Each
energy is the actual constant-fiber value M^2/Pi; no square-root division
identity, variance bound or supplied probability law is required. -/
theorem clean_no_hit_envelope (q R M P0 P1 P2 : ℝ)
    (hq : 16<q) (hR : 4≤R) (hM : 0<M)
    (hP0 : 0<P0) (hP1 : 0<P1) (hP2 : 0<P2) :
    rawEnvelope q R M (M^2/P0) (M^2/P1) (M^2/P2) ≤
      antiSize q/(R^2*M)+
      antiSize q*(R-1)/(R^2*(q/4-1))*(1/P0+1/P1+1/P2)+
      (orbitFactor q-1)+
      orbitFactor q*(3*Real.sqrt q*(1/P0+1/P1+1/P2)+6*q/M) := by
  have hr : 0<R := by linarith
  have hM2 : 0<M^2 := sq_pos_of_pos hM
  have hE0 : 0≤M^2/P0 := div_nonneg hM2.le hP0.le
  have hE1 : 0≤M^2/P1 := div_nonneg hM2.le hP1.le
  have hE2 : 0≤M^2/P2 := div_nonneg hM2.le hP2.le
  have he : (M^2/P0+M^2/P1+M^2/P2)/M^2=1/P0+1/P1+1/P2 := by
    field_simp [ne_of_gt hP0,ne_of_gt hP1,ne_of_gt hP2,ne_of_gt hM] <;> ring
  have hs := three_root_bound (M^2/P0) (M^2/P1) (M^2/P2) hE0 hE1 hE2
  have hs' : (rootSum (M^2/P0) (M^2/P1) (M^2/P2))^2/M^2≤
      3*(1/P0+1/P1+1/P2) := by
    calc
      _≤(3*(M^2/P0+M^2/P1+M^2/P2))/M^2 :=
        div_le_div_of_nonneg_right hs hM2.le
      _=_ := by rw [mul_div_assoc,he]
  have hin : 1+Real.sqrt q*(rootSum (M^2/P0) (M^2/P1) (M^2/P2))^2/M^2+6*q/M≤
      1+3*Real.sqrt q*(1/P0+1/P1+1/P2)+6*q/M := by
    have hh := mul_le_mul_of_nonneg_left hs' (Real.sqrt_nonneg q)
    have hh' : Real.sqrt q*(rootSum (M^2/P0) (M^2/P1) (M^2/P2))^2/M^2≤
        3*Real.sqrt q*(1/P0+1/P1+1/P2) := by
      convert hh using 1 <;> ring
    linarith
  have hw := rank_weight_bounds R hR
  have hk := orbit_factor_pos q hq
  have hT : 0≤1+3*Real.sqrt q*(1/P0+1/P1+1/P2)+6*q/M := by
    have hqpos : 0<q := by linarith
    positivity
  have hmul : rankWeight R*orbitFactor q*
      (1+Real.sqrt q*(rootSum (M^2/P0) (M^2/P1) (M^2/P2))^2/M^2+6*q/M)≤
      orbitFactor q*(1+3*Real.sqrt q*(1/P0+1/P1+1/P2)+6*q/M) := by
    calc
      _≤rankWeight R*orbitFactor q*
          (1+3*Real.sqrt q*(1/P0+1/P1+1/P2)+6*q/M) :=
        mul_le_mul_of_nonneg_left hin (mul_nonneg hw.1 hk.le)
      _≤_ := by
        have hh := mul_le_mul_of_nonneg_right hw.2 (mul_nonneg hk.le hT)
        simpa only [one_mul,mul_assoc] using hh
  rw [raw_decomposition q R M _ _ _ hq hr hM,he]
  nlinarith

end SixBirdsBH.Limits.OptimizedBudget.CoherentVarianceAlgebra
