import SixBirdsBH.Closure.Smoothness.CoherentSelectorWord

/-! Integer drive and carrier ratios. Retain the scalar oscillator term
as well as the qubit drive. All phase bounds use actual pulse duration. -/
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator Real
namespace SixBirdsBH.Closure.Smoothness.LaboratoryFrame
open SixBirdsQGGR CalibratedPulses PeriodMatchedSelector ControlledWordBounds
  CoherentSelectorWord ReadoutReplacements
open SixBirdsBH.Evaporation (Qubit)
set_option synthInstance.maxSize 1300
set_option maxHeartbeats 1500000

def duration (χ q : ℝ) := π*q/χ
def signed (χ T : ℝ) := -(χ/2)*T

theorem nominal {χ : ℝ} (hχ : 0 < χ) (q : ℝ) : signed χ (duration χ q) = time q := by
  unfold signed duration time
  field_simp

/-- Twice the signed frequency in units of χ. D=Δ/χ, C=ωc/χ. -/
def winding (C D n j : ℕ) (i : Qubit) : ℤ :=
  2 * (C:ℤ) * (n + (i.val:ℤ)) + (2*(D:ℤ)+1+2*j)*i.val - n

theorem frequency (C D n j : ℕ) (i : Qubit) (χ : ℝ) :
    χ/2 * winding C D n j i =
    (χ*C)*(n+(i.val:ℝ))+(χ*D+χ/2+j*χ)*i.val-χ*n/2 := by
  unfold winding
  push_cast
  ring

def frame (w : Qubit → ℤ) (t : ℝ) : CMatrix Qubit Qubit :=
  Matrix.diagonal fun i => phase (t * w i)

theorem frame_closed (w : Qubit → ℤ) {q : ℕ} (hq : 4 ∣ q) :
    frame w (time q) = 1 := by
  unfold frame
  simp only [free q hq]
  exact Matrix.diagonal_one

theorem frame_unit (w : Qubit → ℤ) (t : ℝ) :
    frame w t ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (frame w t)ᴴ * frame w t = 1
  rw [frame,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  have hp (x : ℝ) : star (phase x) * phase x = 1 := by
    simp [phase,← Complex.exp_conj,← Complex.exp_add]
  simpa only [Pi.star_apply,hp] using
    (show Matrix.diagonal (fun i => (star (phase (t * w i)) * phase (t * w i))) = 1 by
      simp only [hp,Matrix.diagonal_one])

def spin (w : Qubit → ℤ) := ∑ i, |(w i:ℝ)|

theorem frame_timing (w : Qubit → ℤ) {q : ℕ} (hq : 4 ∣ q)
    {t b : ℝ} (hb : 0 < b) (hu : b ≤ 1) (ht : |t-time q| ≤ tolerance b (spin w)) :
    Close (frame w t) 1 b := by
  refine ⟨frame_unit w t,one_mem _,?_⟩
  rw [frame,← Matrix.diagonal_one,Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hb.le).mpr
  intro i
  have hm : 0 ≤ spin w := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hw : |(w i:ℝ)| ≤ spin w :=
    Finset.single_le_sum (f:=fun i => |(w i:ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  change ‖phase (t*w i)-1‖ ≤ b
  rw [show t*w i = time q * w i + w i * (t-time q) by ring, shift q hq]
  exact timing (phase_allowance hm ht _ hw) hu

def allowance (w : Qubit → ℤ) (m q b : ℝ) :=
  min (tolerance b (spin w)) (tolerance b (SpectralContact.bound (hermitian m q) m))

theorem allowance_pos (w : Qubit → ℤ) (m q : ℝ) {b : ℝ} (hb : 0 < b) :
    0 < allowance w m q b := by
  unfold allowance tolerance spin SpectralContact.bound
  apply lt_min <;> positivity

def lab (C D n j : ℕ) (χ T b : ℝ) :=
  frame (winding C D n j) (signed χ T) *
    SpectralContact.run (G ((n:ℝ)-j) (periods b)) ((n:ℝ)-j) (signed χ T)

theorem applied (C D n j : ℕ) {χ T b : ℝ} (hχ : 0 < χ) (hb : 0 < b) (hu : b ≤ 1)
    (ht : |T-duration χ (periods b)| ≤
      allowance (winding C D n j) ((n:ℝ)-j) (periods b) b / (χ/2)) :
    Close (lab C D n j χ T b) (target n j) (3*b) := by
  let m := (n:ℝ)-j
  let w := winding C D n j
  let q := periods b
  have ha : |signed χ T - time q| ≤ allowance w m q b := by
    rw [← nominal hχ, signed, signed, ← mul_sub, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < χ/2), mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < χ/2)).mp ht
  have hf := frame_timing w (q:=q) (period_budget hb).2.1 hb hu (le_min_iff.mp ha).1
  have h₀ : Close (SpectralContact.run (G m q) m (signed χ T)) (contact m q) b :=
    ⟨SpectralContact.unitary (hermitian _ _) _ _,SpectralContact.unitary (hermitian _ _) _ _,
      SpectralContact.area (hermitian _ _) _ _ _ _ hb hu (le_min_iff.mp ha).2⟩
  have h₁ : Close (contact m q) (target n j) b :=
    ⟨h₀.ideal,target_unit _ _,uniform _ _ hb hu⟩
  have hh := hf.mul (h₀.chain h₁)
  rw [one_mul,show b+(b+b)=3*b by ring] at hh
  exact hh

/-- A common physical clock guard for both pulses on every occupation
through N, including the enlarged band used to compare actual fields.
L may include all carrier, dressing and calibration coefficients. -/
theorem guard (C D N : ℕ) {χ b L : ℝ} (hχ : 0 < χ) (hb : 0 < b) (hu : b ≤ 1) (hL : 0 < L) :
    ∃ η : ℝ, 0 < η ∧ η < duration χ (periods b) ∧ L*η ≤ b ∧
      ∀ T₀ T₁ : ℝ, |T₀-duration χ (periods b)| ≤ η →
        |T₁-duration χ (periods b)| ≤ η →
        Close (Matrix.blockDiagonal fun n : Fin (N+1) =>
          X * (lab C D n 1 χ T₁ b * lab C D n 0 χ T₀ b))
          (Matrix.blockDiagonal fun n : Fin (N+1) => flags n) (6*b) := by
  let T := duration χ (periods b)
  have hT : 0 < T := by
    have := (period_budget hb).1
    unfold T duration
    positivity
  let cap (p : Fin (N+1) × Fin 2) :=
    allowance (winding C D p.1 p.2) ((p.1.val:ℝ)-p.2.val) (periods b) b / (χ/2)
  have hc : ∀ p, 0 < cap p := fun p => div_pos (allowance_pos _ _ _ hb) (by positivity)
  obtain ⟨η,hη,hs,_,ha⟩ := simultaneous cap hc 0
    (lt_min (by positivity : 0 < T/2) (div_pos hb hL))
  simp only [share,Nat.cast_zero,zero_add,div_one] at ha
  have hh := le_min_iff.mp hs
  refine ⟨η,hη,lt_of_le_of_lt hh.1 (by unfold T at *;linarith),
    (mul_comm L η).le.trans ((le_div_iff₀ hL).mp hh.2),?_⟩
  intro T₀ T₁ h₀ h₁
  apply parallel _ _ (by positivity)
  intro n
  have h0 := applied C D n 0 hχ hb hu (h₀.trans (ha (n,0)).le)
  have h1 := applied C D n 1 hχ hb hu (h₁.trans (ha (n,1)).le)
  have hw := (ControlledWordBounds.exact flip_unit).mul (h1.mul h0)
  rw [show (0:ℝ)+(3*b+3*b)=6*b by ring] at hw
  exact hw

#print axioms guard
#print axioms nominal
#print axioms frequency
#print axioms frame_closed
#print axioms frame_unit
#print axioms frame_timing
#print axioms allowance_pos
#print axioms applied
