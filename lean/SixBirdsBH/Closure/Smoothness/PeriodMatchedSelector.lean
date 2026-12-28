import SixBirdsBH.Closure.Smoothness.SpectralContact
import SixBirdsBH.Closure.Smoothness.OccupiedContact

/-! Exact spin exponential in every occupation. The chosen integer q
depends on the allowance. The scalar and centered free revolutions are
removed before bounding the two residual phases. -/
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator Real
namespace SixBirdsBH.Closure.Smoothness.PeriodMatchedSelector
open SixBirdsQGGR CalibratedPulses SelectiveReadout
open SixBirdsBH.Evaporation (Qubit)
set_option synthInstance.maxSize 1300
set_option maxHeartbeats 1500000

def G (m q : ℝ) : CMatrix Qubit Qubit := fun i j => (centeredGenerator m q i j : ℂ)
def time (q : ℝ) : ℝ := -(π*q/2)
def contact (m q : ℝ) := SpectralContact.run (G m q) m (time q)

theorem hermitian (m q : ℝ) : (G m q).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply,G,centeredGenerator]

theorem square (m q : ℝ) :
    G m q * G m q = ((radius m q:ℂ)^2) • (1 : CMatrix Qubit Qubit) := by
  rw [← Complex.ofReal_pow,radius_square]
  ext i j
  have he := congrArg Complex.ofReal (congrArg (fun A : Matrix Qubit Qubit ℝ => A i j)
    (centered_generator_square m q))
  simpa [G,Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,apply_ite Complex.ofReal] using he

theorem signs (m q : ℝ) (i : Qubit) :
    (hermitian m q).eigenvalues i = radius m q ∨
    (hermitian m q).eigenvalues i = -radius m q := by
  let h := hermitian m q
  let e := Unitary.conjStarAlgAut ℂ (CMatrix Qubit Qubit) h.eigenvectorUnitary
  let d : Qubit → ℂ := fun i => (h.eigenvalues i:ℂ)
  have he : G m q = e (Matrix.diagonal d) := h.spectral_theorem
  have hh : Matrix.diagonal d * Matrix.diagonal d =
      ((radius m q:ℂ)^2) • (1 : CMatrix Qubit Qubit) := by
    have hh : e (Matrix.diagonal d * Matrix.diagonal d) =
        e (((radius m q:ℂ)^2) • (1 : CMatrix Qubit Qubit)) := by
      rw [map_mul e,map_smul e,map_one e,← he,square]
    exact e.injective hh
  rw [Matrix.diagonal_mul_diagonal] at hh
  have hv := congrArg (fun A : CMatrix Qubit Qubit => A i i) hh
  have hr : (h.eigenvalues i)^2 = (radius m q)^2 := by
    apply Complex.ofReal_injective
    simpa [d,pow_two] using hv
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hr

theorem free (q : ℕ) (hq : 4 ∣ q) (m : ℤ) :
    phase (time q * (m:ℝ)) = 1 := by
  obtain ⟨k,rfl⟩ := hq
  unfold phase time
  convert Complex.exp_int_mul_two_pi_mul_I (-(k:ℤ)*m) using 2
  push_cast
  ring

theorem shift (q : ℕ) (hq : 4 ∣ q) (m : ℤ) (x : ℝ) :
    phase (time q * (m:ℝ) + x) = phase x := by
  rw [show phase (time q * (m:ℝ) + x) = phase (time q * (m:ℝ)) * phase x by
    simp only [phase,Complex.ofReal_add,add_mul,Complex.exp_add],free q hq,one_mul]

theorem signed_shift (q : ℕ) (hq : 4 ∣ q) (m : ℤ) (z : ℝ)
    (hz : z = radius m q ∨ z = -radius m q) :
    phase (time q * ((m:ℝ)+z)) = phase (phaseShift m q) ∨
    phase (time q * ((m:ℝ)+z)) = phase (-phaseShift m q) := by
  rcases hz with rfl|rfl
  · right
    rw [show time q * ((m:ℝ)+radius m q) =
      time q * ((m+|m|:ℤ):ℝ) + -phaseShift m q by
        push_cast; unfold time phaseShift; ring]
    exact shift _ hq _ _
  · left
    rw [show time q * ((m:ℝ)+ -radius m q) =
      time q * ((m-|m|:ℤ):ℝ) + phaseShift m q by
        push_cast; unfold time phaseShift; ring]
    exact shift _ hq _ _

theorem off (n j : ℕ) (hn : n ≠ j) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) :
    ‖contact ((n:ℝ)-j) (periods b) - 1‖ ≤ b := by
  let q := periods b
  let m := (n:ℤ) - j
  have hq : 4 ∣ q := (period_budget hb).2.1
  have hm : (m:ℝ) = (n:ℝ)-j := by unfold m; push_cast; rfl
  rw [← hm,contact,SpectralContact.form (hermitian m q)]
  apply SpectralContact.norm_one _ _ hb.le
  intro i
  rcases signed_shift q hq m _ (signs m q i) with h|h
  · rw [h,hm]
    simpa only [CalibratedPulses.residual,if_neg hn,if_true] using every_selector n j true hb hu
  · rw [h,hm]
    simpa [CalibratedPulses.residual,hn] using every_selector n j false hb hu

def X : CMatrix Qubit Qubit := !![0,1;1,0]

theorem resonant {q : ℝ} (hq : 0 < q) :
    contact 0 q = OccupiedContact.fire X := by
  unfold contact SpectralContact.run OccupiedContact.fire
  congr 1
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [time,G,centeredGenerator,X,OccupiedContact.rate] <;> field_simp

theorem resonant_flip {q : ℝ} (hq : 0 < q) :
    contact 0 q = -Complex.I • X := by
  rw [resonant hq]
  have hx : X * X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X,Matrix.mul_apply]
  ext i j
  have hh := OccupiedContact.transfer X (OccupiedContact.ket j)
    (X *ᵥ OccupiedContact.ket j) rfl (by rw [Matrix.mulVec_mulVec,hx,Matrix.one_mulVec])
  simp only [OccupiedContact.ket,Matrix.mulVec_single_one] at hh
  exact congrFun hh i

def target (n j : ℕ) : CMatrix Qubit Qubit := if n=j then -Complex.I • X else 1

theorem uniform (n j : ℕ) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) :
    ‖contact ((n:ℝ)-j) (periods b) - target n j‖ ≤ b := by
  by_cases hn : n=j
  · subst j
    have hq : (0:ℝ) < periods b := by exact_mod_cast (period_budget hb).1
    simpa [target,resonant_flip hq] using hb.le
  · rw [target,if_neg hn]
    exact off n j hn hb hu

#print axioms hermitian
#print axioms square
#print axioms signs
#print axioms free
#print axioms shift
#print axioms signed_shift
#print axioms off
#print axioms resonant
#print axioms resonant_flip
#print axioms uniform
