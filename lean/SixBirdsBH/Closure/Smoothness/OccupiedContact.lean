import SixBirdsBH.Closure.Smoothness.DualRailEndpoint
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Exact area π/2 for disjoint two-state contacts. The propagator is
the analytic matrix exponential. The inactive part is the identity. -/
noncomputable section
open scoped Matrix Matrix.Norms.Operator Real
open Matrix
namespace SixBirdsBH.Closure.Smoothness.OccupiedContact
open SixBirdsQGGR SixBirdsBH.Evaporation
set_option maxHeartbeats 900000
variable {J : Type} [Fintype J] [DecidableEq J]

theorem eigen (A : Matrix J J ℂ) (v : J → ℂ) (z : ℂ) (h : A *ᵥ v = z • v) :
    NormedSpace.exp A *ᵥ v = Complex.exp z • v := by
  have hh (n : ℕ) : (A ^ n) *ᵥ v = z ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,h,smul_smul,pow_succ]
  let g : Matrix J J ℂ →+ J → ℂ := Matrix.mulVec.addMonoidHomLeft v
  have hg : Continuous g := continuous_id.matrix_mulVec continuous_const
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) A).map g hg
  rw [Complex.exp_eq_exp_ℂ]
  apply hs.unique
  have ht := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) z).smul_const v
  change HasSum (fun n : ℕ => (((n.factorial:ℂ)⁻¹) • (A^n)) *ᵥ v) _
  simpa only [Matrix.smul_mulVec,hh,smul_smul,smul_eq_mul] using ht

def rate : ℂ := -(π:ℂ) / 2 * Complex.I
def fire (A : Matrix J J ℂ) := NormedSpace.exp (rate • A)

theorem inactive (A : Matrix J J ℂ) (v : J → ℂ) (h : A *ᵥ v = 0) : fire A *ᵥ v = v := by
  have hh := eigen (rate • A) v 0 (by rw [Matrix.smul_mulVec,h,smul_zero,zero_smul])
  simpa [fire] using hh

theorem transfer (A : Matrix J J ℂ) (v w : J → ℂ)
    (h : A *ᵥ v = w) (k : A *ᵥ w = v) :
    fire A *ᵥ v = -Complex.I • w := by
  have hp := eigen (rate • A) (v+w) rate (by rw [smul_mulVec,mulVec_add,h,k,add_comm])
  have hm := eigen (rate • A) (v-w) (-rate) (by
    rw [smul_mulVec,mulVec_sub,h,k,neg_smul,← smul_neg,neg_sub])
  have h1 : Complex.exp rate = -Complex.I := Complex.exp_neg_pi_div_two_mul_I
  have h2 : Complex.exp (-rate) = Complex.I := by
    rw [show -rate = (π:ℂ) / 2 * Complex.I by unfold rate; ring,Complex.exp_pi_div_two_mul_I]
  rw [mulVec_add,h1] at hp
  rw [mulVec_sub,h2] at hm
  funext i
  have a := congrFun hp i
  have b := congrFun hm i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at a b
  simp only [fire,Pi.smul_apply,smul_eq_mul]
  linear_combination a / 2 + b / 2

def ket (i : J) : J → ℂ := Pi.single i 1

def generator (l r : Qubit → J) : Matrix J J ℂ := fun i j =>
  if ∃ b, (i=l b ∧ j=r b) ∨ (i=r b ∧ j=l b) then 1 else 0

variable (l r : Qubit → J)
    (hl : Function.Injective l) (hr : Function.Injective r) (hd : ∀ i j, l i ≠ r j)

omit [Fintype J] in
theorem hermitian : (generator l r)ᴴ = generator l r := by
  ext i j
  simp [generator,Matrix.conjTranspose_apply,and_comm,or_comm]

include hl hr hd in
theorem active (x : Qubit) :
    fire (generator l r) *ᵥ ket (l x) = -Complex.I • ket (r x) := by
  have hd' (i j) : r i ≠ l j := (hd j i).symm
  apply transfer
  · rw [ket,Matrix.mulVec_single_one]
    funext j
    simp [generator,ket,Pi.single_apply,hd,hl.eq_iff]
  · rw [ket,Matrix.mulVec_single_one]
    funext j
    simp [generator,ket,Pi.single_apply,hd',hr.eq_iff]

theorem outside (x : J) (h : ∀ b, x ≠ l b) (k : ∀ b, x ≠ r b) :
    fire (generator l r) *ᵥ ket x = ket x := by
  apply inactive
  rw [ket,Matrix.mulVec_single_one]
  funext i
  simp [generator,h,k]

#print axioms eigen
#print axioms inactive
#print axioms transfer
#print axioms hermitian
#print axioms active
#print axioms outside
