import SixBirdsBH.Closure.Smoothness.HeldUnits
import SixBirdsBH.Closure.Smoothness.HeldPurification

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.HeldDiary
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 750000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

open scoped ComplexOrder MatrixOrder CStarAlgebra
variable {A D : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
variable (ι : D →⋆ₐ[ℂ] A) (ref : Mat Qubit →⋆ₐ[ℂ] A)
    (M : CStarMatrix Qubit Qubit ℂ →CP D)
open NormalRecordPrices
variable (ω ν : A →ₚ[ℂ] ℂ)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def joint (a b c e : Qubit) := ι (M (op a b)) * ref (unit c e)

def test : A := ∑ a : Qubit, ∑ b : Qubit, (2:ℂ)⁻¹ • joint ι ref M a b a b

def score (ω : A →ₚ[ℂ] ℂ) := (ω (test ι ref M)).re

theorem test_bound (hM : M 1 = 1) : ‖test ι ref M‖ ≤ 8 := by
  have he (a b : Qubit) : ‖(2:ℂ)⁻¹ • joint ι ref M a b a b‖ ≤ 2 := by
    have hu := (NonUnitalStarAlgHom.norm_apply_le ι _).trans (cp_price M hM a b)
    have ht := (norm_mul_le (ι (M (op a b))) (ref (unit a b))).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ref_cost ref a b)).trans hu)
    rw [norm_smul,joint]
    norm_num
    linarith
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (g:=fun _ => (4:ℝ)) (fun a _ => ?_)).trans (by norm_num [Qubit])
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun b _ => he a b)).trans (by norm_num [Qubit]))

/-- Each perturbation acts on the full material and field representation.
The exact slot exchange is in the left-hand reference state. -/
structure Guard (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (d : ℝ) (ν ω : A →ₚ[ℂ] ℂ) where
  a : Fin 4 → ℝ
  Z₁ : A → ℝ
  Z₂ : A → ℝ
  Z₃ : A → ℝ
  shape : Variation H (fun x => (ν x).re) Z₁ (dial (d/8) (a 0) * a 0)
  cell : Variation H Z₁ Z₂ (dial (d/8) (a 1) * a 1)
  route : Variation H Z₂ Z₃ (dial (d/8) (a 2) * a 2)
  idle : Variation H Z₃ (fun x => (ω x).re) (dial (d/8) (a 3) * a 3)

theorem final_error (hM : M 1 = 1) (hd : 0 < d) (v : Guard H d ν ω) :
    score ι ref M ν - score ι ref M ω ≤ 8*d := by
  have h (i : Fin 4) := dial_cost (d:=d/8) (by positivity) (v.a i)
  have he := chain (paid v.shape (h 0)) (chain (paid v.cell (h 1))
    (chain (paid v.route (h 2)) (paid v.idle (h 3))))
  have hb : ‖(8:ℂ)⁻¹ • test ι ref M‖ ≤ 1 := by
    rw [norm_smul]
    norm_num
    linarith [test_bound ι ref M hM]
  specialize he _ hb
  dsimp only at he
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  norm_num [Complex.mul_re,Complex.inv_re,Complex.inv_im] at he
  unfold score
  linarith

#print axioms test_bound
#print axioms final_error
end SixBirdsBH.Closure.Smoothness.HeldDiary
