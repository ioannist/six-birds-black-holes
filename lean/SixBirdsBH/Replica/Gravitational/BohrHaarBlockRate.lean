import SixBirdsBH.Replica.Scrambling.HaarRowMoments
import Mathlib.MeasureTheory.Integral.Prod

/-! Fixed-block calculation for the two tagged emissions of the fully
conditioned source. The outer Haar factors are independent; both emissions
use the very same middle row throughout the calculation. -/
noncomputable section
open Matrix Finset MeasureTheory SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

variable {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
  [DecidableEq U] [DecidableEq V] [DecidableEq W]

local instance blockRateMatMeasurable {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance blockRateMatBorel {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar

def bohrHaarBlockRate (Q : Matrix U V ℂ) (P : Matrix V W ℂ) (i : U) (j : V) (k : W) : ℂ :=
  ∫ v, ∫ u, ∫ w,
    (Complex.normSq ((u.val * Q * v.valᴴ) i j) : ℂ) *
      (Complex.normSq ((v.val * P * w.valᴴ) j k) : ℂ)
      ∂(frameHaar (I := W)) ∂(frameHaar (I := U)) ∂(frameHaar (I := V))

/-- The nested integral is the expectation under the independent
three-cell Haar draws, with one middle draw shared by both factors. -/
theorem bohr_haar_two_emission_product_law (Q : Matrix U V ℂ) (P : Matrix V W ℂ)
    (i : U) (j : V) (k : W) :
    (∫ x, (Complex.normSq ((x.2.1.val * Q * x.1.valᴴ) i j) : ℂ) *
        (Complex.normSq ((x.1.val * P * x.2.2.valᴴ) j k) : ℂ)
      ∂((frameHaar (I := V)).prod ((frameHaar (I := U)).prod (frameHaar (I := W))))) =
      bohrHaarBlockRate Q P i j k := by
  let F (v : Matrix.unitaryGroup V ℂ) (u : Matrix.unitaryGroup U ℂ)
      (w : Matrix.unitaryGroup W ℂ) :=
    (Complex.normSq ((u.val * Q * v.valᴴ) i j) : ℂ) *
      (Complex.normSq ((v.val * P * w.valᴴ) j k) : ℂ)
  let μ := frameHaar (I := V)
  let ν := frameHaar (I := U)
  let ξ := frameHaar (I := W)
  have hcont : Continuous (fun x :
      Matrix.unitaryGroup V ℂ × Matrix.unitaryGroup U ℂ × Matrix.unitaryGroup W ℂ =>
        F x.1 x.2.1 x.2.2) := by
    dsimp [F]
    fun_prop
  have hint : Integrable (fun x => F x.1 x.2.1 x.2.2) (μ.prod (ν.prod ξ)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ v, ∫ y, F v y.1 y.2 ∂(ν.prod ξ) ∂μ := integral_prod _ hint
    _ = ∫ v, ∫ u, ∫ w, F v u w ∂ξ ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [hint.prod_right_ae] with v hv
      exact integral_prod _ hv
    _ = _ := rfl

/-- Exact two-emission block moment with the three, possibly unequal,
cell dimensions. The two middle factors are averaged jointly. -/
theorem bohr_haar_two_emission_block (Q : Matrix U V ℂ) (P : Matrix V W ℂ) (i : U) (j : V) (k : W) :
    bohrHaarBlockRate Q P i j k =
      ((Qᴴ * Q).trace * (P * Pᴴ).trace + ((Qᴴ * Q) * (P * Pᴴ)).trace) /
        ((Fintype.card U : ℂ) * (Fintype.card W : ℂ) * (Fintype.card V : ℂ) *
          (Fintype.card V + 1)) := by
  let A := Qᴴ * Q
  let B := P * Pᴴ
  let nU : ℂ := Fintype.card U
  let nW : ℂ := Fintype.card W
  let nV : ℂ := Fintype.card V
  let f (v : Matrix.unitaryGroup V ℂ) (u : Matrix.unitaryGroup U ℂ) :=
    (Complex.normSq ((u.val * Q * v.valᴴ) i j) : ℂ)
  let g (v : Matrix.unitaryGroup V ℂ) (w : Matrix.unitaryGroup W ℂ) :=
    (Complex.normSq ((v.val * P * w.valᴴ) j k) : ℂ)
  have hleft (v : Matrix.unitaryGroup V ℂ) :
      (∫ u, f v u ∂(frameHaar (I := U))) = (v.val * A * v.valᴴ) j j / nU := by
    simp only [f, Matrix.mul_assoc]
    rw [frameHaar_row_rectangular_rate, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [A, nU, Matrix.mul_assoc]
  have hright (v : Matrix.unitaryGroup V ℂ) :
      (∫ w, g v w ∂(frameHaar (I := W))) = (v.val * B * v.valᴴ) j j / nW := by
    have h (w : Matrix.unitaryGroup W ℂ) : g v w =
        (Complex.normSq ((w.val * (v.val * P)ᴴ) k j) : ℂ) := by
      dsimp only [g]
      rw [← Complex.normSq_conj ((v.val * P * w.valᴴ) j k)]
      congr 2
      change star ((v.val * P * w.valᴴ) j k) = (w.val * (v.val * P)ᴴ) k j
      rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    simp_rw [h]
    rw [frameHaar_row_rectangular_rate, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul]
    simp only [B, nW, Matrix.mul_assoc]
  change (∫ v, ∫ u, ∫ w, f v u * g v w ∂(frameHaar (I := W))
    ∂(frameHaar (I := U)) ∂(frameHaar (I := V))) = _ / (nU * nW * nV * (nV + 1))
  simp_rw [integral_const_mul, hright, integral_mul_const, hleft]
  have hfactor (v : Matrix.unitaryGroup V ℂ) :
      (v.val * A * v.valᴴ) j j / nU * ((v.val * B * v.valᴴ) j j / nW) =
        ((v.val * A * v.valᴴ) j j * (v.val * B * v.valᴴ) j j) / (nU * nW) := by
    rw [div_mul_div_comm]
  simp_rw [hfactor, integral_div, frameHaar_row_quadratic_product]
  rw [div_div]
  congr 1
  dsimp only [nV]
  ring

/-- Subtracting the scalar pair rate at the exact finite block sizes
leaves the trace contraction with its repeated-index term removed. -/
theorem bohr_haar_two_emission_minus_pair (Q : Matrix U V ℂ) (P : Matrix V W ℂ)
    (i : U) (j : V) (k : W) (D : ℕ) (hD : 0 < D)
    (hQ : (Qᴴ * Q).trace = (Fintype.card U : ℂ) * (Fintype.card V : ℂ) / D)
    (hP : (P * Pᴴ).trace = (Fintype.card V : ℂ) * (Fintype.card W : ℂ) / D) :
    bohrHaarBlockRate Q P i j k - 1 / (D : ℂ) ^ 2 =
      (((Qᴴ * Q) * (P * Pᴴ)).trace -
        (Qᴴ * Q).trace * (P * Pᴴ).trace / (Fintype.card V : ℂ)) /
        ((Fintype.card U : ℂ) * (Fintype.card W : ℂ) * (Fintype.card V : ℂ) *
          (Fintype.card V + 1)) := by
  letI : Nonempty U := ⟨i⟩
  letI : Nonempty V := ⟨j⟩
  letI : Nonempty W := ⟨k⟩
  have hu : (Fintype.card U : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := U)).ne'
  have hv : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := V)).ne'
  have hw : (Fintype.card W : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := W)).ne'
  have hv₁ : (Fintype.card V : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card V)
  have hD₀ : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [bohr_haar_two_emission_block, hQ, hP]
  field_simp [hu, hv, hw, hv₁, hD₀]
  ring

/-- The source weights can be averaged after the pair subtraction,
without replacing any individual spectral or frequency weight. -/
theorem bohr_haar_two_emission_weighted_pair (Q : Matrix U V ℂ) (P : Matrix V W ℂ)
    (D : ℕ) (hD : 0 < D)
    (hQ : (Qᴴ * Q).trace = (Fintype.card U : ℂ) * (Fintype.card V : ℂ) / D)
    (hP : (P * Pᴴ).trace = (Fintype.card V : ℂ) * (Fintype.card W : ℂ) / D)
    (weight : U → V → W → ℂ) :
    (∑ i, ∑ j, ∑ k, weight i j k * (bohrHaarBlockRate Q P i j k - 1 / (D : ℂ) ^ 2)) =
      ((∑ i, ∑ j, ∑ k, weight i j k) /
        ((Fintype.card U : ℂ) * (Fintype.card V : ℂ) * (Fintype.card W : ℂ))) *
        (((Qᴴ * Q) * (P * Pᴴ)).trace -
          (Fintype.card U : ℂ) * (Fintype.card V : ℂ) * (Fintype.card W : ℂ) / (D : ℂ) ^ 2) /
        ((Fintype.card V : ℂ) + 1) := by
  simp_rw [fun i j k => bohr_haar_two_emission_minus_pair Q P i j k D hD hQ hP,
    ← Finset.sum_mul, hQ, hP]
  let nV : ℂ := Fintype.card V
  by_cases hv : nV = 0
  · simp [nV] at hv
    haveI : IsEmpty V := Fintype.card_eq_zero_iff.mp hv
    simp
  · have hD₀ : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    have hm : (Fintype.card U : ℂ) * nV / D * (nV * (Fintype.card W : ℂ) / D) / nV =
        (Fintype.card U : ℂ) * nV * (Fintype.card W : ℂ) / (D : ℂ) ^ 2 := by
      field_simp [hv, hD₀]
    rw [hm]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev, nV]
    ring

#print axioms bohr_haar_two_emission_product_law
#print axioms bohr_haar_two_emission_block
#print axioms bohr_haar_two_emission_minus_pair
#print axioms bohr_haar_two_emission_weighted_pair

end SixBirdsBH.Replica.Gravitational
