import SixBirdsBH.Limits.NativeEscapeGeometry
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz

/-! The exact BB affine chart and the following projective chart use the
same real and imaginary coordinates as the native quartic. -/

noncomputable section
namespace SixBirdsBH.Limits.NativeEscapeRealification
open NativeCutPolynomials NativeEscapeGeometry MvPolynomial
open scoped Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def block {K : Type*} [Neg K] (x y : Matrix ι ι K) : Matrix (ι ⊕ ι) (ι ⊕ ι) K :=
  Matrix.fromBlocks x (-y) y x

def realify (U : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  block (U.map Complex.re) (U.map Complex.im)

def recover {K : Type*} (M : Matrix (ι ⊕ ι) (ι ⊕ ι) K) : Variables ι → K :=
  fun v => if v.2.2 then M (.inr v.1) (.inl v.2.1) else M (.inl v.1) (.inl v.2.1)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem recover_realify (U : Matrix ι ι ℂ) : recover (realify U) = coordinates U := by
  ext ⟨i,j,b⟩
  cases b <;> rfl

theorem realify_injective : Function.Injective (realify (ι := ι)) := by
  intro U V h
  have hxy := congrArg recover h
  simp only [recover_realify] at hxy
  ext i j
  apply Complex.ext
  · exact congrFun hxy (i,j,false)
  · exact congrFun hxy (i,j,true)

omit [DecidableEq ι] in
@[simp] theorem realify_mul (U V : Matrix ι ι ℂ) : realify (U * V) = realify U * realify V := by
  rw [realify,realify,realify,block,block,block,Matrix.fromBlocks_multiply]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.fromBlocks,Matrix.mul_apply,Complex.mul_re,Complex.mul_im,
      Complex.re_sum,Complex.im_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib] <;> ring

omit [DecidableEq ι] in
theorem block_mul {K : Type*} [CommRing K] (x y u v : Matrix ι ι K) :
    block x y * block u v = block (x*u-y*v) (x*v+y*u) := by
  rw [block,block,Matrix.fromBlocks_multiply,block]
  simp [sub_eq_add_neg,add_comm]

private def change : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks 1 1 ((-Complex.I) • (1 : Matrix ι ι ℂ)) (Complex.I • (1 : Matrix ι ι ℂ))

private def undo : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks ((1/2 : ℂ) • (1 : Matrix ι ι ℂ)) ((Complex.I/2) • (1 : Matrix ι ι ℂ))
    ((1/2 : ℂ) • (1 : Matrix ι ι ℂ)) ((-Complex.I/2) • (1 : Matrix ι ι ℂ))

private theorem det_change_ne_zero : (change (ι := ι)).det ≠ 0 := by
  have h : change (ι := ι) * undo = 1 := by
    rw [change,undo,Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,smul_smul,← add_smul]
    have h₁ : Complex.I/2 + -Complex.I/2 = 0 := by ring
    have h₂ : -(Complex.I/2*Complex.I) + -Complex.I/2*Complex.I = 1 := by
      calc _ = -(Complex.I*Complex.I) := by ring
           _ = _ := by rw [Complex.I_mul_I, neg_neg]
    norm_num [Complex.I_mul_I,h₁,h₂,Matrix.fromBlocks_one]
  intro hn
  have H := congrArg Matrix.det h
  simp [Matrix.det_mul, hn] at H

/-- Determinant of the complexified realification, in the two linear blocks
`x + iy` and `x - iy`. -/
theorem det_block (x y : Matrix ι ι ℂ) : (block x y).det =
    (x + Complex.I • y).det * (x - Complex.I • y).det := by
  let D := Matrix.fromBlocks (x + Complex.I • y) 0 0 (x - Complex.I • y)
  have h : block x y * change = change * D := by
    dsimp only [D]
    rw [block,change,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
    simp [smul_add,smul_smul,Complex.I_mul_I,
      add_comm, sub_eq_add_neg]
  have hD : D.det = (x + Complex.I • y).det * (x - Complex.I • y).det :=
    Matrix.det_fromBlocks_zero₂₁ _ _ _
  have hp := congrArg Matrix.det h
  simp only [Matrix.det_mul, hD] at hp
  exact mul_right_cancel₀ det_change_ne_zero (hp.trans (mul_comm _ _))

theorem det_block_of_group_equations {z : Variables ι → ℂ}
    (hg : (∀ i j, eval z (gramEquation i j) = 0) ∧ eval z detEquation = 0) :
    (block (fun i j => z (i,j,false)) (fun i j => z (i,j,true))).det = 1 := by
  let X : Matrix ι ι ℂ := fun i j => eval z (entry Complex.I i j)
  let Y : Matrix ι ι ℂ := fun i j => eval z (entry (-Complex.I) i j)
  have hXY : Y.transpose * X = 1 := by
    ext i j
    simpa [gramEquation,Matrix.mul_apply,sub_eq_zero,X,Y] using hg.1 i j
  have hX : X.det = 1 := by simpa [detEquation,RingHom.map_det,sub_eq_zero,X] using hg.2
  have hY : Y.det = 1 := by
    simpa [Matrix.det_mul,Matrix.det_transpose,hX] using congrArg Matrix.det hXY
  rw [det_block]
  have hxp : ((fun i j => z (i,j,false)) : Matrix ι ι ℂ) + Complex.I • (fun i j => z (i,j,true)) = X := by
    ext i j
    simp [X,entry]
  have hyp : ((fun i j => z (i,j,false)) : Matrix ι ι ℂ) - Complex.I • (fun i j => z (i,j,true)) = Y := by
    ext i j
    simp [Y,entry,sub_eq_add_neg]
  rw [hxp,hyp,hX,hY,mul_one]

theorem det_realify (U : Matrix.specialUnitaryGroup ι ℂ) : (realify U.val).det = 1 := by
  have H := det_block_of_group_equations (real_group_equations U)
  apply Complex.ofReal_injective
  change Complex.ofRealHom ((realify U.val).det) = Complex.ofRealHom 1
  rw [map_one, RingHom.map_det]
  change ((realify U.val).map Complex.ofRealHom).det = 1
  have hm : (realify U.val).map Complex.ofRealHom =
      block (fun i j => point U.val (i,j,false)) (fun i j => point U.val (i,j,true)) := by
    ext i j
    cases i <;> cases j <;> simp [realify,block,point,coordinates,Matrix.fromBlocks]
  rw [hm]
  exact H

/-- Becker–Breuillard §3 adds the inverse determinant as a last diagonal
entry. On the group, that entry is the constant `1`. -/
def bbAffine {K : Type*} [Zero K] [One K] (M : Matrix (ι ⊕ ι) (ι ⊕ ι) K) :
    Matrix ((ι ⊕ ι) ⊕ Unit) ((ι ⊕ ι) ⊕ Unit) K :=
  Matrix.fromBlocks M 0 0 1

theorem bbAffine_uses_inv_det {z : Variables ι → ℂ}
    (hg : (∀ i j, eval z (gramEquation i j) = 0) ∧ eval z detEquation = 0) :
    bbAffine (block (fun i j => z (i,j,false)) (fun i j => z (i,j,true))) =
      Matrix.fromBlocks (block (fun i j => z (i,j,false)) (fun i j => z (i,j,true))) 0 0
        (((block (fun i j => z (i,j,false)) (fun i j => z (i,j,true))).det)⁻¹ • (1 : Matrix Unit Unit ℂ)) := by
  simp [bbAffine,det_block_of_group_equations hg]

/-- The dimension of a nonempty complex affine algebraic set, expressed
by its reduced coordinate ring. The empty set is assigned zero here. -/
def affineDimension (V : Set (Variables ι → ℂ)) : ℕ :=
  ((ringKrullDim ((NativeEscapeGeometry.Poly ι) ⧸ vanishingIdeal ℂ V)).unbotD 0).toNat

omit [DecidableEq ι] in
theorem affineDimension_cap (V : Set (Variables ι → ℂ)) : affineDimension V ≤ 2*(Fintype.card ι)^2 := by
  have hV := ringKrullDim_quotient_le (vanishingIdeal ℂ V)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add,
    Nat.card_eq_fintype_card] at hV
  have h := (WithBot.unbotD_le_iff (fun _ => bot_le)).mpr hV
  have hcap := ENat.toNat_le_toNat h (ENat.coe_ne_top _)
  simpa [affineDimension,Fintype.card_prod,pow_two, Nat.mul_assoc,Nat.mul_comm, Nat.mul_left_comm] using hcap

theorem small_degree_complexity {D d e : ℕ} (hD : 2 ≤ D) (hd : d ≤ 2*D^2)
    (he : e ≤ 4*D*2^(D^2)) :
    Real.sqrt (1 + (d : ℝ)) * (e : ℝ) ≤ 4*(D : ℝ)^(2*D^2+1) := by
  have hD' : (2:ℝ) ≤ (D:ℝ) := by exact_mod_cast hD
  have hd' : (d:ℝ) ≤ 2*(D:ℝ)^2 := by exact_mod_cast hd
  have he' : (e:ℝ) ≤ 4*(D:ℝ)*2^(D^2) := by exact_mod_cast he
  have hs : Real.sqrt (1 + (d:ℝ)) ≤ 2*(D:ℝ) := by
    rw [← Real.sqrt_sq (show 0 ≤ 2*(D:ℝ) by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hDs : 2 ≤ D^2 := by nlinarith
  have hpow : 2*2^(D^2) ≤ (D:ℝ)^(2*D^2-1) := by
    calc
      _ = (2:ℝ)^(D^2+1) := by rw [pow_succ (2:ℝ) (D^2), mul_comm]
      _ ≤ (2:ℝ)^(2*D^2-1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (D:ℝ)^(2*D^2-1) := pow_le_pow_left₀ (by norm_num) hD' _
  calc
    _ ≤ 2*(D:ℝ)*(4*(D:ℝ)*2^(D^2)) := mul_le_mul hs he' (by positivity) (by positivity)
    _ = 4*(D:ℝ)^2*(2*2^(D^2)) := by ring
    _ ≤ 4*(D:ℝ)^2*(D:ℝ)^(2*D^2-1) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 4*(D:ℝ)^(2*D^2+1) := by rw [mul_assoc, ← pow_add, show 2+(2*D^2-1)=2*D^2+1 by omega]

#print axioms realify_mul
#print axioms realify_injective
#print axioms det_realify
#print axioms bbAffine_uses_inv_det
#print axioms affineDimension_cap
#print axioms small_degree_complexity

end SixBirdsBH.Limits.NativeEscapeRealification
