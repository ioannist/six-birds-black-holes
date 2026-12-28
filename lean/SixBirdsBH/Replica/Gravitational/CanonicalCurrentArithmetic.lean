import SixBirdsBH.Replica.Gravitational.CanonicalCurrentPolynomial
import SixBirdsBH.Replica.Gravitational.CanonicalFiniteScores

/-!
# Certified Rational & `ℚ(i, √2)` Arithmetic for Exact Current-Bin Scoring (A3.2 Module 3)

Certifies every arithmetic primitive implemented in `scripts/check_canonical_current_bins.py`:
exact `ℚ(√2)`/`ℚ(i, √2)` rings with exact sign test `QSqrt2.nonnegBool` and closure of
native `H/S/T/CX` words + decoded currents + polynomials; two-chart stereographic phase grid
within `1/M`; operator-norm threshold `‖X‖ ≤ b ↔ (b²I - XᴴX).PosSemidef` and Hermitian
charpoly PSD equivalence (`normAtMostQ_iff`); uniformly bounded doubling + bisection
`upperNormQ` (`≤ 2` doublings for `‖X‖ ≤ 4`); and `roundedScoreQ_spec` matching `firstScore`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.CanonicalCurrent

open Matrix SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Replica.Gravitational.CanonicalFiniteScores
open scoped Matrix MatrixOrder ComplexOrder Kronecker BigOperators Matrix.Norms.L2Operator

set_option maxHeartbeats 1200000

/-! ### Section 1: Exact `ℚ(√2)` and `ℚ(i, √2)` Rings and Sign Decision -/

/-- Exact element `u + v √2 ∈ ℚ(√2)`. -/
@[ext]
structure QSqrt2 where
  u : ℚ
  v : ℚ
  deriving DecidableEq

namespace QSqrt2

def ofRat (q : ℚ) : QSqrt2 := ⟨q, 0⟩
def sqrt2 : QSqrt2 := ⟨0, 1⟩
def invSqrt2 : QSqrt2 := ⟨0, 1 / 2⟩

def toReal (x : QSqrt2) : ℝ := (x.u : ℝ) + (x.v : ℝ) * Real.sqrt 2

instance : Zero QSqrt2 := ⟨⟨0, 0⟩⟩
instance : One QSqrt2 := ⟨⟨1, 0⟩⟩
instance : Add QSqrt2 := ⟨fun a b => ⟨a.u + b.u, a.v + b.v⟩⟩
instance : Neg QSqrt2 := ⟨fun a => ⟨-a.u, -a.v⟩⟩
instance : Sub QSqrt2 := ⟨fun a b => ⟨a.u - b.u, a.v - b.v⟩⟩
instance : Mul QSqrt2 := ⟨fun a b => ⟨a.u * b.u + 2 * a.v * b.v, a.u * b.v + a.v * b.u⟩⟩

@[simp] lemma zero_u : (0 : QSqrt2).u = 0 := rfl
@[simp] lemma zero_v : (0 : QSqrt2).v = 0 := rfl
@[simp] lemma one_u : (1 : QSqrt2).u = 1 := rfl
@[simp] lemma one_v : (1 : QSqrt2).v = 0 := rfl
@[simp] lemma add_u (a b : QSqrt2) : (a + b).u = a.u + b.u := rfl
@[simp] lemma add_v (a b : QSqrt2) : (a + b).v = a.v + b.v := rfl
@[simp] lemma neg_u (a : QSqrt2) : (-a).u = -a.u := rfl
@[simp] lemma neg_v (a : QSqrt2) : (-a).v = -a.v := rfl
@[simp] lemma sub_u (a b : QSqrt2) : (a - b).u = a.u - b.u := rfl
@[simp] lemma sub_v (a b : QSqrt2) : (a - b).v = a.v - b.v := rfl
@[simp] lemma mul_u (a b : QSqrt2) : (a * b).u = a.u * b.u + 2 * a.v * b.v := rfl
@[simp] lemma mul_v (a b : QSqrt2) : (a * b).v = a.u * b.v + a.v * b.u := rfl

instance : CommRing QSqrt2 where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  mul_comm _ _ := by ext <;> simp <;> ring

/-- Ring homomorphism `ℚ(√2) →+* ℝ`. -/
def toRealHom : QSqrt2 →+* ℝ where
  toFun := toReal
  map_one' := by simp [toReal]
  map_mul' a b := by
    simp only [toReal, mul_u, mul_v]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    push_cast; linear_combination -(a.v : ℝ) * (b.v : ℝ) * hsq
  map_zero' := by simp [toReal]
  map_add' a b := by simp only [toReal, add_u, add_v]; push_cast; ring

@[simp] lemma toRealHom_apply (x : QSqrt2) : toRealHom x = x.toReal := rfl
@[simp] lemma toReal_ofRat (q : ℚ) : (ofRat q).toReal = (q : ℝ) := by simp [ofRat, toReal]
@[simp] lemma toReal_invSqrt2 : invSqrt2.toReal = (Real.sqrt 2)⁻¹ := by
  simp only [invSqrt2, toReal, Rat.cast_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, zero_add]
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hpos.ne']; linarith

/-- Exact sign test on `ℚ(√2)`, matching `nonnegative_real_quadratic` in
`scripts/check_canonical_current_bins.py`. -/
def nonnegBool (x : QSqrt2) : Bool :=
  if x.v == 0 then decide (0 ≤ x.u)
  else if decide (0 ≤ x.u) && decide (0 ≤ x.v) then true
  else if decide (x.u ≤ 0) && decide (x.v ≤ 0) then false
  else if decide (x.v < 0) then decide (2 * x.v ^ 2 ≤ x.u ^ 2)
  else decide (x.u ^ 2 ≤ 2 * x.v ^ 2)

/-- Exact soundness and completeness of `QSqrt2.nonnegBool`. -/
theorem nonnegBool_iff (x : QSqrt2) : x.nonnegBool = true ↔ 0 ≤ x.toReal := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  unfold nonnegBool toReal
  by_cases hv0 : x.v = 0
  · simp [hv0]
  · simp only [beq_iff_eq, hv0, ↓reduceIte]
    by_cases hu0 : 0 ≤ x.u
    · by_cases hv_ge : 0 ≤ x.v
      · simp only [hu0, hv_ge, decide_true, Bool.and_self, ↓reduceIte, true_iff]
        have huR : (0 : ℝ) ≤ x.u := by exact_mod_cast hu0
        have hvR : (0 : ℝ) ≤ x.v := by exact_mod_cast hv_ge
        nlinarith
      · have hv_lt : x.v < 0 := lt_of_not_ge hv_ge
        have hvR : (x.v : ℝ) < 0 := by exact_mod_cast hv_lt
        by_cases hu_eq : x.u = 0
        · simp [hu_eq, hv_lt.le, hv_ge]
        · have hu_pos : 0 < x.u := lt_of_le_of_ne hu0 (Ne.symm hu_eq)
          have huR_pos : (0 : ℝ) < x.u := by exact_mod_cast hu_pos
          have ha_pos : 0 < (-(x.v : ℝ)) * Real.sqrt 2 := by nlinarith
          simp only [hu0, hv_ge, not_le.mpr hu_pos, hv_lt, decide_true, decide_false,
            Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · have hR : ((2 * x.v ^ 2 : ℚ) : ℝ) ≤ ((x.u ^ 2 : ℚ) : ℝ) := Rat.cast_le.mpr h
            push_cast at hR; nlinarith [hsq]
          · exact Rat.cast_le.mp (show ((2 * x.v ^ 2 : ℚ) : ℝ) ≤ ((x.u ^ 2 : ℚ) : ℝ) by
              push_cast; nlinarith [hsq])
    · have hu_lt : x.u < 0 := lt_of_not_ge hu0
      have huR : (x.u : ℝ) < 0 := by exact_mod_cast hu_lt
      by_cases hv_le : x.v ≤ 0
      · simp [hu0, hu_lt.le, hv_le]; have hvR : (x.v : ℝ) ≤ 0 := Rat.cast_nonpos.mpr hv_le; nlinarith
      · have hv_pos : 0 < x.v := lt_of_not_ge hv_le
        have hvR : (0 : ℝ) < x.v := by exact_mod_cast hv_pos
        have hb_pos : 0 < (x.v : ℝ) * Real.sqrt 2 := by nlinarith
        simp only [hu0, hv_le, not_lt.mpr hv_pos.le, decide_false,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have hR : ((x.u ^ 2 : ℚ) : ℝ) ≤ ((2 * x.v ^ 2 : ℚ) : ℝ) := Rat.cast_le.mpr h
          push_cast at hR; nlinarith [hsq]
        · exact Rat.cast_le.mp (show ((x.u ^ 2 : ℚ) : ℝ) ≤ ((2 * x.v ^ 2 : ℚ) : ℝ) by
            push_cast; nlinarith [hsq])

end QSqrt2

/-- Exact element `re + i * im ∈ ℚ(i, √2)`. -/
@[ext]
structure QISqrt2 where
  re : QSqrt2
  im : QSqrt2
  deriving DecidableEq

namespace QISqrt2

def ofReal (x : QSqrt2) : QISqrt2 := ⟨x, 0⟩
def ofRat (q : ℚ) : QISqrt2 := ⟨QSqrt2.ofRat q, 0⟩
def ofRatComplex (a b : ℚ) : QISqrt2 := ⟨QSqrt2.ofRat a, QSqrt2.ofRat b⟩
def I : QISqrt2 := ⟨0, 1⟩
def invSqrt2 : QISqrt2 := ⟨QSqrt2.invSqrt2, 0⟩
def conj (z : QISqrt2) : QISqrt2 := ⟨z.re, -z.im⟩

def toComplex (z : QISqrt2) : ℂ :=
  (z.re.toReal : ℂ) + (z.im.toReal : ℂ) * Complex.I

instance : Zero QISqrt2 := ⟨⟨0, 0⟩⟩
instance : One QISqrt2 := ⟨⟨1, 0⟩⟩
instance : Add QISqrt2 := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg QISqrt2 := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub QISqrt2 := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul QISqrt2 := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : Star QISqrt2 := ⟨conj⟩

@[simp] lemma zero_re : (0 : QISqrt2).re = 0 := rfl
@[simp] lemma zero_im : (0 : QISqrt2).im = 0 := rfl
@[simp] lemma one_re : (1 : QISqrt2).re = 1 := rfl
@[simp] lemma one_im : (1 : QISqrt2).im = 0 := rfl
@[simp] lemma add_re (a b : QISqrt2) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_im (a b : QISqrt2) : (a + b).im = a.im + b.im := rfl
@[simp] lemma neg_re (a : QISqrt2) : (-a).re = -a.re := rfl
@[simp] lemma neg_im (a : QISqrt2) : (-a).im = -a.im := rfl
@[simp] lemma sub_re (a b : QISqrt2) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_im (a b : QISqrt2) : (a - b).im = a.im - b.im := rfl
@[simp] lemma mul_re (a b : QISqrt2) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] lemma mul_im (a b : QISqrt2) : (a * b).im = a.re * b.im + a.im * b.re := rfl

instance : CommRing QISqrt2 where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  mul_comm a b := by ext <;> simp <;> ring

/-- Ring homomorphism `ℚ(i, √2) →+* ℂ`. -/
def toComplexHom : QISqrt2 →+* ℂ where
  toFun := toComplex
  map_one' := by simp [toComplex, QSqrt2.toReal]
  map_mul' a b := by
    simp only [toComplex, mul_re, mul_im, ← QSqrt2.toRealHom_apply, map_sub, map_add, map_mul]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  map_zero' := by simp [toComplex, QSqrt2.toReal]
  map_add' a b := by
    simp only [toComplex, add_re, add_im, ← QSqrt2.toRealHom_apply, map_add]
    push_cast; ring

@[simp] lemma toComplexHom_apply (z : QISqrt2) : toComplexHom z = z.toComplex := rfl
@[simp] lemma toComplex_re (z : QISqrt2) : z.toComplex.re = z.re.toReal := by simp [toComplex]
@[simp] lemma toComplex_im (z : QISqrt2) : z.toComplex.im = z.im.toReal := by simp [toComplex]
@[simp] lemma toComplex_ofRat (q : ℚ) : (ofRat q).toComplex = (q : ℂ) := by
  change ((QSqrt2.ofRat q).toReal : ℂ) + ((0 : QSqrt2).toReal : ℂ) * Complex.I = (q : ℂ)
  rw [QSqrt2.toReal_ofRat]; simp [QSqrt2.toReal]
@[simp] lemma toComplex_ofRatComplex (a b : ℚ) :
    (ofRatComplex a b).toComplex = (a : ℂ) + (b : ℂ) * Complex.I := by
  simp [ofRatComplex, toComplex, QSqrt2.toReal_ofRat]
@[simp] lemma toComplex_I : I.toComplex = Complex.I := by
  change ((0 : QSqrt2).toReal : ℂ) + ((1 : QSqrt2).toReal : ℂ) * Complex.I = Complex.I
  simp [QSqrt2.toReal]
@[simp] lemma toComplex_invSqrt2 : invSqrt2.toComplex = hadamardCoefficient := by
  change (QSqrt2.invSqrt2.toReal : ℂ) + ((0 : QSqrt2).toReal : ℂ) * Complex.I = hadamardCoefficient
  rw [QSqrt2.toReal_invSqrt2]; simp [hadamardCoefficient, QSqrt2.toReal]
@[simp] lemma toComplex_conj (z : QISqrt2) : (star z).toComplex = star z.toComplex := by
  change (conj z).toComplex = star z.toComplex
  apply Complex.ext <;> simp [conj, toComplex, ← QSqrt2.toRealHom_apply]

lemma map_conjTranspose {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J QISqrt2) :
    Mᴴ.map toComplexHom = (M.map toComplexHom)ᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
lemma map_mul_hom {I J K : Type*} [Fintype J] (A : Matrix I J QISqrt2) (B : Matrix J K QISqrt2) :
    (A * B).map toComplexHom = A.map toComplexHom * B.map toComplexHom := by ext i k; simp [Matrix.mul_apply, map_sum, map_mul]
lemma map_add_hom {I J : Type*} (A B : Matrix I J QISqrt2) :
    (A + B).map toComplexHom = A.map toComplexHom + B.map toComplexHom := by ext i j; simp [map_add]
lemma map_sub_hom {I J : Type*} (A B : Matrix I J QISqrt2) :
    (A - B).map toComplexHom = A.map toComplexHom - B.map toComplexHom := by ext i j; simp [map_sub]
lemma map_neg_hom {I J : Type*} (A : Matrix I J QISqrt2) :
    (-A).map toComplexHom = -(A.map toComplexHom) := by ext i j; simp [map_neg]
lemma map_one_hom {I : Type*} [DecidableEq I] :
    (1 : Matrix I I QISqrt2).map toComplexHom = (1 : CMatrix I I) := by
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply, map_one, map_zero]
lemma map_smul_hom {I J : Type*} (c : QISqrt2) (A : Matrix I J QISqrt2) :
    (c • A).map toComplexHom = c.toComplex • A.map toComplexHom := by ext i j; simp [smul_eq_mul, map_mul]
lemma map_pow_hom {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I QISqrt2) :
    ∀ n : ℕ, (A ^ n).map toComplexHom = (A.map toComplexHom) ^ n
  | 0 => map_one_hom
  | n + 1 => by rw [pow_succ, pow_succ, map_mul_hom, map_pow_hom A n]

end QISqrt2

section NativeAndCurrentQ

def oneGateMatrixQ : OneGate → Matrix Qubit Qubit QISqrt2
  | .h => !![QISqrt2.invSqrt2, QISqrt2.invSqrt2; QISqrt2.invSqrt2, -QISqrt2.invSqrt2]
  | .s => !![1, 0; 0, QISqrt2.I]
  | .sdg => !![1, 0; 0, -QISqrt2.I]
  | .x => !![0, 1; 1, 0]
  | .z => !![1, 0; 0, -1]
  | .t => !![1, 0; 0, QISqrt2.invSqrt2 * (1 + QISqrt2.I)]
  | .tdg => !![1, 0; 0, QISqrt2.invSqrt2 * (1 - QISqrt2.I)]

lemma oneGateMatrixQ_map (g : OneGate) :
    (oneGateMatrixQ g).map QISqrt2.toComplexHom = g.matrix := by
  cases g <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [oneGateMatrixQ, OneGate.matrix, SingleClifford.matrix, xMatrix, zMatrix, tMatrix,
      Matrix.conjTranspose_apply, hadamardCoefficient_star, map_mul, map_add,
      map_neg, map_one, map_zero, sub_eq_add_neg]

def cxMatrixQ : Matrix (Qubit × Qubit) (Qubit × Qubit) QISqrt2 :=
  Matrix.of fun i j =>
    if i.1 = j.1 ∧ i.2 = (if j.1 = 0 then j.2 else if j.2 = 0 then 1 else 0) then 1 else 0

lemma cxMatrixQ_map : cxMatrixQ.map QISqrt2.toComplexHom = cxMatrix := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cxMatrixQ, cxMatrix, map_one, map_zero]

def placedGateMatrixQ {W : Type*} [Fintype W] [DecidableEq W] :
    PlacedGate W → Matrix (Basis W) (Basis W) QISqrt2
  | .single g q =>
      Matrix.reindex (wireBasisEquiv (singleSplit q)) (wireBasisEquiv (singleSplit q))
        (Matrix.reindex (sumBasisEquiv Unit {w // w ≠ q}).symm (sumBasisEquiv Unit {w // w ≠ q}).symm
          ((Matrix.reindex unitBasisEquiv.symm unitBasisEquiv.symm (oneGateMatrixQ g)) ⊗ₖ
            (1 : Matrix (Basis {w // w ≠ q}) (Basis {w // w ≠ q}) QISqrt2)))
  | .cx p =>
      Matrix.reindex (wireBasisEquiv (pairSplit p.val.1 p.val.2 p.property))
        (wireBasisEquiv (pairSplit p.val.1 p.val.2 p.property))
        (Matrix.reindex (sumBasisEquiv Bool {w // w ≠ p.val.1 ∧ w ≠ p.val.2}).symm
          (sumBasisEquiv Bool {w // w ≠ p.val.1 ∧ w ≠ p.val.2}).symm
          ((Matrix.reindex twoBasisEquiv.symm twoBasisEquiv.symm cxMatrixQ) ⊗ₖ
            (1 : Matrix (Basis {w // w ≠ p.val.1 ∧ w ≠ p.val.2})
              (Basis {w // w ≠ p.val.1 ∧ w ≠ p.val.2}) QISqrt2)))

lemma placedGateMatrixQ_map {W : Type*} [Fintype W] [DecidableEq W] (g : PlacedGate W) :
    (placedGateMatrixQ g).map QISqrt2.toComplexHom = g.matrix := by
  cases g with
  | single g q =>
      ext i j
      simp only [placedGateMatrixQ, PlacedGate.matrix, embedSingle, relocate, tensorOnSum,
        Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Equiv.symm_symm, map_mul]
      have h1 := congrFun (congrFun (oneGateMatrixQ_map g)
        (unitBasisEquiv ((sumBasisEquiv Unit {w // w ≠ q}) ((wireBasisEquiv (singleSplit q)).symm i)).1))
        (unitBasisEquiv ((sumBasisEquiv Unit {w // w ≠ q}) ((wireBasisEquiv (singleSplit q)).symm j)).1)
      simp only [Matrix.map_apply] at h1
      rw [h1]
      congr 1
      rw [Matrix.one_apply, Matrix.one_apply]
      by_cases h : ((sumBasisEquiv Unit {w // w ≠ q}) ((wireBasisEquiv (singleSplit q)).symm i)).2 =
          ((sumBasisEquiv Unit {w // w ≠ q}) ((wireBasisEquiv (singleSplit q)).symm j)).2 <;>
        simp [h, map_one, map_zero]
  | cx p =>
      ext i j
      simp only [placedGateMatrixQ, PlacedGate.matrix, CliffordGate.matrix, cxWireMatrix,
        relocate, tensorOnSum, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Equiv.symm_symm, map_mul]
      have h1 := congrFun (congrFun cxMatrixQ_map
        (twoBasisEquiv ((sumBasisEquiv Bool {w // w ≠ p.val.1 ∧ w ≠ p.val.2})
          ((wireBasisEquiv (pairSplit p.val.1 p.val.2 p.property)).symm i)).1))
        (twoBasisEquiv ((sumBasisEquiv Bool {w // w ≠ p.val.1 ∧ w ≠ p.val.2})
          ((wireBasisEquiv (pairSplit p.val.1 p.val.2 p.property)).symm j)).1)
      simp only [Matrix.map_apply] at h1
      rw [h1]
      congr 1
      rw [Matrix.one_apply, Matrix.one_apply]
      by_cases h : ((sumBasisEquiv Bool {w // w ≠ p.val.1 ∧ w ≠ p.val.2})
          ((wireBasisEquiv (pairSplit p.val.1 p.val.2 p.property)).symm i)).2 =
          ((sumBasisEquiv Bool {w // w ≠ p.val.1 ∧ w ≠ p.val.2})
          ((wireBasisEquiv (pairSplit p.val.1 p.val.2 p.property)).symm j)).2 <;>
        simp [h, map_one, map_zero]

def placedWordMatrixQ {W : Type*} [Fintype W] [DecidableEq W] :
    List (PlacedGate W) → Matrix (Basis W) (Basis W) QISqrt2
  | [] => 1
  | g :: w => placedWordMatrixQ w * placedGateMatrixQ g

lemma placedWordMatrixQ_map {W : Type*} [Fintype W] [DecidableEq W] (w : List (PlacedGate W)) :
    (placedWordMatrixQ w).map QISqrt2.toComplexHom = placedWordMatrix w := by
  induction w with
  | nil => exact QISqrt2.map_one_hom
  | cons g w ih =>
      simp only [placedWordMatrixQ, placedWordMatrix, QISqrt2.map_mul_hom, ih, placedGateMatrixQ_map]

/-- Exact `ℚ(i, √2)` matrix of any native `H/S/T/CX` word. -/
def nativeWordMatrixQ {W : Type*} [Fintype W] [DecidableEq W] {L : ℕ}
    (word : NativeWord W L) : Matrix (Basis W) (Basis W) QISqrt2 :=
  placedWordMatrixQ ((List.ofFn word).map NativeLetter.toPlaced)

theorem nativeWordMatrixQ_map {W : Type*} [Fintype W] [DecidableEq W] {L : ℕ}
    (word : NativeWord W L) :
    (nativeWordMatrixQ word).map QISqrt2.toComplexHom = nativeWordMatrix word :=
  placedWordMatrixQ_map _

/-- Exact `ℚ(i, √2)` current-bin decoders and rational inverse-root reconstruction. -/
def decodeRQ {N : ℕ} (δ : ℚ) (d : CurrentCoord N → ℤ) : Matrix (Fin N) (Fin N) QISqrt2 :=
  Matrix.diagonal fun i => QISqrt2.ofRat (binCenter δ (d (.diagR i)))

def decodeAQ {N : ℕ} (δ : ℚ) (d : CurrentCoord N → ℤ) : Matrix (Fin N) (Fin N) QISqrt2 :=
  Matrix.of fun i j =>
    if h1 : i = j then QISqrt2.ofRat (binCenter δ (d (.diagA i)))
    else if h2 : i < j then
      QISqrt2.ofRatComplex (binCenter δ (d (.offReA i j h2)))
        (binCenter δ (d (.offImA i j h2)))
    else
      let h3 : j < i := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)
      QISqrt2.ofRatComplex (binCenter δ (d (.offReA j i h3)))
        (-(binCenter δ (d (.offImA j i h3))))

def decodeSQ {N : ℕ} (δ : ℚ) (d : CurrentCoord N → ℤ) : Matrix (Fin N) (Fin N) QISqrt2 :=
  Matrix.of fun i j =>
    QISqrt2.ofRatComplex (binCenter δ (d (.reS i j))) (binCenter δ (d (.imS i j)))

def matInvSqrtPolyQ {I : Type*} [Fintype I] [DecidableEq I] (c₀ K : ℕ)
    (M : Matrix I I QISqrt2) : Matrix I I QISqrt2 :=
  let invC0 : QISqrt2 := QISqrt2.ofRat (1 / (c₀ : ℚ))
  let invC : QISqrt2 := QISqrt2.ofRat (1 / ((c₀ : ℚ) ^ 2))
  invC0 • ∑ j ∈ Finset.range (K + 1), QISqrt2.ofRat (binomWeight j) • (1 - invC • M) ^ j

/-- Purely digit-driven `ℚ(i, √2)` reconstruction matching `reconstructFromDigits`. -/
def reconstructFromDigitsQ {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (eW : Fin N ≃ I) (c₀ K : ℕ) (δ : ℚ) (d : CurrentCoord N → ℤ) :
    Matrix I I QISqrt2 :=
  Matrix.reindex eW eW
    (matInvSqrtPolyQ c₀ K (decodeAQ δ d) * decodeSQ δ d * matInvSqrtPolyQ c₀ K (decodeRQ δ d))

lemma decodeRQ_map {N : ℕ} (δ : ℚ) (d : CurrentCoord N → ℤ) :
    (decodeRQ δ d).map QISqrt2.toComplexHom = decodeR δ d := by
  ext i j; by_cases hij : i = j <;> simp [decodeRQ, decodeR, hij, map_zero]

lemma decodeAQ_map {N : ℕ} (δ : ℚ) (d : CurrentCoord N → ℤ) :
    (decodeAQ δ d).map QISqrt2.toComplexHom = decodeA δ d := by
  ext i j
  simp only [decodeAQ, decodeA, Matrix.map_apply, Matrix.of_apply]
  split_ifs with h1 h2
  · simp
  · simp [mul_comm]
  · simp [sub_eq_add_neg, mul_comm]

lemma decodeSQ_map {N : ℕ} (δ : ℚ) (d : CurrentCoord N → ℤ) :
    (decodeSQ δ d).map QISqrt2.toComplexHom = decodeS δ d := by
  ext i j; simp [decodeSQ, decodeS, mul_comm]

lemma matInvSqrtPolyQ_map {I : Type*} [Fintype I] [DecidableEq I] (c₀ K : ℕ)
    (M : Matrix I I QISqrt2) :
    (matInvSqrtPolyQ c₀ K M).map QISqrt2.toComplexHom =
      matInvSqrtPoly c₀ K (M.map QISqrt2.toComplexHom) := by
  unfold matInvSqrtPolyQ matInvSqrtPoly
  rw [QISqrt2.map_smul_hom]
  congr 1
  · simp
  · ext i k
    simp only [Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, smul_eq_mul,
      map_mul, QISqrt2.toComplexHom_apply, QISqrt2.toComplex_ofRat]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hpow := QISqrt2.map_pow_hom (1 - QISqrt2.ofRat (1 / (c₀ : ℚ) ^ 2) • M) j
    have hsub : (1 - QISqrt2.ofRat (1 / (c₀ : ℚ) ^ 2) • M).map QISqrt2.toComplexHom =
        (1 : CMatrix I I) - ((1 / ((c₀ : ℚ) ^ 2) : ℚ) : ℂ) • M.map QISqrt2.toComplexHom := by
      rw [QISqrt2.map_sub_hom, QISqrt2.map_one_hom, QISqrt2.map_smul_hom, QISqrt2.toComplex_ofRat]
    rw [← QISqrt2.toComplexHom_apply, ← Matrix.map_apply (f := QISqrt2.toComplexHom), hpow, hsub]

theorem reconstructFromDigitsQ_map {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (eW : Fin N ≃ I) (c₀ K : ℕ) (δ : ℚ) (d : CurrentCoord N → ℤ) :
    (reconstructFromDigitsQ eW c₀ K δ d).map QISqrt2.toComplexHom =
      reconstructFromDigits eW c₀ K δ d := by
  unfold reconstructFromDigitsQ reconstructFromDigits
  ext i j
  simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Matrix.map_apply (f := QISqrt2.toComplexHom),
    QISqrt2.map_mul_hom, QISqrt2.map_mul_hom,
    matInvSqrtPolyQ_map, decodeAQ_map, decodeSQ_map, matInvSqrtPolyQ_map, decodeRQ_map]

end NativeAndCurrentQ

/-! ### Section 3: Exact Stereographic Phase Grid & Covering Bound -/

section PhaseGrid

/-- Rational stereographic phase `z(t) = (1 - t² + 2 i t) / (1 + t²)` in `ℚ(i) ⊆ ℚ(i, √2)`. -/
def stereoPhaseQ (t : ℚ) : QISqrt2 :=
  QISqrt2.ofRatComplex ((1 - t ^ 2) / (1 + t ^ 2)) ((2 * t) / (1 + t ^ 2))

/-- Real stereographic map `t ↦ (1 - t² + 2 i t) / (1 + t²)`. -/
def stereoPhaseR (t : ℝ) : ℂ :=
  (((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) + (((2 * t) / (1 + t ^ 2) : ℝ) : ℂ) * Complex.I

lemma stereoPhaseQ_toComplex (t : ℚ) : (stereoPhaseQ t).toComplex = stereoPhaseR (t : ℝ) := by
  simp only [stereoPhaseQ, stereoPhaseR, QISqrt2.toComplex_ofRatComplex]
  push_cast; rfl

theorem stereoPhaseR_norm (t : ℝ) : ‖stereoPhaseR t‖ = 1 := by
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hnsq : ‖stereoPhaseR t‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [stereoPhaseR, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    field_simp [hden.ne']
    ring
  nlinarith [norm_nonneg (stereoPhaseR t)]

/-- Exact chord identity `‖z(t) - z(u)‖² = 4 (t - u)² / ((1 + t²)(1 + u²))`. -/
theorem stereoPhaseR_chord_sq (t u : ℝ) :
    ‖stereoPhaseR t - stereoPhaseR u‖ ^ 2 = 4 * (t - u) ^ 2 / ((1 + t ^ 2) * (1 + u ^ 2)) := by
  have ht : 0 < 1 + t ^ 2 := by positivity
  have hu : 0 < 1 + u ^ 2 := by positivity
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [stereoPhaseR, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add]
  field_simp [ht.ne', hu.ne']
  ring

theorem stereoPhaseR_dist_le (t u : ℝ) : ‖stereoPhaseR t - stereoPhaseR u‖ ≤ 2 * |t - u| := by
  have hden : 1 ≤ (1 + t ^ 2) * (1 + u ^ 2) := by nlinarith [sq_nonneg t, sq_nonneg u]
  have hsq : ‖stereoPhaseR t - stereoPhaseR u‖ ^ 2 ≤ (2 * |t - u|) ^ 2 := by
    rw [stereoPhaseR_chord_sq]
    have hnum : 0 ≤ 4 * (t - u) ^ 2 := by positivity
    calc 4 * (t - u) ^ 2 / ((1 + t ^ 2) * (1 + u ^ 2))
        ≤ 4 * (t - u) ^ 2 / 1 := div_le_div_of_nonneg_left hnum zero_lt_one hden
      _ = (2 * |t - u|) ^ 2 := by rw [div_one, mul_pow, sq_abs]; norm_num
  nlinarith [norm_nonneg (stereoPhaseR t - stereoPhaseR u), abs_nonneg (t - u)]

/-- Signed stereographic grid point matching `phase_grid(steps)` in
`scripts/check_canonical_current_bins.py`. -/
def phaseGridPointQ (M : ℕ) (idx : Bool × Fin (2 * M + 1)) : QISqrt2 :=
  let t : ℚ := (((idx.2.val : ℤ) - (M : ℤ) : ℤ) : ℚ) / (M : ℚ)
  if idx.1 then -(stereoPhaseQ t) else stereoPhaseQ t

theorem phaseGridPointQ_norm (M : ℕ) (idx : Bool × Fin (2 * M + 1)) :
    ‖(phaseGridPointQ M idx).toComplex‖ = 1 := by
  unfold phaseGridPointQ
  split_ifs
  · rw [← QISqrt2.toComplexHom_apply, map_neg, norm_neg, QISqrt2.toComplexHom_apply,
      stereoPhaseQ_toComplex, stereoPhaseR_norm]
  · rw [stereoPhaseQ_toComplex, stereoPhaseR_norm]

/-- Every unit complex number `w` lies within `1 / M` of a signed stereographic grid point. -/
theorem phaseGrid_covers_unit_circle {M : ℕ} (hM : 0 < M) (w : ℂ) (hw : ‖w‖ = 1) :
    ∃ idx : Bool × Fin (2 * M + 1), ‖(phaseGridPointQ M idx).toComplex - w‖ ≤ 1 / (M : ℝ) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  -- Choose sign so `w'` has nonnegative real part
  let flip : Bool := decide (w.re < 0)
  let w' : ℂ := if flip then -w else w
  have hw'_norm : ‖w'‖ = 1 := by
    dsimp only [w']; split_ifs <;> simp [hw]
  have hw'_re : 0 ≤ w'.re := by
    dsimp only [w', flip]
    by_cases h : w.re < 0
    · simp [h]; linarith
    · simp [h]; linarith
  have hw'_sq : w'.re ^ 2 + w'.im ^ 2 = 1 := by
    have h1 : ‖w'‖ ^ 2 = 1 := by rw [hw'_norm, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    nlinarith
  have h1re : 1 ≤ 1 + w'.re := by linarith
  have h1re_pos : 0 < 1 + w'.re := by linarith
  let u : ℝ := w'.im / (1 + w'.re)
  have hu_abs : |u| ≤ 1 := by
    rw [abs_le]
    have him_sq : w'.im ^ 2 ≤ (1 + w'.re) ^ 2 := by nlinarith
    have him_abs : |w'.im| ≤ 1 + w'.re := by
      nlinarith [sq_abs w'.im, abs_nonneg w'.im]
    obtain ⟨hl, hr⟩ := abs_le.mp him_abs
    exact ⟨(le_div_iff₀ h1re_pos).mpr (by linarith), (div_le_iff₀ h1re_pos).mpr (by linarith)⟩
  have hstereo : stereoPhaseR u = w' := by
    have h1u : 1 + u ^ 2 = 2 / (1 + w'.re) := by
      dsimp only [u]; field_simp [h1re_pos.ne']; nlinarith
    apply Complex.ext
    · simp only [stereoPhaseR, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [h1u]; dsimp only [u]; field_simp [h1re_pos.ne']; nlinarith
    · simp only [stereoPhaseR, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        mul_zero, Complex.ofReal_re, Complex.I_im, mul_one, zero_add]
      rw [h1u]; dsimp only [u]; field_simp [h1re_pos.ne']; ring
  -- Nearest grid integer `j = round (M * u) ∈ [-M, M]`
  let j : ℤ := round ((M : ℝ) * u)
  have hMu_lo : (-(M : ℤ) : ℝ) ≤ (M : ℝ) * u := by
    have := (abs_le.mp hu_abs).1
    push_cast; nlinarith
  have hMu_hi : (M : ℝ) * u ≤ ((M : ℤ) : ℝ) := by
    have := (abs_le.mp hu_abs).2
    push_cast; nlinarith
  have hj_lo : -(M : ℤ) ≤ j := by
    dsimp only [j]; rw [round_eq]
    have h1 : ⌊(-(M : ℤ) : ℝ) + 1 / 2⌋ ≤ ⌊(M : ℝ) * u + 1 / 2⌋ := Int.floor_mono (by linarith)
    have h2 : ⌊(-(M : ℤ) : ℝ) + 1 / 2⌋ = -(M : ℤ) := by rw [Int.floor_eq_iff]; norm_num
    exact h2 ▸ h1
  have hj_hi : j ≤ (M : ℤ) := by
    dsimp only [j]; rw [round_eq]
    have h1 : ⌊(M : ℝ) * u + 1 / 2⌋ ≤ ⌊((M : ℤ) : ℝ) + 1 / 2⌋ := Int.floor_mono (by linarith)
    have h2 : ⌊((M : ℤ) : ℝ) + 1 / 2⌋ = (M : ℤ) := by rw [Int.floor_eq_iff]; norm_num
    exact h1.trans_eq h2
  have hdist_j : |(M : ℝ) * u - (j : ℝ)| ≤ 1 / 2 := by
    simpa [j, abs_sub_comm] using abs_sub_round ((M : ℝ) * u)
  let k_nat : ℕ := (j + (M : ℤ)).toNat
  have hk_lt : k_nat < 2 * M + 1 := by omega
  have hk_cast : ((k_nat : ℤ) - (M : ℤ)) = j := by omega
  refine ⟨(flip, ⟨k_nat, hk_lt⟩), ?_⟩
  let t : ℚ := (((k_nat : ℤ) - (M : ℤ) : ℤ) : ℚ) / (M : ℚ)
  have ht_eq : (t : ℝ) = (j : ℝ) / (M : ℝ) := by
    dsimp only [t]; rw [hk_cast]; push_cast; rfl
  have htu : |(t : ℝ) - u| ≤ 1 / (2 * (M : ℝ)) := by
    rw [ht_eq, abs_sub_comm]
    have h1 : u - (j : ℝ) / (M : ℝ) = ((M : ℝ) * u - (j : ℝ)) / (M : ℝ) := by
      field_simp [hMR.ne']
    rw [h1, abs_div, abs_of_pos hMR]
    calc |(M : ℝ) * u - (j : ℝ)| / (M : ℝ)
        ≤ (1 / 2) / (M : ℝ) := div_le_div_of_nonneg_right hdist_j hMR.le
      _ = 1 / (2 * (M : ℝ)) := by ring
  have hclose : ‖stereoPhaseR (t : ℝ) - w'‖ ≤ 1 / (M : ℝ) := by
    rw [← hstereo]
    calc ‖stereoPhaseR (t : ℝ) - stereoPhaseR u‖
        ≤ 2 * |(t : ℝ) - u| := stereoPhaseR_dist_le (t : ℝ) u
      _ ≤ 2 * (1 / (2 * (M : ℝ))) := mul_le_mul_of_nonneg_left htu zero_le_two
      _ = 1 / (M : ℝ) := by field_simp [hMR.ne']
  unfold phaseGridPointQ
  dsimp only
  change ‖(if flip then -(stereoPhaseQ t) else stereoPhaseQ t).toComplex - w‖ ≤ 1 / (M : ℝ)
  by_cases hf : flip = true
  · simp only [hf, ↓reduceIte]
    have hw'_eq : w' = -w := by simp [w', hf]
    rw [← QISqrt2.toComplexHom_apply, map_neg, QISqrt2.toComplexHom_apply, stereoPhaseQ_toComplex]
    have hneg : -(stereoPhaseR (t : ℝ)) - w = -(stereoPhaseR (t : ℝ) - w') := by
      rw [hw'_eq]; ring
    rw [hneg, norm_neg]
    exact hclose
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, stereoPhaseQ_toComplex]
    have hw'_eq : w' = w := by simp [w', hf]
    rw [← hw'_eq]
    exact hclose

end PhaseGrid

/-! ### Section 4: Exact Operator-Norm Threshold and Characteristic-Polynomial PSD Criterion -/

section CharpolyPSD

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact threshold equivalence: for `b ≥ 0`, `‖X‖ ≤ b ↔ (b² • 1 - Xᴴ * X).PosSemidef`. -/
theorem l2_opNorm_le_iff_posSemidef (X : CMatrix I I) {b : ℝ} (hb : 0 ≤ b) :
    ‖X‖ ≤ b ↔ (((b ^ 2 : ℝ) • (1 : CMatrix I I)) - Xᴴ * X).PosSemidef := by
  have hH : (((b ^ 2 : ℝ) • (1 : CMatrix I I)) - Xᴴ * X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp
  have hv_dot : ∀ v : I → ℂ, star v ⬝ᵥ v = ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) := fun v => by
    rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by simp [Complex.conj_mul']
  have hXv_dot : ∀ v : I → ℂ,
      star v ⬝ᵥ ((Xᴴ * X) *ᵥ v) = ((‖WithLp.toLp 2 (X *ᵥ v)‖ ^ 2 : ℝ) : ℂ) := fun v => by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_conjTranspose,
      star_star, hv_dot (X *ᵥ v)]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro hle
    refine ⟨hH, fun v => ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      hv_dot, hXv_dot, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, add_zero]
    have hmv : ‖WithLp.toLp 2 (X *ᵥ v)‖ ≤ b * ‖WithLp.toLp 2 v‖ :=
      (l2_opNorm_mulVec_le X (WithLp.toLp 2 v)).trans
        (mul_le_mul_of_nonneg_right hle (norm_nonneg (WithLp.toLp 2 v)))
    exact ⟨by nlinarith [norm_nonneg (WithLp.toLp 2 (X *ᵥ v)), norm_nonneg (WithLp.toLp 2 v)], trivial⟩
  · rintro ⟨_, hpsd⟩
    change ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ ≤ b
    refine ContinuousLinearMap.opNorm_le_bound _ hb fun w => ?_
    have hq := hpsd w.ofLp
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      hv_dot, hXv_dot, Complex.le_def] at hq
    simp only [Complex.zero_re, Complex.sub_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hq
    have hsq : ‖WithLp.toLp 2 (X *ᵥ w.ofLp)‖ ^ 2 ≤ (b * ‖w‖) ^ 2 := by
      have : 0 ≤ b ^ 2 * ‖w‖ ^ 2 - ‖WithLp.toLp 2 (X *ᵥ w.ofLp)‖ ^ 2 := hq.1
      nlinarith
    have hnorm : ‖(Matrix.toEuclideanLin X).toContinuousLinearMap w‖ = ‖WithLp.toLp 2 (X *ᵥ w.ofLp)‖ := rfl
    rw [hnorm]
    nlinarith [norm_nonneg (WithLp.toLp 2 (X *ᵥ w.ofLp)), mul_nonneg hb (norm_nonneg w)]

/-- Characteristic polynomial commutes with matrix entry ring homomorphisms. -/
theorem charpoly_map_eq {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix I I R) :
    (A.map f).charpoly = A.charpoly.map f := by
  change (A.map f).charmatrix.det = (Polynomial.mapRingHom f) A.charmatrix.det
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.charmatrix, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  · simp [Matrix.charmatrix, hij, Polynomial.map_C]

/-- For any Hermitian `H`, `(-H).charpoly = ∏ i, (X + C (eigenvalues i))`. -/
theorem neg_hermitian_charpoly_eq_prod {H : CMatrix I I} (hH : H.IsHermitian) :
    (-H).charpoly = ∏ i : I, (Polynomial.X + Polynomial.C ((hH.eigenvalues i : ℝ) : ℂ)) := by
  let U : Matrix.unitaryGroup I ℂ := hH.eigenvectorUnitary
  let D : CMatrix I I := Matrix.diagonal (fun i => -((hH.eigenvalues i : ℝ) : ℂ))
  have hneg : -H = U.val * D * U.valᴴ := by
    have hspec : H = U.val * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * U.valᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    rw [hspec]
    have hD : D = -Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [D, hij]
    rw [hD, Matrix.mul_neg, Matrix.neg_mul]
  have hUU' : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [hneg, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul,
    Matrix.charpoly_diagonal]
  refine Finset.prod_congr rfl fun i _ => by simp [sub_neg_eq_add]

private lemma prod_X_add_C_coeff_nonneg {α : Type*} (s : Finset α) (lam : α → ℝ)
    (hlam : ∀ i ∈ s, 0 ≤ lam i) :
    ∀ k : ℕ, 0 ≤ (∏ i ∈ s, (Polynomial.X + Polynomial.C (lam i))).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro k; simp only [Finset.prod_empty, Polynomial.coeff_one]
      split_ifs <;> norm_num
  | insert a s ha ih =>
      intro k
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
      refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (ih (fun i hi => hlam i (Finset.mem_insert_of_mem hi)) p.2)
      rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
      have ha_nn : 0 ≤ lam a := hlam a (Finset.mem_insert_self a s)
      split_ifs <;> linarith

/-- **Exact Characteristic-Polynomial PSD Criterion:**
For any Hermitian matrix `H : CMatrix I I`, `H.PosSemidef ↔ ∀ k, 0 ≤ ((-H).charpoly.coeff k).re`,
and every coefficient of `(-H).charpoly` is real. Handles zero eigenvalues and exact boundary
equality identically to `norm_at_most` in `scripts/check_canonical_current_bins.py`. -/
theorem isHermitian_posSemidef_iff_charpoly_nonneg {H : CMatrix I I} (hH : H.IsHermitian) :
    (∀ k : ℕ, ((-H).charpoly.coeff k).im = 0) ∧
    (H.PosSemidef ↔ ∀ k : ℕ, 0 ≤ ((-H).charpoly.coeff k).re) := by
  let P : Polynomial ℝ := ∏ i : I, (Polynomial.X + Polynomial.C (hH.eigenvalues i))
  have hmap : (-H).charpoly = P.map Complex.ofRealHom := by
    rw [neg_hermitian_charpoly_eq_prod hH]
    simp only [P, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hcoeff : ∀ k : ℕ, (-H).charpoly.coeff k = ((P.coeff k : ℝ) : ℂ) := fun k => by
    rw [hmap, Polynomial.coeff_map]; rfl
  refine ⟨fun k => by rw [hcoeff k, Complex.ofReal_im], ?_⟩
  simp_rw [hcoeff, Complex.ofReal_re]
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro hnn k
    exact prod_X_add_C_coeff_nonneg Finset.univ hH.eigenvalues (fun i _ => hnn i) k
  · intro hcoeff_nn i₀
    by_contra hlt
    push_neg at hlt
    set t : ℝ := -(hH.eigenvalues i₀)
    have ht_pos : 0 < t := neg_pos.mpr hlt
    have heval0 : P.eval t = 0 := by
      dsimp only [P]
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [t]
    have hmonic : P.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _
    have hP_ne : P ≠ 0 := hmonic.ne_zero
    have hdeg_mem : P.natDegree ∈ P.support :=
      Polynomial.mem_support_iff.mpr (by rw [← Polynomial.leadingCoeff, hmonic.leadingCoeff]; exact one_ne_zero)
    have heval_pos : 0 < P.eval t := by
      rw [Polynomial.eval_eq_sum]
      have hterm : P.coeff P.natDegree * t ^ P.natDegree ≤
          ∑ k ∈ P.support, P.coeff k * t ^ k :=
        Finset.single_le_sum (fun k _ => mul_nonneg (hcoeff_nn k) (pow_nonneg ht_pos.le k)) hdeg_mem
      have hlead : P.coeff P.natDegree = 1 := hmonic.leadingCoeff
      rw [hlead, one_mul] at hterm
      exact lt_of_lt_of_le (pow_pos ht_pos _) hterm
    linarith

/-- Computable `ℚ(i, √2)` operator-norm threshold test matching `norm_at_most` in Python. -/
def normAtMostQ (X : Matrix I I QISqrt2) (b : ℚ) : Bool :=
  if b < 0 then false
  else
    let H : Matrix I I QISqrt2 := QISqrt2.ofRat (b ^ 2) • (1 : Matrix I I QISqrt2) - Xᴴ * X
    let p : Polynomial QISqrt2 := (-H).charpoly
    (List.range (Fintype.card I + 1)).all fun k => (p.coeff k).re.nonnegBool

/-- Exact soundness & completeness of `normAtMostQ`:
`normAtMostQ X b = true ↔ ‖X.map toComplexHom‖ ≤ b`. -/
theorem normAtMostQ_iff (X : Matrix I I QISqrt2) (b : ℚ) :
    normAtMostQ X b = true ↔ ‖X.map QISqrt2.toComplexHom‖ ≤ (b : ℝ) := by
  unfold normAtMostQ
  by_cases hb : b < 0
  · simp only [hb, ↓reduceIte, Bool.false_eq_true, false_iff, not_le]
    have hbR : (b : ℝ) < 0 := by exact_mod_cast hb
    exact lt_of_lt_of_le hbR (norm_nonneg _)
  · have hb_nn : 0 ≤ b := le_of_not_gt hb
    have hbR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_nn
    simp only [hb, ↓reduceIte]
    set H_Q : Matrix I I QISqrt2 := QISqrt2.ofRat (b ^ 2) • (1 : Matrix I I QISqrt2) - Xᴴ * X
    set X_C : CMatrix I I := X.map QISqrt2.toComplexHom
    set H_C : CMatrix I I := ((b : ℝ) ^ 2) • (1 : CMatrix I I) - X_Cᴴ * X_C
    have hH_map : H_Q.map QISqrt2.toComplexHom = H_C := by
      dsimp only [H_Q, H_C, X_C]
      rw [QISqrt2.map_sub_hom, QISqrt2.map_smul_hom, QISqrt2.map_one_hom,
        QISqrt2.map_mul_hom, QISqrt2.map_conjTranspose, QISqrt2.toComplex_ofRat]
      ext i j; simp [Complex.real_smul]
    have hH_herm : H_C.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp [H_C]
    have hp_map : (-H_C).charpoly = (-H_Q).charpoly.map QISqrt2.toComplexHom := by
      rw [← hH_map, ← QISqrt2.map_neg_hom, charpoly_map_eq]
    have hcoeff_re : ∀ k : ℕ, ((-H_C).charpoly.coeff k).re = ((-H_Q).charpoly.coeff k).re.toReal := by
      intro k
      rw [hp_map, Polynomial.coeff_map, QISqrt2.toComplexHom_apply, QISqrt2.toComplex_re]
    have hdeg_le : (-H_C).charpoly.natDegree ≤ Fintype.card I :=
      (Matrix.charpoly_natDegree_eq_dim (-H_C)).le
    rw [l2_opNorm_le_iff_posSemidef X_C hbR, (isHermitian_posSemidef_iff_charpoly_nonneg hH_herm).2]
    simp only [List.all_eq_true, List.mem_range, QSqrt2.nonnegBool_iff, ← hcoeff_re]
    constructor
    · intro h k
      by_cases hk : k < Fintype.card I + 1
      · exact h k hk
      · have hgt : (-H_C).charpoly.natDegree < k := lt_of_le_of_lt hdeg_le (by omega)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Complex.zero_re]
    · intro h k _
      exact h k

end CharpolyPSD

/-! ### Section 5: Uniform Doubling, Fixed-Step Bisection, and Certified `roundedScoreQ` -/

section UniformBisection

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Uniformly bounded doubling (`≤ 2` doublings, matching `while not norm_at_most(x, high): high *= 2`
whenever `‖X‖ ≤ 4`). -/
def upperNormInitHigh (X : Matrix I I QISqrt2) : ℚ :=
  if normAtMostQ X 1 then 1
  else if normAtMostQ X 2 then 2
  else 4

/-- Exact bisection step matching `while high - low > width` in Python, with explicit fuel `steps`. -/
def upperNormBisect (X : Matrix I I QISqrt2) (width : ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0, _, high => high
  | n + 1, low, high =>
      if high - low ≤ width then high
      else
        let mid := (low + high) / 2
        if normAtMostQ X mid then upperNormBisect X width n low mid
        else upperNormBisect X width n mid high

/-- Uniform step count guaranteeing `4 / 2^n ≤ width`. -/
def upperNormSteps (width : ℚ) : ℕ :=
  Nat.clog 2 (Nat.ceil (4 / width))

/-- Computable rational operator-norm upper approximation matching `upper_norm(x, width)`
on every `X` with `‖X‖ ≤ 4`. -/
def upperNormQ (X : Matrix I I QISqrt2) (width : ℚ) : ℚ :=
  upperNormBisect X width (upperNormSteps width) 0 (upperNormInitHigh X)

private lemma upperNormBisect_spec (X : Matrix I I QISqrt2) {width : ℚ} (hw : 0 < width) :
    ∀ (n : ℕ) (low high : ℚ),
      (low = 0 ∨ (low : ℝ) < ‖X.map QISqrt2.toComplexHom‖) →
        ‖X.map QISqrt2.toComplexHom‖ ≤ (high : ℝ) →
        high - low ≤ (2 : ℚ) ^ n * width →
        ‖X.map QISqrt2.toComplexHom‖ ≤ (upperNormBisect X width n low high : ℝ) ∧
        (upperNormBisect X width n low high : ℝ) ≤ ‖X.map QISqrt2.toComplexHom‖ + (width : ℝ)
  | 0, low, high => by
      intro hlo hhi hgap
      simp only [upperNormBisect]
      have hgap' : high - low ≤ width := by simpa using hgap
      have hgapR : (high : ℝ) - (low : ℝ) ≤ (width : ℝ) := by exact_mod_cast hgap'
      refine ⟨hhi, ?_⟩
      rcases hlo with rfl | hlt
      · simp only [Rat.cast_zero, sub_zero] at hgapR
        linarith [norm_nonneg (X.map QISqrt2.toComplexHom)]
      · linarith
  | n + 1, low, high => by
      intro hlo hhi hgap
      unfold upperNormBisect
      dsimp only
      split_ifs with hdone hmid
      · have hgapR : (high : ℝ) - (low : ℝ) ≤ (width : ℝ) := by exact_mod_cast hdone
        refine ⟨hhi, ?_⟩
        rcases hlo with rfl | hlt
        · simp only [Rat.cast_zero, sub_zero] at hgapR
          linarith [norm_nonneg (X.map QISqrt2.toComplexHom)]
        · linarith
      · have hmid_le : ‖X.map QISqrt2.toComplexHom‖ ≤ (((low + high) / 2 : ℚ) : ℝ) :=
          (normAtMostQ_iff X _).mp hmid
        have hgap' : (low + high) / 2 - low ≤ (2 : ℚ) ^ n * width := by
          have hpow : (2 : ℚ) ^ (n + 1) * width = 2 * ((2 : ℚ) ^ n * width) := by rw [pow_succ]; ring
          linarith
        exact upperNormBisect_spec X hw n low ((low + high) / 2) hlo hmid_le hgap'
      · have hmid_gt : (((low + high) / 2 : ℚ) : ℝ) < ‖X.map QISqrt2.toComplexHom‖ := by
          by_contra hle; push_neg at hle
          exact hmid ((normAtMostQ_iff X _).mpr hle)
        have hgap' : high - (low + high) / 2 ≤ (2 : ℚ) ^ n * width := by
          have hpow : (2 : ℚ) ^ (n + 1) * width = 2 * ((2 : ℚ) ^ n * width) := by rw [pow_succ]; ring
          linarith
        exact upperNormBisect_spec X hw n ((low + high) / 2) high (Or.inr hmid_gt) hhi hgap'

/-- Exact rational bracket for `upperNormQ`: whenever `0 < width` and `‖X‖ ≤ 4`,
`‖X‖ ≤ upperNormQ X width ≤ ‖X‖ + width`. -/
theorem upperNormQ_spec (X : Matrix I I QISqrt2) {width : ℚ} (hw : 0 < width)
    (hX4 : ‖X.map QISqrt2.toComplexHom‖ ≤ 4) :
    ‖X.map QISqrt2.toComplexHom‖ ≤ (upperNormQ X width : ℝ) ∧
    (upperNormQ X width : ℝ) ≤ ‖X.map QISqrt2.toComplexHom‖ + (width : ℝ) := by
  have hhi_le : ‖X.map QISqrt2.toComplexHom‖ ≤ (upperNormInitHigh X : ℝ) := by
    unfold upperNormInitHigh
    split_ifs with h1 h2
    · exact_mod_cast (normAtMostQ_iff X 1).mp h1
    · exact_mod_cast (normAtMostQ_iff X 2).mp h2
    · exact_mod_cast hX4
  have hhi_4 : upperNormInitHigh X ≤ 4 := by
    unfold upperNormInitHigh; split_ifs <;> norm_num
  have hpow_ge : (4 : ℚ) ≤ (2 : ℚ) ^ (upperNormSteps width) * width := by
    have h1 : (4 / width : ℚ) ≤ (Nat.ceil (4 / width) : ℚ) := Nat.le_ceil _
    have h2 : Nat.ceil (4 / width) ≤ 2 ^ (upperNormSteps width) :=
      Nat.le_pow_clog (by norm_num) _
    have h2Q : (Nat.ceil (4 / width) : ℚ) ≤ (2 : ℚ) ^ (upperNormSteps width) := by exact_mod_cast h2
    have h3 : 4 / width ≤ (2 : ℚ) ^ (upperNormSteps width) := h1.trans h2Q
    exact (div_le_iff₀ hw).mp h3
  exact upperNormBisect_spec X hw (upperNormSteps width) 0 (upperNormInitHigh X)
    (Or.inl rfl) hhi_le (by linarith)

/-- Exact computable rational score matching `rounded_scores(words, approx, tau)` in
`scripts/check_canonical_current_bins.py`. -/
def roundedScoreQ {k : ℕ} (words : Fin k → Matrix I I QISqrt2)
    (A : Matrix I I QISqrt2) (τ : ℚ) (i : Fin k) : ℚ :=
  let M : ℕ := Nat.ceil (4 / τ)
  Finset.univ.inf' Finset.univ_nonempty fun idx : Bool × Fin (2 * M + 1) =>
    upperNormQ (words i - phaseGridPointQ M idx • A) (τ / 2)

/-- **Uniform Score-Bracket Theorem (`roundedScoreQ_spec`):**
For any unitary-bounded candidate `‖W_i‖ ≤ 1`, any ordinary (possibly nonunitary) reconstructed
matrix `A` with `‖A‖ ≤ 2`, and any rational tolerance `τ > 0`:
`score (W_i) A ≤ roundedScoreQ words A τ i ≤ score (W_i) A + τ`,
and in particular `|(roundedScoreQ words A τ i : ℝ) - score (W_i) A| ≤ τ`. -/
theorem roundedScoreQ_spec {k : ℕ} (words : Fin k → Matrix I I QISqrt2)
    (A : Matrix I I QISqrt2) {τ : ℚ} (hτ : 0 < τ) (i : Fin k)
    (hWi : ‖(words i).map QISqrt2.toComplexHom‖ ≤ 1)
    (hA2 : ‖A.map QISqrt2.toComplexHom‖ ≤ 2) :
    score ((words i).map QISqrt2.toComplexHom) (A.map QISqrt2.toComplexHom) ≤
      (roundedScoreQ words A τ i : ℝ) ∧
    (roundedScoreQ words A τ i : ℝ) ≤
      score ((words i).map QISqrt2.toComplexHom) (A.map QISqrt2.toComplexHom) + (τ : ℝ) ∧
    |(roundedScoreQ words A τ i : ℝ) -
      score ((words i).map QISqrt2.toComplexHom) (A.map QISqrt2.toComplexHom)| ≤ (τ : ℝ) := by
  set M : ℕ := Nat.ceil (4 / τ)
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (div_pos (by norm_num) hτ)
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hτR_pos : (0 : ℝ) < (τ : ℝ) := Rat.cast_pos.mpr hτ
  have hM_ge : 4 / (τ : ℝ) ≤ (M : ℝ) := by
    have hq : (4 / τ : ℚ) ≤ (M : ℚ) := Nat.le_ceil _
    exact_mod_cast hq
  have h2M_le : 2 / (M : ℝ) ≤ (τ : ℝ) / 2 := by
    rw [div_le_div_iff₀ hMR_pos zero_lt_two]
    have h4 : 4 ≤ (M : ℝ) * (τ : ℝ) := (div_le_iff₀ hτR_pos).mp hM_ge
    linarith
  have hhalf_pos : (0 : ℚ) < τ / 2 := half_pos hτ
  set W_C : CMatrix I I := (words i).map QISqrt2.toComplexHom
  set A_C : CMatrix I I := A.map QISqrt2.toComplexHom
  have hdiff_map : ∀ idx : Bool × Fin (2 * M + 1),
      (words i - phaseGridPointQ M idx • A).map QISqrt2.toComplexHom =
        W_C - (phaseGridPointQ M idx).toComplex • A_C := fun idx => by
    rw [QISqrt2.map_sub_hom, QISqrt2.map_smul_hom]
  have hdiff_le4 : ∀ idx : Bool × Fin (2 * M + 1),
      ‖(words i - phaseGridPointQ M idx • A).map QISqrt2.toComplexHom‖ ≤ 4 := fun idx => by
    rw [hdiff_map idx]
    calc ‖W_C - (phaseGridPointQ M idx).toComplex • A_C‖
        ≤ ‖W_C‖ + ‖(phaseGridPointQ M idx).toComplex • A_C‖ := norm_sub_le _ _
      _ = ‖W_C‖ + ‖(phaseGridPointQ M idx).toComplex‖ * ‖A_C‖ := by rw [norm_smul]
      _ = ‖W_C‖ + 1 * ‖A_C‖ := by rw [phaseGridPointQ_norm]
      _ ≤ 1 + 1 * 2 := by linarith
      _ ≤ 4 := by norm_num
  -- Lower bound: `score W_C A_C ≤ upperNormQ ...` for every grid point, hence for the infimum
  obtain ⟨idx_min, _, hmin_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun idx : Bool × Fin (2 * M + 1) => upperNormQ (words i - phaseGridPointQ M idx • A) (τ / 2))
  have hlo : score W_C A_C ≤ (roundedScoreQ words A τ i : ℝ) := by
    have h1 := (upperNormQ_spec (words i - phaseGridPointQ M idx_min • A) hhalf_pos (hdiff_le4 idx_min)).1
    rw [hdiff_map idx_min] at h1
    have hbp : ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ w : ℂ, ‖w‖ = 1 → ‖W_C - z • A_C‖ ≤ ‖W_C - w • A_C‖ := by
      obtain ⟨z, hz', hmin'⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
        (show (Metric.sphere (0 : ℂ) 1).Nonempty from ⟨1, by simp⟩)
        (f := fun z : ℂ => ‖W_C - z • A_C‖) (by fun_prop)
      exact ⟨z, by simpa using hz', fun w hw => isMinOn_iff.mp hmin' w (by simpa using hw)⟩
    have hscore_le : score W_C A_C ≤ ‖W_C - (phaseGridPointQ M idx_min).toComplex • A_C‖ := by
      unfold score bestPhase; exact (Classical.choose_spec hbp).2 _ (phaseGridPointQ_norm M idx_min)
    rw [show roundedScoreQ words A τ i = upperNormQ (words i - phaseGridPointQ M idx_min • A) (τ / 2) from hmin_eq]
    exact hscore_le.trans h1
  obtain ⟨idx_star, hidx_star⟩ := phaseGrid_covers_unit_circle hM_pos (bestPhase W_C A_C) (bestPhase_norm W_C A_C)
  have hhi : (roundedScoreQ words A τ i : ℝ) ≤ score W_C A_C + (τ : ℝ) := by
    have hinf_leR : (roundedScoreQ words A τ i : ℝ) ≤
        (upperNormQ (words i - phaseGridPointQ M idx_star • A) (τ / 2) : ℝ) := by
      exact_mod_cast Finset.inf'_le (fun idx : Bool × Fin (2 * M + 1) =>
        upperNormQ (words i - phaseGridPointQ M idx • A) (τ / 2)) (Finset.mem_univ idx_star)
    have hup := (upperNormQ_spec (words i - phaseGridPointQ M idx_star • A) hhalf_pos (hdiff_le4 idx_star)).2
    rw [hdiff_map idx_star] at hup
    have hdecomp : W_C - (phaseGridPointQ M idx_star).toComplex • A_C =
        (W_C - bestPhase W_C A_C • A_C) -
          ((phaseGridPointQ M idx_star).toComplex - bestPhase W_C A_C) • A_C := by rw [sub_smul]; abel
    have htri : ‖W_C - (phaseGridPointQ M idx_star).toComplex • A_C‖ ≤ score W_C A_C + 2 / (M : ℝ) := by
      rw [hdecomp]
      calc ‖(W_C - bestPhase W_C A_C • A_C) -
              ((phaseGridPointQ M idx_star).toComplex - bestPhase W_C A_C) • A_C‖
          ≤ score W_C A_C + ‖(phaseGridPointQ M idx_star).toComplex - bestPhase W_C A_C‖ * ‖A_C‖ := by
            simpa [score, norm_smul] using norm_sub_le (W_C - bestPhase W_C A_C • A_C)
              (((phaseGridPointQ M idx_star).toComplex - bestPhase W_C A_C) • A_C)
        _ ≤ score W_C A_C + (1 / (M : ℝ)) * 2 :=
            add_le_add le_rfl (mul_le_mul hidx_star hA2 (norm_nonneg _) (by positivity))
        _ = score W_C A_C + 2 / (M : ℝ) := by ring
    have hhalfR : ((τ / 2 : ℚ) : ℝ) = (τ : ℝ) / 2 := by push_cast; rfl
    linarith
  exact ⟨hlo, hhi, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end UniformBisection

end SixBirdsBH.Replica.Gravitational.CanonicalCurrent
