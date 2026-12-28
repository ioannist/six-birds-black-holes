import SixBirdsBH.Limits.NativeEscapeIrreducible
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! The compact real form is Zariski dense in its actual complex graph.
A rational path of three elementary matrices is unitary on the real axis
and hits a prescribed complex shear at i. -/
noncomputable section
namespace SixBirdsBH.Limits.NativeEscapeCurves
open NativeEscapeSemisimple Matrix
open scoped ComplexConjugate Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def RealPoint (A : SLc ι) : Prop := star A.val = (A⁻¹).val

theorem RealPoint.one : RealPoint (1 : SLc ι) := by simp [RealPoint]

theorem RealPoint.mul {A B : SLc ι} (ha : RealPoint A) (hb : RealPoint B) :
    RealPoint (A * B) := by
  unfold RealPoint at *
  rw [_root_.mul_inv_rev, SpecialLinearGroup.coe_mul, Matrix.star_mul, ha, hb]
  rfl

theorem RealPoint.mem {A : SLc ι} (ha : RealPoint A) : A.val ∈ specialUnitaryGroup ι ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_,A.property⟩
  rw [ha, ← SpecialLinearGroup.coe_mul, inv_mul_cancel]
  rfl

def triple {i j : ι} (h : i ≠ j) (t s : ℂ) : SLc ι :=
  shear h t * shear h.symm s * shear h t

theorem triple_entries {i j : ι} (h : i ≠ j) (t s : ℂ) :
    (triple h t s).val = (1 : Matrix ι ι ℂ) +
      single i i (t*s) + single j j (t*s) + single i j (t+t+t*s*t) + single j i s := by
  change transvection i j t * transvection j i s * transvection i j t = _
  simp only [transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    single_mul_single_same, single_mul_single_of_ne _ _ _ _ h.symm, add_zero,
    single_add, mul_comm s t]
  abel

theorem triple_real {i j : ι} (h : i ≠ j) (t : ℂ) :
    RealPoint (triple h t (-2 * conj t / (1 + t * conj t))) := by
  let s := -2 * conj t / (1 + t * conj t)
  have hn : 1 + t * conj t ≠ 0 := by
    rw [Complex.mul_conj, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos_of_pos_of_nonneg one_pos
      (Complex.normSq_nonneg t)))
  have hz : conj (t*s) = t*s := by
    simp only [s, map_mul, map_div₀, map_neg, map_ofNat, map_add, map_one, starRingEnd_self_apply]
    rw [mul_comm (conj t) t]
    ring
  have he : t+t+t*s*t = -conj s := by
    simp only [s, map_mul, map_div₀, map_neg, map_ofNat, map_add, map_one, starRingEnd_self_apply]
    rw [mul_comm (conj t) t]
    field_simp
    ring
  have hi : (triple h t s)⁻¹ = triple h (-t) (-s) := by
    simp only [triple, _root_.mul_inv_rev, shear_inv, mul_assoc]
  change star (triple h t s).val = ((triple h t s)⁻¹).val
  rw [hi, triple_entries, triple_entries, star_eq_conjTranspose]
  have he' : -t + -t + -t * -s * -t = conj s := by
    rw [← neg_neg (conj s), ← he]
    ring
  rw [he']
  simp only [conjTranspose_add, conjTranspose_one, conjTranspose_single, Complex.star_def,
    hz, he, map_neg, starRingEnd_self_apply, neg_mul_neg]
  abel

def up (a z : ℂ) := a / 4 * (1 - Complex.I*z)
def down (a z : ℂ) := conj a / 4 * (1 + Complex.I*z)
def band (a : ℂ) := {z : ℂ | 1 + up a z * down a z ≠ 0}

theorem band_real (a : ℂ) : Set.range Complex.ofReal ⊆ band a := by
  rintro _ ⟨x,rfl⟩
  have hd : down a x = conj (up a x) := by simp [up,down,map_ofNat]
  change 1 + up a x * down a x ≠ 0
  rw [hd, Complex.mul_conj, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos_of_pos_of_nonneg one_pos
    (Complex.normSq_nonneg _)))

theorem band_I (a : ℂ) : Complex.I ∈ band a := by
  simp [band,down,Complex.I_mul_I]

def raise {i j : ι} (h : i ≠ j) (a z : ℂ) : SLc ι :=
  triple h (up a z) (-2 * down a z / (1 + up a z * down a z))

theorem raise_real {i j : ι} (h : i ≠ j) (a x : ℂ) (hx : x ∈ Set.range Complex.ofReal) :
    RealPoint (raise h a x) := by
  obtain ⟨z,rfl⟩ := hx
  have hd : down a z = conj (up a z) := by simp [up,down,map_ofNat]
  unfold raise
  rw [hd]
  exact triple_real _ _

theorem raise_hits {i j : ι} (h : i ≠ j) (a : ℂ) : raise h a Complex.I = shear h a := by
  have hd : down a Complex.I = 0 := by simp [down,Complex.I_mul_I]
  have hu : up a Complex.I = a/2 := by rw [up,Complex.I_mul_I]; ring
  simp only [raise, triple, hd, hu, mul_zero, zero_div, shear_zero, mul_one]
  apply Subtype.ext
  change transvection i j (a / 2) * transvection i j (a / 2) = transvection i j a
  rw [transvection_mul_transvection_same i j h,add_halves]

theorem raise_path {i j : ι} (h : i ≠ j) (a : ℂ) :
    Path (band a) (raise h a) := by
  have hu : Regular (band a) (up a) := (Regular.const (a/4)).mul
    ((Regular.const 1).sub ((Regular.const Complex.I).mul Regular.param))
  have hd : Regular (band a) (down a) := (Regular.const (conj a/4)).mul
    ((Regular.const 1).add ((Regular.const Complex.I).mul Regular.param))
  have hs : Regular (band a) (fun z => -2 * down a z / (1 + up a z * down a z)) := by
    simp only [div_eq_mul_inv]
    exact ((Regular.const (-2)).mul hd).mul
      (((Regular.const 1).add (hu.mul hd)).inv (fun _ hz => hz))
  exact ((Path.shearPath h hu).mul (Path.shearPath h.symm hs)).mul (Path.shearPath h hu)

/-- Vanishing on all real points forces vanishing on all complex points. -/
theorem real_dense (p : MvPolynomial (ι × ι × Bool) ℂ)
    (hp : ∀ A : SLc ι, RealPoint A → MvPolynomial.eval (graph A) p = 0) :
    ∀ A : SLc ι, MvPolynomial.eval (graph A) p = 0 := by
  have step (M : SLc ι) : ∀ B : SLc ι, RealPoint B → MvPolynomial.eval (graph (B * M)) p = 0 := by
    refine induction_shear (fun M => ∀ B, RealPoint B →
      MvPolynomial.eval (graph (B * M)) p = 0) ?_ ?_ M
    · intro B hb
      rw [mul_one]
      exact hp B hb
    intro i j h a C ih B hb
    have hc := (((Path.const B).mul (raise_path h a)).mul (Path.const C)).evaluate p
    have hu := hc.vanish (Set.infinite_range_of_injective Complex.ofReal_injective)
      (band_real a) (fun t ht => ih _ (hb.mul (raise_real h a t ht))) Complex.I (band_I a)
    simpa only [raise_hits, mul_assoc] using hu
  intro A
  simpa only [one_mul] using step A 1 RealPoint.one

#print axioms triple_real
#print axioms raise_hits
#print axioms real_dense
end SixBirdsBH.Limits.NativeEscapeCurves
