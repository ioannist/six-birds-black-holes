import SixBirdsBH.Limits.NativeDegreeForms
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Prime.Lemmas

/-! From the projective hypersurface bound in BB §3 to affine equations.
The homogenization has its true total degree, so no factor belonging to
the hyperplane at infinity is introduced. -/
noncomputable section
namespace SixBirdsBH.Limits.NativeDegree
open MvPolynomial NativeEscapeSource

variable {J : Type}

def extend (t : ℂ) (z : J → ℂ) : Option J → ℂ
  | none => t
  | some i => z i

theorem affine_ne (z : J → ℂ) : extend 1 z ≠ 0 := fun h => one_ne_zero (congrFun h none)

def affine (z : J → ℂ) : Pt (Option J) := Projectivization.mk ℂ _ (affine_ne z)

def homogenize (p : MvPolynomial J ℂ) : MvPolynomial (Option J) ℂ :=
  ∑ i ∈ Finset.range (p.totalDegree+1), X none ^ (p.totalDegree-i) *
    rename some (homogeneousComponent i p)

theorem homogeneous (p : MvPolynomial J ℂ) :
    (homogenize p).IsHomogeneous p.totalDegree := by
  apply IsHomogeneous.sum
  intro i hi
  have he := (isHomogeneous_X_pow (R:=ℂ) (none : Option J) (p.totalDegree-i)).mul
    (IsHomogeneous.rename_isHomogeneous (f:=some) (homogeneousComponent_isHomogeneous (φ:=p) (n:=i)))
  rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] at he

theorem eval_one (p : MvPolynomial J ℂ) (z : J → ℂ) :
    eval (extend 1 z) (homogenize p) = eval z p := by
  simp only [homogenize,map_sum,map_mul,map_pow,eval_X,extend,one_pow,one_mul,eval_rename]
  change ∑ i ∈ Finset.range (p.totalDegree+1), eval z (homogeneousComponent i p) = _
  rw [← map_sum,sum_homogeneousComponent]

theorem eval_infty (p : MvPolynomial J ℂ) (z : J → ℂ) :
    eval (extend 0 z) (homogenize p) = eval z (homogeneousComponent p.totalDegree p) := by
  rw [homogenize,map_sum,Finset.sum_eq_single p.totalDegree]
  · rw [Nat.sub_self,pow_zero,one_mul,eval_rename]
    rfl
  · intro i hi hne
    rw [map_mul,map_pow,eval_X]
    have hn : p.totalDegree - i ≠ 0 := by
      rw [Finset.mem_range] at hi
      omega
    rw [show extend 0 z none = 0 from rfl,zero_pow hn,zero_mul]
  · simp

theorem no_extra_factor {p : MvPolynomial J ℂ} (hp : p ≠ 0) : ¬ X none ∣ homogenize p := by
  rintro ⟨q,hq⟩
  have he : homogeneousComponent p.totalDegree p = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [← eval_infty,hq,map_mul,eval_X,show extend 0 z none = 0 from rfl,zero_mul,map_zero]
  obtain ⟨d,hd,hdeg⟩ := p.support.exists_mem_eq_sup (support_nonempty.mpr hp)
    (fun s => s.sum fun _ e => e)
  have heq : d.degree = p.totalDegree := hdeg.symm
  have hz := congrArg (coeff d) he
  rw [coeff_homogeneousComponent,if_pos heq,coeff_zero] at hz
  exact mem_support_iff.mp hd hz

theorem cancel_infinity {F q : MvPolynomial (Option J) ℂ} {n : ℕ} (h : ¬ X none ∣ F)
    (hd : F ∣ (X none)^n * q) : F ∣ q := by
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    rw [pow_succ',mul_assoc] at hd
    exact ih (((X_prime (R:=ℂ) (i:=(none : Option J))).left_dvd_or_dvd_right_of_dvd_mul hd).resolve_left h)

variable [Fintype J]

/-- At every affine point of the cone, and at every infinite point after
multiplication by the first coordinate, the test vanishes. -/
theorem affine_test (p : MvPolynomial J ℂ) {q : MvPolynomial (Option J) ℂ}
    {n : ℕ} (hq : q.IsHomogeneous n)
    (h : affine '' {z | eval z p = 0} ⊆ zeros {q})
    (v : Option J → ℂ) (hv : eval v (homogenize p) = 0) : eval v (X none * q) = 0 := by
  rw [map_mul,eval_X]
  by_cases hn : v none = 0
  · rw [hn,zero_mul]
  let z : J → ℂ := fun i => v (some i) / v none
  have he : v = v none • extend 1 z := by
    funext j
    cases j with
    | none => simp [extend]
    | some i => simp [extend,z,mul_div_cancel₀ _ hn]
  have hz : eval z p = 0 := by
    have hu := (congrArg (fun x => eval x (homogenize p)) he).symm.trans hv
    rw [eval_scaled (homogeneous p),eval_one] at hu
    exact (mul_eq_zero.mp hu).resolve_left (pow_ne_zero _ hn)
  have hqz : eval (extend 1 z) q = 0 := h ⟨z,hz,rfl⟩ _ _ rfl q rfl
  nth_rw 1 [show eval v q = eval (v none • extend 1 z) q from
    congrArg (fun x => eval x q) he]
  rw [eval_scaled hq,hqz,mul_zero,mul_zero]

theorem projective_hypersurface {p : MvPolynomial J ℂ} (hp : p ≠ 0) :
    close (affine '' {z | eval z p = 0}) = zeros {homogenize p} := by
  apply Set.Subset.antisymm
  · intro w hw x hx he q hq
    have eq : q = homogenize p := hq
    subst q
    apply hw x hx he
    refine ⟨⟨_,homogeneous p⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [affine,mem_zeros_iff _ (by rintro _ rfl; exact ⟨_,homogeneous p⟩)]
    rintro _ rfl
    rwa [eval_one]
  intro w hw v hv he q hq
  obtain ⟨⟨n,hn⟩,h⟩ := hq
  have ht : X none * q ∈ vanishingIdeal ℂ
      (zeroLocus ℂ (Ideal.span {homogenize p})) := by
    intro x hx
    exact affine_test p hn h x (hx _ (Ideal.subset_span (Set.mem_singleton _)))
  rw [vanishingIdeal_zeroLocus_eq_radical] at ht
  obtain ⟨m,hm⟩ := ht
  rw [Ideal.mem_span_singleton,mul_pow] at hm
  obtain ⟨f,hf⟩ := cancel_infinity (no_extra_factor hp) hm
  apply eq_zero_of_pow_eq_zero (n:=m)
  rw [← map_pow,hf,map_mul,hw v hv he _ rfl,zero_mul]

theorem affine_dense : close (affine '' (Set.univ : Set (J → ℂ))) = Set.univ := by
  refine Set.eq_univ_of_forall (fun w => ?_)
  intro x hx he p hp
  obtain ⟨⟨n,hn⟩,h⟩ := hp
  have ht : X none * p = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_zero]
    apply affine_test 0 hn (Set.Subset.trans (Set.image_mono (Set.subset_univ _)) h)
    simp [homogenize]
  rw [(mul_eq_zero.mp ht).resolve_left (X_ne_zero _),map_zero]

#print axioms no_extra_factor
#print axioms projective_hypersurface
#print axioms affine_dense
end SixBirdsBH.Limits.NativeDegree
