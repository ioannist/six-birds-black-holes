import SixBirdsBH.Limits.NativeNearestGrid
import SixBirdsBH.Evaporation.EntropyBounds
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Floor

/-! No exact nearest-up tie for a native cut. Rather than transporting
a whole circuit to another law, retain the sum of squares for a Hermitian
density. Its image under √2 ↦ -√2 is nonnegative. At any midpoint a
positive integer power times a power of two would instead equal √2.
All entries may have arbitrary rational denominators. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.NativePurityCone
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Limits.NativeNearestGrid
open Filter Topology
open scoped Matrix

def value (a b : ℚ) : ℝ := (a:ℝ) + (b:ℝ) * Real.sqrt 2

theorem product (a b c d : ℚ) :
    value (a*c + 2*b*d) (a*d+b*c) = value a b * value c d := by
  unfold value
  push_cast
  linear_combination - (↑b * ↑d : ℝ) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

def quadratic : Subring ℝ where
  carrier := {x | ∃ a b : ℚ, x = value a b}
  zero_mem' := ⟨0,0,by simp [value]⟩
  one_mem' := ⟨1,0,by simp [value]⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by unfold value; push_cast; ring⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by unfold value; push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a*c+2*b*d,a*d+b*c,(product a b c d).symm⟩

/-- Only the sign of the conjugate is required. -/
def cone : Subsemiring ℝ where
  carrier := {x | ∃ a b : ℚ, x = value a b ∧ 0 ≤ value a (-b)}
  zero_mem' := ⟨0,0,by simp [value]⟩
  one_mem' := ⟨1,0,by simp [value]⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl,hb⟩ ⟨c,d,rfl,hd⟩
    refine ⟨a+c,b+d,by unfold value; push_cast; ring,?_⟩
    convert add_nonneg hb hd using 1
    unfold value
    push_cast
    ring
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl,hb⟩ ⟨c,d,rfl,hd⟩
    refine ⟨a*c+2*b*d,a*d+b*c,(product a b c d).symm,?_⟩
    have h := mul_nonneg hb hd
    rw [← product] at h
    convert h using 2 <;> ring

theorem square_mem {x : ℝ} (hx : x ∈ quadratic) : x^2 ∈ cone := by
  obtain ⟨a,b,rfl⟩ := hx
  refine ⟨a*a + 2*b*b, a*b + b*a, by rw [product,pow_two], ?_⟩
  have h := sq_nonneg (value a (-b))
  rw [pow_two, ← product] at h
  convert h using 2 <;> ring

theorem sqrt_two_outside : Real.sqrt 2 ∉ cone := by
  rintro ⟨a,b,h,hb⟩
  have h1 : (1:ℚ) - b = 0 := by
    by_contra hn
    apply irrational_sqrt_two.ne_rat (a/(1-b))
    rw [Rat.cast_div, eq_div_iff (by exact_mod_cast hn : ((1-b:ℚ):ℝ) ≠ 0)]
    unfold value at h
    push_cast
    linarith
  have he := sub_eq_zero.mp h1
  subst b
  simp [value] at h hb
  rw [h, Rat.cast_zero] at hb
  linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)]

def entries : Subring ℂ where
  carrier := {z | z.re ∈ quadratic ∧ z.im ∈ quadratic}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨quadratic.add_mem ha hb,quadratic.add_mem ha' hb'⟩
  neg_mem' := by
    rintro a ⟨ha,ha'⟩
    exact ⟨quadratic.neg_mem ha,quadratic.neg_mem ha'⟩
  mul_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨quadratic.sub_mem (quadratic.mul_mem ha hb) (quadratic.mul_mem ha' hb'),
      quadratic.add_mem (quadratic.mul_mem ha hb') (quadratic.mul_mem ha' hb)⟩

theorem rational (q : ℚ) : (q:ℂ) ∈ entries := by
  have hq : (q:ℝ) ∈ quadratic := ⟨q,0,by simp [value]⟩
  exact ⟨by simpa using hq, by simp⟩

theorem star_mem {z : ℂ} (h : z ∈ entries) : star z ∈ entries :=
  ⟨h.1, quadratic.neg_mem h.2⟩

def Native {I : Type*} (A : Matrix I I ℂ) : Prop := ∀ i j, A i j ∈ entries

theorem purity_in_cone {I : Type*} [Fintype I] [DecidableEq I] (ρ : Density I)
    (h : Native ρ.matrix) : purity ρ ∈ cone := by
  unfold purity
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply cone.sum_mem
  intro i _
  apply cone.sum_mem
  intro j _
  have hs : ρ.matrix j i = star (ρ.matrix i j) :=
    (congrFun (congrFun ρ.positive.1.eq j) i).symm
  rw [hs, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add, ← pow_two, ← pow_two]
  exact cone.add_mem (square_mem (h i j).1) (square_mem (h i j).2)

def bits (p : ℝ) := -Real.log p / Real.log 2
def bin (r : ℕ) (p : ℝ) := nearestGridIndex r (bits p)

theorem no_midpoint {p : ℝ} (hp : 0 < p) (hc : p ∈ cone) (r k : ℕ) :
    (r:ℝ) * bits p ≠ (k:ℝ) + 1/2 := by
  intro h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [bits, ← mul_div_assoc, div_eq_iff hl.ne'] at h
  have he : p^r * (2:ℝ)^(k+1) = Real.sqrt 2 := by
    apply Real.log_injOn_pos (by rw [Set.mem_Ioi]; positivity) (by rw [Set.mem_Ioi]; positivity)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_sqrt (by norm_num)]
    push_cast
    linarith
  exact sqrt_two_outside (he ▸ cone.mul_mem (cone.pow_mem hc r)
    (cone.pow_mem (show (2:ℝ) ∈ cone from by norm_num) (k+1)))

/-- Every midpoint, including the first one beyond the nominal cut size,
is excluded. The comparison value can be from a larger field space. -/
theorem local_margin {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) (hc : p ∈ cone) (r : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x-p| < δ → bin r x = bin r p := by
  let f (x : ℝ) := (r:ℝ) * bits x + 1/2
  have h0 : 0 ≤ bits p := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.le hu))
    (Real.log_nonneg (by norm_num))
  have hpos : 0 < f p := by unfold f; positivity
  have hn : (⌊f p⌋₊ : ℝ) < f p := by
    refine lt_of_le_of_ne (Nat.floor_le hpos.le) ?_
    intro h
    generalize he : ⌊f p⌋₊ = n at h
    cases n with
    | zero => norm_num at h; linarith
    | succ k =>
      apply no_midpoint hp hc r k
      unfold f at h
      push_cast at h
      linarith
  have hf : ContinuousAt f p := by
    unfold f bits
    fun_prop (disch := positivity)
  have he := hf.eventually (Ioo_mem_nhds hn (Nat.lt_floor_add_one (f p)))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ,hδ,fun x hx => ?_⟩
  have ht := hd (y := x) (by rwa [Real.dist_eq])
  exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) ht.1.le)).mpr ⟨ht.1.le,ht.2⟩

#print axioms sqrt_two_outside
#print axioms purity_in_cone
#print axioms no_midpoint
#print axioms local_margin

end SixBirdsBH.Replica.Gravitational.NativePurityCone
