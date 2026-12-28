import SixBirdsBH.Limits.NativeEscapeGenerators
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-! A rational path may have poles. All equality tests retain an explicit
pole-free domain, including the point to which the test is extended. -/
noncomputable section
namespace SixBirdsBH.Limits.NativeEscapeCurves
open Matrix Polynomial NativeEscapeSemisimple

def Regular (S : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ p q : Polynomial ℂ, ∀ t ∈ S, q.eval t ≠ 0 ∧ p.eval t = q.eval t * f t

namespace Regular
variable {S : Set ℂ} {f g : ℂ → ℂ}
theorem const (a : ℂ) : Regular S (fun _ => a) :=
  ⟨C a,1,fun t _ => by simp⟩

theorem param : Regular S (fun t => t) :=
  ⟨X,1,fun t _ => by simp⟩

theorem add (h : Regular S f) (k : Regular S g) : Regular S (fun t => f t + g t) := by
  obtain ⟨p,q,hp⟩ := h
  obtain ⟨a,b,ha⟩ := k
  refine ⟨p*b + a*q,q*b,fun t ht => ?_⟩
  simp only [eval_mul,eval_add,(hp t ht).2,(ha t ht).2]
  exact ⟨mul_ne_zero (hp t ht).1 (ha t ht).1, by ring⟩

theorem mul (h : Regular S f) (k : Regular S g) : Regular S (fun t => f t * g t) := by
  obtain ⟨p,q,hp⟩ := h
  obtain ⟨a,b,ha⟩ := k
  refine ⟨p*a,q*b,fun t ht => ?_⟩
  simp only [eval_mul,(hp t ht).2,(ha t ht).2]
  exact ⟨mul_ne_zero (hp t ht).1 (ha t ht).1, by ring⟩

theorem neg (h : Regular S f) : Regular S (fun t => -f t) := by
  simpa only [neg_one_mul] using (const (-1)).mul h

theorem sub (h : Regular S f) (k : Regular S g) : Regular S (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem inv (h : Regular S f) (hn : ∀ t ∈ S, f t ≠ 0) : Regular S (fun t => (f t)⁻¹) := by
  obtain ⟨p,q,hp⟩ := h
  refine ⟨q,p,fun t ht => ?_⟩
  rw [(hp t ht).2, mul_inv_cancel_right₀ (hn t ht)]
  exact ⟨mul_ne_zero (hp t ht).1 (hn t ht),rfl⟩

theorem divConst (h : Regular S f) (c : ℂ) : Regular S (fun t => f t / c) := by
  simpa only [div_eq_mul_inv] using h.mul (const c⁻¹)

theorem sum {J : Type*} (s : Finset J) (a : J → ℂ → ℂ) (ha : ∀ j, Regular S (a j)) :
    Regular S (fun t => ∑ j ∈ s, a j t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (S:=S) 0)
  | @insert j s hj ih => simpa only [Finset.sum_insert hj] using (ha j).add ih

theorem poly {J : Type*} (p : MvPolynomial J ℂ) {a : ℂ → J → ℂ}
    (h : ∀ j, Regular S (fun t => a t j)) :
    Regular S (fun t => MvPolynomial.eval (a t) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using (const (S:=S) c)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,MvPolynomial.eval_X] using hp.mul (h i)

theorem vanish (h : Regular S f) {T : Set ℂ} (ht : T.Infinite) (hs : T ⊆ S)
    (hz : ∀ t ∈ T, f t = 0) : ∀ u ∈ S, f u = 0 := by
  obtain ⟨p,q,hp⟩ := h
  have he : p = 0 := Polynomial.eq_of_infinite_eval_eq p 0 (ht.mono (by
    intro t hT
    exact (hp t (hs hT)).2.trans (by simp [hz t hT])))
  intro u hu
  have hm := (hp u hu).2.symm
  rw [he,eval_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_left (hp u hu).1

theorem propagate (h : Regular Set.univ f) (k : Regular Set.univ g)
    (hm : ∀ t, f t * g t = 0) (h0 : f 0 ≠ 0) (u : ℂ) : g u = 0 := by
  obtain ⟨p,q,hp⟩ := h
  obtain ⟨a,b,ha⟩ := k
  have he : p * a = 0 := Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono (by
    intro t ht
    change (p * a).eval t = _
    rw [eval_mul, (hp t ht).2, (ha t ht).2, mul_mul_mul_comm, hm, mul_zero, eval_zero]))
  have hn : p ≠ 0 := by
    intro h
    have e := (hp 0 trivial).2.symm
    rw [h,eval_zero] at e
    exact mul_ne_zero (hp 0 trivial).1 h0 e
  have hu := (ha u trivial).2.symm
  rw [(mul_eq_zero.mp he).resolve_left hn,eval_zero] at hu
  exact (mul_eq_zero.mp hu).resolve_left (ha u trivial).1

end Regular

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set ℂ}
def Path (S : Set ℂ) (A : ℂ → SLc ι) : Prop :=
  (∀ i j, Regular S (fun t => (A t).val i j)) ∧
  (∀ i j, Regular S (fun t => ((A t)⁻¹).val i j))

theorem Path.const (B : SLc ι) : Path S (fun _ => B) :=
  ⟨fun _ _ => Regular.const _, fun _ _ => Regular.const _⟩

theorem Path.shearPath {i j : ι} (h : i ≠ j) {f : ℂ → ℂ} (hf : Regular S f) :
    Path S (fun t => shear h (f t)) := by
  have e {g : ℂ → ℂ} (hg : Regular S g) (a b : ι) :
      Regular S (fun t => (shear h (g t)).val a b) := by
    change Regular S (fun t => transvection i j (g t) a b)
    simp only [transvection, add_apply, single_apply]
    by_cases hab : i = a ∧ j = b
    · simp only [if_pos hab]
      exact (Regular.const _).add hg
    · simp only [if_neg hab]
      exact Regular.const _
  exact ⟨e hf, fun a b => by simpa only [shear_inv] using e hf.neg a b⟩

theorem Path.mul {A B : ℂ → SLc ι} (h : Path S A) (k : Path S B) :
    Path S (fun t => A t * B t) := by
  constructor
  · intro i j
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    exact Regular.sum _ (fun l t => (A t).val i l * (B t).val l j)
      (fun l => (h.1 i l).mul (k.1 l j))
  · intro i j
    simp only [_root_.mul_inv_rev, SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    exact Regular.sum _ (fun l t => ((B t)⁻¹).val i l * ((A t)⁻¹).val l j)
      (fun l => (k.2 i l).mul (h.2 l j))

#print axioms Regular.vanish
#print axioms Regular.propagate
#print axioms Path.mul
end SixBirdsBH.Limits.NativeEscapeCurves
