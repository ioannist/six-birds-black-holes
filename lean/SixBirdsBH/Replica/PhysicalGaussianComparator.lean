import SixBirdsBH.Replica.PhysicalSYKSource
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Nat.Choose.Cast

/-! Exact commuting Gaussian comparator for a nontrivial physical
cycle. Internal colours share their forward and conjugate coefficients.
Interaction colours retain both endpoints of the physical cut. -/
noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace SixBirdsBH.Replica

theorem gaussian_complex_linear_form {I : Type*} [Fintype I] (v : I → ℝ≥0) (c : I → ℂ) :
    (∫ g : I → ℝ, Complex.exp (∑ i, c i * g i) ∂Measure.pi (fun i => gaussianReal 0 (v i))) =
      Complex.exp (∑ i, (v i : ℝ) * (c i)^2 / 2) := by
  simp_rw [Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => Complex.exp (c i * x))]
  have h (i : I) :
      (∫ x : ℝ, Complex.exp (c i * x) ∂gaussianReal 0 (v i)) =
        Complex.exp ((v i : ℝ) * (c i)^2 / 2) := by
    change complexMGF id (gaussianReal 0 (v i)) (c i) = _
    rw [complexMGF_id_gaussianReal]
    simp
  simp_rw [h]

abbrev PhysicalGaussianColours (r : ℕ) := Fin r ⊕ Fin r ⊕ (Fin r × Fin r)

def physicalGaussianColourVariance {r : ℕ} (b1 b2 bV : ℝ≥0) : PhysicalGaussianColours r → ℝ≥0
  | .inl _ => b1
  | .inr (.inl _) => b2
  | .inr (.inr _) => bV

def physicalGaussianCycleCoeff {r : ℕ} (γ : Equiv.Perm (Fin r)) (β t : ℝ) :
    PhysicalGaussianColours r → ℂ
  | .inl _ => -(β : ℂ)
  | .inr (.inl _) => -(β : ℂ)
  | .inr (.inr (i,j)) =>
    let z := Complex.ofReal (β/2) + Complex.I * (t : ℂ)
    if i = j then -z else if i = γ j then -star z else 0

def physicalGaussianCycleMoment {r : ℕ} (γ : Equiv.Perm (Fin r)) (b1 b2 bV : ℝ≥0) (β t : ℝ) : ℂ :=
  let c := physicalGaussianCycleCoeff γ β t
  let v := physicalGaussianColourVariance (r := r) b1 b2 bV
  (∫ g : PhysicalGaussianColours r → ℝ, Complex.exp (∑ i, c i * g i)
    ∂Measure.pi (fun i => gaussianReal 0 (v i))) /
      Complex.exp ((r : ℂ)*((b1 : ℝ)+(b2 : ℝ)+(bV : ℝ))*(β : ℂ)^2/2)

/-- Every fixed-point-free physical cycle has the same normalized
Gaussian value at a given copy count. Its two interaction lists are
disjoint, while the internal fields use the same local colour twice. -/
theorem physical_gaussian_cycle_moment {r : ℕ} (γ : Equiv.Perm (Fin r)) (hγ : ∀ i, γ i ≠ i)
    (b1 b2 bV : ℝ≥0) (β t : ℝ) :
    physicalGaussianCycleMoment γ b1 b2 bV β t =
      (Complex.ofReal (Real.exp (-(bV : ℝ)*(β^2/4+t^2))))^r := by
  let z := Complex.ofReal (β/2) + Complex.I * (t : ℂ)
  have hsum (j : Fin r) :
      (∑ i : Fin r, (if i = j then -z else if i = γ j then -star z else 0)^2) =
        z^2 + (star z)^2 := by
    have hp (i : Fin r) : (if i = j then -z else if i = γ j then -star z else 0)^2 =
        (if i = j then z^2 else 0) + (if i = γ j then (star z)^2 else 0) := by
      split_ifs <;> simp_all [hγ j]
    simp_rw [hp]
    rw [Finset.sum_add_distrib]
    simp
  have hsum' (j : Fin r) :
      (∑ i : Fin r, ((bV : ℝ) : ℂ) * (if i = j then -z else if i = γ j then -star z else 0)^2/2) =
        ((bV : ℝ) : ℂ)*(z^2+(star z)^2)/2 := by
    rw [← Finset.sum_div, ← Finset.mul_sum, hsum]
  have hz : z^2 + (star z)^2 = 2 * (((β : ℂ)^2)/4-(t : ℂ)^2) := by
    have h : star z = Complex.ofReal (β/2) - Complex.I*(t : ℂ) := by simp [z, sub_eq_add_neg]
    rw [h]
    unfold z
    push_cast
    linear_combination (2*(t : ℂ)^2)*Complex.I_sq
  dsimp only [physicalGaussianCycleMoment]
  rw [gaussian_complex_linear_form, ← Complex.exp_sub, Complex.ofReal_exp, ← Complex.exp_nat_mul]
  apply congrArg Complex.exp
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [physicalGaussianColourVariance, physicalGaussianCycleCoeff]
  rw [Fintype.sum_prod_type_right]
  change _ + (_ + ∑ j : Fin r, ∑ i : Fin r, ((bV : ℝ) : ℂ) *
    (if i = j then -z else if i = γ j then -star z else 0)^2/2) - _ = _
  simp_rw [hsum', hz]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem physical_fin_rotate_nontrivial (r : ℕ) (i : Fin (r+2)) :
    finRotate (r+2) i ≠ i := by
  by_cases h : (i : ℕ) < r+1
  · rw [finRotate_of_lt h]
    intro he
    have hv := congrArg Fin.val he
    change (i : ℕ)+1 = i at hv
    omega
  · have hi : i = Fin.last (r+1) := Fin.ext (by simp only [Fin.val_last]; have := i.is_lt; omega)
    subst i
    rw [finRotate_last]
    intro he
    have hv := congrArg Fin.val he
    simp at hv

theorem physical_gaussian_forward_cycle (r : ℕ) (b1 b2 bV : ℝ≥0) (β t : ℝ) :
    physicalGaussianCycleMoment (finRotate (r+2)) b1 b2 bV β t =
      (Complex.ofReal (Real.exp (-(bV : ℝ)*(β^2/4+t^2))))^(r+2) :=
  physical_gaussian_cycle_moment _ (physical_fin_rotate_nontrivial r) _ _ _ _ _

def physicalSYKInteractionVariance (n m : ℕ) (Jhat : ℝ) : ℝ :=
  ∑ w : MajoranaSupport n 2 × MajoranaSupport m 2,
    physicalSYKVariance 0 Jhat (.inr (.inr w))

theorem physical_syk_interaction_variance (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (Jhat : ℝ) :
    physicalSYKInteractionVariance n m Jhat =
      Jhat^2/64*(1-1/((2*n : ℕ) : ℝ))*(1-1/((2*m : ℕ) : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [physicalSYKInteractionVariance, physicalSYKVariance, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_prod, majorana_support_card, Nat.cast_mul, Nat.cast_choose_two]
  push_cast
  field_simp [hn',hm']
  <;> ring

theorem physical_syk_max_word_variance {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (J Jhat : ℝ)
    (w : physicalSYKLabels n m) :
    physicalSYKVariance J Jhat w ≤ max (3*J^2/8) (Jhat^2/16) /
      ((min (2*n) (2*m) : ℕ) : ℝ)^4 := by
  let D := min (2*n) (2*m)
  let A := ((2*n : ℕ) : ℝ)
  let B := ((2*m : ℕ) : ℝ)
  have hD : 0 < (D : ℝ) := by
    change (0 : ℝ) < ((min (2*n) (2*m) : ℕ) : ℝ)
    exact_mod_cast lt_min (Nat.mul_pos (by decide : 0 < 2) hn) (Nat.mul_pos (by decide : 0 < 2) hm)
  have hA : (D : ℝ) ≤ A := by dsimp only [D,A]; exact_mod_cast min_le_left (2*n) (2*m)
  have hB : (D : ℝ) ≤ B := by dsimp only [D,B]; exact_mod_cast min_le_right (2*n) (2*m)
  have hAB : (D : ℝ)^4 ≤ (A*B)^2 := by
    rw [show (D : ℝ)^4 = ((D : ℝ)*(D : ℝ))^2 by ring]
    have h := mul_le_mul hA hB hD.le (hD.le.trans hA)
    exact pow_le_pow_left₀ (by positivity) h _
  rcases w with s | s | ⟨s,t⟩
  · change J^2*6/(16*A^4) ≤ max (3*J^2/8) (Jhat^2/16)/(D : ℝ)^4
    rw [show J^2*6/(16*A^4) = (3*J^2/8)/A^4 by ring]
    exact div_le_div₀ (by positivity) (le_max_left _ _) (pow_pos hD _)
      (pow_le_pow_left₀ hD.le hA _)
  · change J^2*6/(16*B^4) ≤ max (3*J^2/8) (Jhat^2/16)/(D : ℝ)^4
    rw [show J^2*6/(16*B^4) = (3*J^2/8)/B^4 by ring]
    exact div_le_div₀ (by positivity) (le_max_left _ _) (pow_pos hD _)
      (pow_le_pow_left₀ hD.le hB _)
  · change Jhat^2*4/(64*(A*B)^2) ≤ max (3*J^2/8) (Jhat^2/16)/(D : ℝ)^4
    rw [show Jhat^2*4/(64*(A*B)^2) = (Jhat^2/16)/(A*B)^2 by ring]
    exact div_le_div₀ (by positivity) (le_max_right _ _) (pow_pos hD _) hAB

#print axioms physical_gaussian_forward_cycle
#print axioms physical_syk_interaction_variance
#print axioms physical_syk_max_word_variance

end SixBirdsBH.Replica
