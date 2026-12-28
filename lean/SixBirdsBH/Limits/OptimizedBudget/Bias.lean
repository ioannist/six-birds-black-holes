import SixBirdsBH.Limits.EarlyClassical.Counts
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite symplectic Walsh bias for arbitrary sets of actual Pauli labels.
No random-image independence or desired counting estimate is a premise. -/
noncomputable section
open scoped BigOperators CharTwo
namespace SixBirdsBH.Limits.OptimizedBudget
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Limits.EarlyClassical
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The actual real additive character of the binary symplectic pairing. -/
def walsh (a b : BinaryLabel W) : ℝ := if labelPairing a b=0 then 1 else -1

private theorem label_add_self (a : BinaryLabel W) : a+a=0 := by
  apply Prod.ext <;> funext w <;> exact CharTwo.add_self_eq_zero _

private theorem label_add_eq_zero (a b : BinaryLabel W) : a+b=0 ↔ a=b := by
  constructor
  · intro h
    have hh := congrArg (fun x : BinaryLabel W => x+b) h
    simpa only [add_assoc,label_add_self,add_zero,zero_add] using hh
  · rintro rfl
    exact label_add_self _

theorem walsh_add (a b x : BinaryLabel W) :
    walsh (a+b) x=walsh a x*walsh b x := by
  have h11 : (1 : ZMod 2)+1=0 := by decide
  rcases binary_scalar_zero_or_one (labelPairing a x) with ha|ha <;>
    rcases binary_scalar_zero_or_one (labelPairing b x) with hb|hb <;>
    simp [walsh,map_add,LinearMap.add_apply,ha,hb,h11]

private theorem walsh_symm (a b : BinaryLabel W) : walsh a b=walsh b a := by
  rw [walsh,walsh,pairing_symm]

/-- Nonzero characters cancel by translation by an actual pairing mate. -/
theorem walsh_sum (a : BinaryLabel W) :
    (∑ x : BinaryLabel W,walsh a x)=if a=0 then (Fintype.card (BinaryLabel W) : ℝ) else 0 := by
  classical
  by_cases ha:a=0
  · subst a
    simp [walsh]
  · obtain ⟨v,hv⟩ := nonzero_label_mate a ha
    have hshift (x : BinaryLabel W) : walsh a (x+v)= -walsh a x := by
      rw [walsh_symm,walsh_add,walsh_symm x a,walsh_symm v a]
      simp [walsh,hv]
    have h := Equiv.sum_comp (Equiv.addRight v) (fun x : BinaryLabel W => walsh a x)
    change (∑ x : BinaryLabel W, walsh a (x + v)) = ∑ x : BinaryLabel W, walsh a x at h
    simp_rw [hshift] at h
    rw [Finset.sum_neg_distrib] at h
    simp only [if_neg ha]
    linarith

/-- Full label-space orthogonality, including the zero label and empty W. -/
theorem walsh_orthogonality (a b : BinaryLabel W) :
    (∑ x : BinaryLabel W,walsh a x*walsh b x)=
      if a=b then (Fintype.card (BinaryLabel W) : ℝ) else 0 := by
  simp_rw [←walsh_add]
  rw [walsh_sum]
  simp only [label_add_eq_zero]

def walshBias (B : Finset (BinaryLabel W)) : ℝ := ∑ a∈B,∑ b∈B,walsh a b

/-- This is the finite character energy identity, not quantum-state Parseval
with an assumed density or fitted coefficient family. -/
theorem walsh_energy (B : Finset (BinaryLabel W)) :
    (∑ x : BinaryLabel W,(∑ a∈B,walsh a x)^2)=
      (B.card : ℝ)*(Fintype.card (BinaryLabel W) : ℝ) := by
  classical
  calc
    _=(∑ a∈B,∑ b∈B,∑ x : BinaryLabel W,walsh a x*walsh b x) := by
      simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_comm
    _=(∑ a∈B,∑ b∈B,if a=b then (Fintype.card (BinaryLabel W) : ℝ) else 0) := by
      simp_rw [walsh_orthogonality]
    _=_ := by simp

theorem walsh_bias_bound (B : Finset (BinaryLabel W)) :
    |walshBias B| ≤ (2 : ℝ)^Fintype.card W*(B.card : ℝ) := by
  classical
  let f : BinaryLabel W→ℝ := fun x => ∑ a∈B,walsh a x
  have hc : (∑ x∈B,f x)^2 ≤ (B.card : ℝ)*(∑ x∈B,(f x)^2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) f
  have hs : (∑ x∈B,(f x)^2) ≤ ∑ x : BinaryLabel W,(f x)^2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun x => sq_nonneg (f x))
  have he := walsh_energy B
  have hb : 0≤(B.card : ℝ) := Nat.cast_nonneg _
  have hm := hc.trans (mul_le_mul_of_nonneg_left hs hb)
  have hswap : (∑ x∈B,f x)=walshBias B := by
    unfold f walshBias
    exact Finset.sum_comm
  rw [hswap] at hm
  change (walshBias B)^2 ≤ (B.card : ℝ)*(∑ x : BinaryLabel W,(∑ a∈B,walsh a x)^2) at hm
  rw [he,binary_label_card] at hm
  push_cast at hm
  have hpow : ((2 : ℝ)^Fintype.card W)^2=(4 : ℝ)^Fintype.card W := by
    rw [pow_two,←mul_pow]
    norm_num
  have hnonneg : 0≤(2 : ℝ)^Fintype.card W*(B.card : ℝ) := by positivity
  have hsq : |walshBias B|^2 ≤ ((2 : ℝ)^Fintype.card W*(B.card : ℝ))^2 := by
    rw [sq_abs,mul_pow,hpow]
    nlinarith
  nlinarith [abs_nonneg (walshBias B)]

/-- Ordered DISTINCT commuting pairs; zero-label exclusion is a later input
when this count is identified with the actual noncentral pair orbit. -/
def commutingCount (B : Finset (BinaryLabel W)) : ℝ :=
  ∑ a∈B,∑ b∈B,if a≠b ∧ labelPairing a b=0 then 1 else 0

theorem commuting_count_identity (B : Finset (BinaryLabel W)) :
    commutingCount B=((B.card : ℝ)^2+walshBias B)/2-(B.card : ℝ) := by
  classical
  have he (a b : BinaryLabel W) :
      (if a≠b ∧ labelPairing a b=0 then (1 : ℝ) else 0)=
        (1+walsh a b)/2-(if a=b then 1 else 0) := by
    by_cases hab:a=b
    · subst b
      simp [walsh]
    · by_cases hp:labelPairing a b=0 <;> simp [walsh,hab,hp] <;> norm_num
  unfold commutingCount
  simp only [he,Finset.sum_sub_distrib,Finset.sum_div,Finset.sum_add_distrib]
  simp [walshBias,add_div,Finset.sum_add_distrib,Finset.sum_div,pow_two] <;> ring

theorem commuting_count_upper (B : Finset (BinaryLabel W)) :
    commutingCount B ≤ (B.card : ℝ)^2/2+
      ((2 : ℝ)^Fintype.card W-2)*(B.card : ℝ)/2 := by
  rw [commuting_count_identity]
  have h := (abs_le.mp (walsh_bias_bound B)).2
  linarith

/-- Internally commuting families are small by the SAME earned bias bound. -/
theorem commuting_card_le (B : Finset (BinaryLabel W))
    (hcomm:∀a∈B,∀b∈B,labelPairing a b=0) :
    (B.card : ℝ) ≤ (2 : ℝ)^Fintype.card W := by
  classical
  have he : walshBias B=(B.card : ℝ)^2 := by
    unfold walshBias
    have hh : ∀a∈B,∀b∈B,walsh a b=1 := by
      intro a ha b hb
      simp [walsh,hcomm a ha b hb]
    calc
      (∑ a∈B,∑ b∈B,walsh a b)=(∑ a∈B,∑ b∈B,(1 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        exact hh a ha b hb
      _=(B.card : ℝ)^2 := by simp [pow_two]
  have h := walsh_bias_bound B
  rw [he,abs_of_nonneg (sq_nonneg _)] at h
  have hb : 0≤(B.card : ℝ) := Nat.cast_nonneg _
  by_cases hz:B.card=0
  · simp [hz]
  · have hp : 0<(B.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    nlinarith

end SixBirdsBH.Limits.OptimizedBudget
