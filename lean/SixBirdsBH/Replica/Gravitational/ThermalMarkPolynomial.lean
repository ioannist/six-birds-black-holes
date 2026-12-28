import SixBirdsBH.Replica.Gravitational.ThermalMarkGrades

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The extra high power pays the entire region beyond the fixed interval.
Its degree is chosen before taking the source limit. -/
def Growth (f : ℝ → ℝ) : Prop := ∃ k : ℕ, ∀ x : ℝ, 32 ≤ x → |f x| ≤ (x/16)^k

theorem Growth.plus {f g : ℝ → ℝ} (hf : Growth f) (hg : Growth g) :
    Growth (fun x => f x + g x) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨k+j+1, fun x hx => ?_⟩
  have h : 1 ≤ x/16 := by linarith
  refine (abs_add_le _ _).trans ((add_le_add (hk x hx) (hj x hx)).trans ?_)
  rw [pow_succ]
  have hw := pow_le_pow_right₀ h (Nat.le_add_right k j)
  have ht := pow_le_pow_right₀ h (Nat.le_add_left j k)
  nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ x/16 by linarith)
    (pow_nonneg (show 0 ≤ x/16 by linarith) (k+j))]

theorem Growth.poly (p : Polynomial ℝ) : Growth (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.plus hq
  | monomial n a =>
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (|a| *16^n) (show (1:ℝ) < 2 by norm_num)
    refine ⟨k+n,fun x hx => ?_⟩
    have hh : 0 ≤ x := by linarith
    have hb := hk.le.trans (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ x/16 by linarith) k)
    dsimp only
    rw [Polynomial.eval_monomial,abs_mul,abs_pow,abs_of_nonneg hh,pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (show 0 ≤ (x/16)^n by positivity))
    rw [mul_assoc, ← mul_pow,show 16*(x/16) = x by ring]

def Envelope (p : Polynomial ℝ) (N : ℕ) (ε : ℝ) :=
  ∀ x : ℝ, 0 ≤ x → (√x - p.eval x)^2 ≤ ε^2 + ε^2 / 16^N * x^N

theorem envelope_exists (he : 0 < ε) : ∃ p N, Envelope p N ε := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 32 Real.sqrt
    continuous_sqrt.continuousOn ε he
  have hs : Growth Real.sqrt := by
    refine ⟨5, fun x hx => ?_⟩
    have h : 0 ≤ x := by linarith
    rw [abs_of_nonneg (sqrt_nonneg _),pow_succ]
    have hb := pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ x/16 by linarith) 4
    have hv : √x ≤ x := by nlinarith [sq_sqrt h]
    nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ x/16 by linarith)]
  obtain ⟨j,hj⟩ := hs.plus (Growth.poly (-p))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ε⁻¹ (show (1:ℝ) < 2 by norm_num)
  refine ⟨p,(k+j)*2,fun x hx => ?_⟩
  rcases le_total x 32 with h|h
  · have hq := hp x ⟨hx,h⟩
    rw [abs_sub_comm] at hq
    have hb := pow_le_pow_left₀ (abs_nonneg _) hq.le 2
    rw [sq_abs] at hb
    exact hb.trans (le_add_of_nonneg_right (by positivity))
  · have hh := hj x h
    simp only [Polynomial.eval_neg,← sub_eq_add_neg] at hh
    have hb := hk.le.trans (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ x/16 by linarith) k)
    have hu := mul_le_mul hb hh (abs_nonneg _) (by positivity)
    rw [← pow_add,inv_mul_le_iff₀ he] at hu
    have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs,mul_pow,← pow_mul,div_pow,← mul_div_assoc] at hv
    refine hv.trans ?_
    rw [mul_div_right_comm (ε^2)]
    exact le_add_of_nonneg_left (by positivity)

#print axioms Growth
#print axioms Growth.plus
#print axioms Growth.poly
#print axioms Envelope
#print axioms envelope_exists
end SixBirdsBH.Replica.Gravitational.ThermalMark
