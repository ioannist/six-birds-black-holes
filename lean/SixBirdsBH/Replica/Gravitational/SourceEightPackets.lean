import SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame

/-! Literal boundary functions and interval normalization in the
eight-packet source, with zero-based packet labels. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceEightPackets
open MeasureTheory Set CanonicalPacketFrame

def centre (j : Fin 8) := 1 + ((j.val : ℝ) + 1/2)/8

def phi (j : Fin 8) (E : ℝ) :=
  if |E-centre j| < 1/16 then
    Real.exp (-1/(1-((E-centre j)/(1/16))^2)) else 0

def squareNorm (j : Fin 8) := ∫ E in Icc (1:ℝ) 2, disk E * (phi j E)^2

theorem coordinate (j : Fin 8) (E : ℝ) :
    scaled j E = (E-centre j)/(1/16) := by
  unfold scaled centre
  norm_num
  ring

theorem literal (j : Fin 8) (E : ℝ) : bump j E = phi j E := by
  have he : |E-centre j| < 1/16 ↔ 0 < 1-((E-centre j)/(1/16))^2 := by
    rw [sub_pos, sq_lt_one_iff_abs_lt_one,abs_div,abs_of_pos (by norm_num : (0:ℝ)<1/16),
      div_lt_iff₀ (by norm_num : (0:ℝ)<1/16),one_mul]
  rw [bump,coordinate,phi]
  by_cases h : |E-centre j| < 1/16
  · rw [if_pos h,expNegInvGlue,if_neg (he.mp h).not_ge,neg_div]
    simp only [one_div]
  · rw [if_neg h,expNegInvGlue.zero_of_nonpos (le_of_not_gt (mt he.mpr h))]

theorem inside (j : Fin 8) {E : ℝ} (h : E ∉ Icc (1:ℝ) 2) : phi j E = 0 := by
  rw [phi,if_neg]
  intro ht
  apply h
  have hn : (j.val : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hw := abs_lt.mp ht
  unfold centre at hw
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j.val]

theorem same_norm (j : Fin 8) : normalizer j = squareNorm j := by
  unfold normalizer squareNorm
  simp_rw [literal]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun E h => by
    simp [inside j h]).symm

theorem physical_amplitude (j : Fin 8) (E : ℝ) :
    amplitude j E = phi j E / Real.sqrt (squareNorm j) := by
  rw [amplitude,literal,same_norm]

/-- At three quarters of the specified half-width every row is live.
Immediately beyond the common endpoint it receives no weight. -/
theorem witness (j : Fin 8) :
    0 < amplitude j (centre j+3/64) ∧ amplitude j (centre j+1/16) = 0 := by
  rw [amplitude,amplitude,literal,literal]
  have h := normalizer_positive j
  simp only [phi,add_sub_cancel_left]
  norm_num
  positivity

#print axioms coordinate
#print axioms literal
#print axioms inside
#print axioms same_norm
#print axioms physical_amplitude
#print axioms witness

end SixBirdsBH.Replica.Gravitational.SourceEightPackets
