import SixBirdsBH.Limits.EarlyClassical.Witness
import SixBirdsBH.Limits.EarlyClassical.Scalar

/-! UNCHECKED until focused receipt. Calibrate the actual binary cardinal
counts to the even original n=2r,c=r-1 source, retaining the c=1 p2=0 case. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.EarlyClassical
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.UniformNormalizerChannels

theorem four_power_sub_one_cast (h : ℕ) :
    ((4^h-1 : ℕ) : ℝ)=(4 : ℝ)^h-1 := by
  have hh : 1≤(4 : ℕ)^h := by
    have hp : 0<(4 : ℕ)^h := by positivity
    omega
  rw [Nat.cast_sub hh]
  norm_num

theorem four_power_half_cast (h : ℕ) (hh:0<h) :
    ((4^h/2 : ℕ) : ℝ)=(4 : ℝ)^h/2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  have he : 4^(k+1)/2=2*4^k := by rw [pow_succ]; omega
  rw [he]
  push_cast
  rw [pow_succ]
  ring

theorem four_power_half_sub_two_cast (h : ℕ) (hh:0<h) :
    ((4^h/2-2 : ℕ) : ℝ)=(4 : ℝ)^h/2-2 := by
  have hge : 2≤4^h/2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
    rw [pow_succ]
    have hp : 0<(4 : ℕ)^k := by positivity
    omega
  rw [Nat.cast_sub hge,four_power_half_cast h hh]
  norm_num

theorem even_scalar_dimensions (r : ℕ) (hr:2≤r) :
    (2 : ℝ)^(2*r-1)=(2 : ℝ)^(2*r)/2 ∧
    (4 : ℝ)^(r-1)=(2 : ℝ)^(2*r)/4 ∧
    (4 : ℝ)^(2*r)=((2 : ℝ)^(2*r))^2 ∧ 16≤(2 : ℝ)^(2*r) := by
  have h1 : (2 : ℝ)^(2*r)=(2 : ℝ)^(2*r-1)*2 := by
    conv_lhs => rw [show 2*r=(2*r-1)+1 by omega]
    rw [pow_succ]
  have hbase : (2 : ℝ)^(2*r)=(4 : ℝ)^r := by rw [pow_mul]; norm_num
  have h2 : (4 : ℝ)^r=(4 : ℝ)^(r-1)*4 := by
    conv_lhs => rw [show r=(r-1)+1 by omega]
    rw [pow_succ]
  refine ⟨by linarith,by rw [hbase,h2]; ring,?_,?_⟩
  · rw [show (4 : ℝ)=2^2 by norm_num,←pow_mul,←pow_mul]
    congr 1
    omega
  · have h : (2 : ℝ)^4≤(2 : ℝ)^(2*r) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h
    exact h

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

theorem witness_even_moments (z : Z) (A : Finset (EarlyWires Z)) (r : ℕ) (hr:2≤r)
    (hz:Fintype.card Z=2*r-1) (hA:A.card=r-1) :
    (∑C : PhysicalNormalizerChannel (EarlyWires Z),uniformChannelLaw.mass C*witnessCount A C)=
      firstScalar ((2 : ℝ)^(2*r)) ∧
    (∑C : PhysicalNormalizerChannel (EarlyWires Z),uniformChannelLaw.mass C*(witnessCount A C)^2)=
      secondScalar ((2 : ℝ)^(2*r)) := by
  have hw : Fintype.card (EarlyWires Z)=2*r := by
    simp only [EarlyWires,ClassicalWires,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,hz]
    omega
  obtain ⟨hM,hR,hD,hN⟩ := even_scalar_dimensions r hr
  constructor
  · rw [witness_count_mean z A,hz,hA,hw,four_power_sub_one_cast,four_power_sub_one_cast,hM,hR,hD]
    rfl
  · rw [witness_count_second z A,hz,hA,hw]
    simp only [Nat.cast_mul,four_power_sub_one_cast,
      four_power_half_sub_two_cast (r-1) (by omega),four_power_half_sub_two_cast (2*r) (by omega)]
    rw [hM,hR,hD]
    unfold secondScalar firstScalar
    ring

theorem actual_even_witness_lower (z : Z) (A : Finset (EarlyWires Z)) (r : ℕ) (hr:2≤r)
    (hz:Fintype.card Z=2*r-1) (hA:A.card=r-1) :
    (((2 : ℝ)^(2*r)-4)*((2 : ℝ)^(2*r)+2))/(9*(((2 : ℝ)^(2*r))^2-1))≤
      eventMass uniformChannelLaw (fun C=>0<witnessCount A C) := by
  obtain ⟨hm,hs⟩ := witness_even_moments z A r hr hz hA
  have hN := (even_scalar_dimensions r hr).2.2.2
  have hpos : 0<∑C : PhysicalNormalizerChannel (EarlyWires Z),
      uniformChannelLaw.mass C*(witnessCount A C)^2 := by
    rw [hs]
    exact secondScalar_positive _ hN
  have h := weighted_second_moment_lower uniformChannelLaw (witnessCount A)
    (fun C=>eventCount_nonneg (witnessEvent A) C) hpos
  rw [hm,hs,early_classical_scalar_ratio _ hN] at h
  exact h

#print axioms four_power_half_sub_two_cast
#print axioms even_scalar_dimensions
#print axioms witness_even_moments
#print axioms actual_even_witness_lower
end SixBirdsBH.Limits.EarlyClassical
