import SixBirdsBH.Replica.Gravitational.WallRankTail

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)

def cube (n : ℕ) := (n:ℝ)^(1/3:ℝ)
def weight (n : ℕ) := (n:ℝ)^(-(2/3):ℝ)

theorem cube_nonneg (n : ℕ) : 0 ≤ cube n := by unfold cube;positivity
theorem cube_pow (n : ℕ) : (cube n)^3 = n := by
  rw [cube,←rpow_mul_natCast (Nat.cast_nonneg _),show (1/3:ℝ)*(3:ℕ) = 1 by norm_num,rpow_one]

theorem step_price (n : ℕ) : weight (n+1) ≤ 3*(cube (n+1)-cube n) := by
  let u := cube (n+1)
  let v := cube n
  have hp : 0 < u := by unfold u cube;positivity
  have hv : 0 ≤ v := cube_nonneg _
  have hx : v ≤ u :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast n.le_succ) (by norm_num)
  have he : u^3-v^3 = 1 := by unfold u v;rw [cube_pow,cube_pow];push_cast;ring
  have hm : u^2+u*v+v^2 ≤ 3*u^2 := by nlinarith
  have hf : 1 ≤ 3*(u-v)*u^2 := calc
    1 = (u-v)*(u^2+u*v+v^2) := by linear_combination -he
    _ ≤ _ := (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hx)).trans_eq (by ring)
  have hi : weight (n+1) = 1/u^2 := by
    unfold u cube weight
    rw [←rpow_mul_natCast (Nat.cast_nonneg _),show (1/3:ℝ)*(2:ℕ) = 2/3 by norm_num,
      rpow_neg (Nat.cast_nonneg _),one_div]
  rw [hi]
  exact (div_le_iff₀ (by positivity)).mpr hf

theorem forward (d : ℕ) : ∑ i : Fin d, weight (i.val+1) ≤ 3*cube d := by
  rw [Fin.sum_univ_eq_sum_range (fun n => weight (n+1))]
  refine (Finset.sum_le_sum (s := Finset.range d) fun i _ => step_price i).trans ?_
  rw [←Finset.mul_sum,Finset.sum_range_sub]
  linarith [cube_nonneg 0]

theorem ranked (d : ℕ) : ∑ i : Fin d, weight (rankNumber i) ≤ 6*cube d := by
  have he (i : Fin d) : weight (rankNumber i) ≤ weight (i.val+1) + weight (i.rev.val+1) := by
    have hr : d+1-(i.val+1) = i.rev.val+1 := by rw [Fin.val_rev];omega
    rw [rankNumber,hr]
    rcases min_choice (i.val+1) (i.rev.val+1) with h|h
    · rw [h];exact le_add_of_nonneg_right (by unfold weight;positivity)
    · rw [h];exact le_add_of_nonneg_left (by unfold weight;positivity)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  rw [Finset.sum_add_distrib] at ht
  have hs : ∑ i : Fin d, weight (i.rev.val+1) = ∑ i : Fin d, weight (i.val+1) :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin d => weight (i.val+1))
  linarith [forward d]

#print axioms cube
#print axioms weight
#print axioms cube_nonneg
#print axioms cube_pow
#print axioms step_price
#print axioms forward
#print axioms ranked
end SixBirdsBH.Replica.Gravitational.WallInverse
