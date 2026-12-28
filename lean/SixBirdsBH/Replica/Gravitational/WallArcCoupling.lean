import SixBirdsBH.Replica.Gravitational.WallArcPartition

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

def sample (X : Fin D → ℝ) (f : ℝ → ℝ) := (D:ℝ)⁻¹ * ∑ i, f (X i)
def delta (X : Fin D → ℝ) (f : ℝ → ℝ) := sample X f - ∫ x, f x ∂(qLaw hl : Measure ℝ)
def cost (X : Fin D → ℝ) :=
  (D:ℝ)⁻¹ * ((∑ i, |X i - classicalLocation hl i|) + 2 * bohrRawRadius lam)

def Lip (b K : ℝ) (f : ℝ → ℝ) :=
  ∀ x, |x| ≤ b → ∀ y, |y| ≤ b → |f x-f y| ≤ K*|x-y|

theorem positive_cost : 0 ≤ cost hl X := by
  have ha := (bohr_raw_radius_lt_wall hl).1
  unfold cost;positivity

include hl in
theorem raw_nonneg (x : ℝ) : 0 ≤ bohrRawQDensity lam x := by
  rcases lt_or_ge |x| (bohrRawRadius lam) with hx|hx
  · exact ((bohr_raw_q_density_support hl).1.mpr hx).le
  · rw [(bohr_raw_q_density_support hl).2 hx]

theorem local_price (hf : Continuous f) (i : Fin D) (z : ℝ)
    (hp : ∀ x ∈ Icc (cut hl hd i.val) (cut hl hd (i.val+1)), |z-f x| ≤ C) :
    |(D:ℝ)⁻¹ * z - cell hl hd f i| ≤ (D:ℝ)⁻¹ * C := by
  have hc := density_cont hl
  have cp (c : ℝ) : Continuous (fun x => c*bohrRawQDensity lam x) := continuous_const.mul hc
  have cf : Continuous (fun x => f x*bohrRawQDensity lam x) := hf.mul hc
  have csub : Continuous (fun x => z*bohrRawQDensity lam x - f x*bohrRawQDensity lam x) :=
    (cp z).sub cf
  obtain ⟨hl',he⟩ := adjacent hl hd i
  rw [cell,←he,mul_comm _ z,mul_comm _ C,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub
      ((cp z).intervalIntegrable _ _)
      (cf.intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs hl'.le).trans
    (intervalIntegral.integral_mono_on hl'.le
      (csub.abs.intervalIntegrable _ _)
      ((cp C).intervalIntegrable _ _) ?_)
  intro x hx
  rw [←sub_mul,abs_mul,abs_of_nonneg (raw_nonneg hl x)]
  exact mul_le_mul_of_nonneg_right (hp _ hx) (raw_nonneg hl x)

include hd in
theorem transport (hab : bohrRawRadius lam ≤ b) (hX : ∀ i, |X i| ≤ b)
    (hf : Continuous f) (hk : 0 ≤ K) (hp : Lip b K f) :
    |delta hl X f| ≤ K * cost hl X := by
  rw [delta,sample,←cells hl hd hf,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => local_price hl hd hf i (f (X i))
      (C := K*(|X i - classicalLocation hl i| + width hl hd i)) ?_)).trans_eq ?_)
  · intro x hx
    obtain ⟨hm,he⟩ := on_cell hl hd i hx
    exact (hp _ (hX i) x (hm.trans hab)).trans
      (mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans (add_le_add le_rfl he)) hk)
  · rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_add_distrib,widths,cost]
    ring

#print axioms sample
#print axioms delta
#print axioms cost
#print axioms Lip
#print axioms positive_cost
#print axioms raw_nonneg
#print axioms local_price
#print axioms transport
end SixBirdsBH.Replica.Gravitational.WallInverse
