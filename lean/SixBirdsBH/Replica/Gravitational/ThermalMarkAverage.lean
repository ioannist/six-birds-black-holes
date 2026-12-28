import SixBirdsBH.Replica.Gravitational.ThermalMarkLadder

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {N : ℕ}
namespace Bands
variable (b : Bands H) {x y : H}

def trial (N : ℕ) := (N:ℝ)⁻¹ • ∑ i ∈ Finset.range N, b.partialSum i

theorem trial_mem (N : ℕ) : b.trial N ∈ b.cap (2*N) :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun i hi => b.at_sum (Finset.mem_range.mp hi).le))

theorem trial_norm (h : b.Flat (2*N) δ) (hp : Tiny N δ) (hn : 0 < N) : ‖b.trial N‖ ≤ 2*N := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [trial,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ hn']
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← Finset.card_range N,← Finset.sum_const,Finset.card_range]
  apply Finset.sum_le_sum
  intro i hi
  have lt := (Finset.mem_range.mp hi).le
  exact (b.sum_le h hp lt).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lt) (by norm_num))

theorem trial_error (h : b.Flat (2*N) δ) (hp : Tiny N δ) (hn : 0 < N) :
    ‖b.e - b.S (b.trial N)‖ ≤ 2*N*δ + 2/√(N:ℝ) := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have he : ‖∑ i ∈ Finset.range N, b.even i‖ ≤ 2*√(N:ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [squares b.even (fun i j ne => b.perp (by omega) (b.at_even i) (b.at_even j)),
      mul_pow,sq_sqrt hn'.le]
    apply (Finset.sum_le_sum (g := fun _ => (2:ℝ)^2) (fun i hi =>
      pow_le_pow_left₀ (norm_nonneg _) (b.even_le h hp (Finset.mem_range.mp hi).le) 2)).trans
    simp [mul_comm]
  let w i := b.e - b.S (b.partialSum i) - b.even i
  have hw : ‖∑ i ∈ Finset.range N, w i‖ ≤ (N:ℝ) * (2*N*δ) := by
    have hδ := hp.1
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (g := fun _ => 2*(N:ℝ)*δ) ?_).trans
    · simp
    intro i hi
    have le := (Finset.mem_range.mp hi).le
    exact (b.telescope h hp le).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by norm_num)) hδ)
  have heq : b.e - b.S (b.trial N) =
      (N:ℝ)⁻¹ • ((∑ i ∈ Finset.range N, w i) + ∑ i ∈ Finset.range N, b.even i) := by
    simp only [w,Finset.sum_sub_distrib,sub_add_cancel,Finset.sum_const,Finset.card_range,
      ← map_sum,trial,LinearMap.map_smul_of_tower,smul_sub,← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ hn'.ne']
  rw [heq,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ hn']
  apply (norm_add_le _ _).trans
  apply (add_le_add hw he).trans
  rw [mul_add]
  have hs : √(N:ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn').ne'
  apply le_of_eq
  congr 1
  field_simp
  nlinarith [sq_sqrt hn'.le]
end Bands

#print axioms Bands.trial
#print axioms Bands.trial_mem
#print axioms Bands.trial_norm
#print axioms Bands.trial_error
end SixBirdsBH.Replica.Gravitational.ThermalMark
