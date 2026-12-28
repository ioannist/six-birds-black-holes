import SixBirdsBH.Closure.Smoothness.TrainSynthesis

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

open Module
open scoped InnerProductSpace RealInnerProductSpace
variable {ι : Type*} [Fintype ι]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {v : ι → E} {C : ℝ}
open scoped InnerProductSpace
variable {k : ℕ} (L : E →ₗ[ℝ] (Fin k → ℝ)) (T : E →ₗ[ℝ] F)

def clean (i : Fin (finrank ℝ L.ker)) := ((stdOrthonormalBasis ℝ L.ker i : L.ker) : E)

theorem clean_zero (i : Fin (finrank ℝ L.ker)) : L (clean L i) = 0 :=
  (stdOrthonormalBasis ℝ L.ker i).property

theorem clean_orthogonal : Orthonormal ℝ (clean L) :=
  (stdOrthonormalBasis ℝ L.ker).orthonormal

theorem cost_rank :
    finrank ℝ (L.ker)ᗮ ≤ k ∧ finrank ℝ L.ker ≤ finrank ℝ E := by
  have he := L.ker.finrank_add_finrank_orthogonal
  have ht := L.finrank_range_add_finrank_ker
  have hb := L.range.finrank_le
  have hd : finrank ℝ (Fin k → ℝ) = k := by simp
  omega

theorem split_sq (x y : F) : ‖x+y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
  have h := sq_nonneg ‖x-y‖
  rw [norm_sub_sq_real] at h
  rw [norm_add_sq_real]
  linarith

theorem removed (ht : ∀ x : E, ‖x‖ = 1 → ‖T x‖^2 ≤ C) (hc : 0 ≤ C) :
    (∑ j, ‖T ((stdOrthonormalBasis ℝ (L.ker)ᗮ j : (L.ker)ᗮ) : E)‖^2) ≤ k*C := by
  have h₀ : (finrank ℝ (L.ker)ᗮ : ℝ) ≤ k := by exact_mod_cast (cost_rank L).1
  refine le_trans (Finset.sum_le_sum (g:=fun _ => C) (fun j _ =>
    ht _ ((stdOrthonormalBasis ℝ (L.ker)ᗮ).norm_eq_one j))) ?_
  simpa using mul_le_mul_of_nonneg_right h₀ hc

theorem retained (h : Gram v) (ht : ∀ x : E, ‖x‖ = 1 → ‖T x‖^2 ≤ C) (hc : 0 ≤ C) :
    (∑ i, ‖T (v i)‖^2) ≤ 4*(∑ j, ‖T (clean L j)‖^2) + 4*(k:ℝ)*C := by
  have hs (i : ι) : ‖T (v i)‖^2 ≤ 2*‖T (L.ker.starProjection (v i))‖^2 +
      2*‖T ((L.ker)ᗮ.starProjection (v i))‖^2 := by
    have hh := split_sq (T (L.ker.starProjection (v i))) (T ((L.ker)ᗮ.starProjection (v i)))
    rw [← map_add, Submodule.starProjection_add_starProjection_orthogonal] at hh
    exact hh
  have h₀ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hs i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h₀
  unfold clean
  linarith [h.frame.part T L.ker,h.frame.part T (L.ker)ᗮ,removed L T ht hc]

#print axioms clean_zero
#print axioms clean_orthogonal
#print axioms cost_rank
#print axioms split_sq
#print axioms removed
#print axioms retained
end SixBirdsBH.Closure.Smoothness.CompactReader
