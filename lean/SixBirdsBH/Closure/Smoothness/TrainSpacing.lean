import SixBirdsBH.Closure.Smoothness.TrainRows
import Mathlib.Analysis.PSeries

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

def decay (i : ℤ) := 1/(i:ℝ)^4
def zeta := ∑' i : ℤ, decay i

theorem decay_nn (i : ℤ) : 0 ≤ decay i := by
  unfold decay
  positivity

theorem integer (n j : ℕ) :
    ∑ i : Fin n, decay ((i.val:ℤ)-j) ≤ zeta := by
  have hi : Function.Injective (fun i : Fin n => (i.val:ℤ)-j) := by
    intro x y he
    dsimp at he
    exact Fin.ext (by omega)
  have he : Summable decay := Real.summable_one_div_int_pow.mpr (by decide)
  simpa only [tsum_fintype,Function.comp_apply] using tsum_comp_le_tsum_of_inj he decay_nn hi

theorem spacing (K : ℝ) :
    ∀ᶠ P : ℝ in atTop, 10 ≤ P ∧ K/P^4*zeta ≤ 1/4 := by
  filter_upwards [eventually_ge_atTop (10:ℝ),eventually_ge_atTop (4*K*zeta)] with P hp hs
  have h : 0 < P := by linarith
  have hh : P ≤ P^4 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ P by linarith) (show (1:ℕ) ≤ 4 by decide)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact ⟨hp,by linarith⟩

namespace Grid
variable {A l u r δ : ℝ} (g : Grid A l u r δ)

def side (c K : ℝ) (i j : g.Keys) :=
  if j.1 = i.1 then c*decay ((j.2.val:ℤ)-i.2.val)+K*δ else 0

theorem side_cost {c K : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ K) (i : g.Keys) :
    ∑ j, g.side c K i j ≤ c*zeta+K*((u+1)*r) := by
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i.1]
  · simp only [side,if_true,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (integer _ _) hc
    · linarith [mul_le_mul_of_nonneg_left (g.one i.1).2 hk]
  · intro j _ hj
    simp [side,hj]
  · simp

end Grid

#print axioms decay_nn
#print axioms integer
#print axioms spacing
#print axioms Grid.side_cost
end SixBirdsBH.Closure.Smoothness.CompactReader
