import SixBirdsBH.Closure.Smoothness.TrainOverlap

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {D : ℝ}

/-- The whole countable number measurement. -/
structure Law where
  p : ℕ → ℝ
  pos : ∀ n, 0 ≤ p n
  one : HasSum p 1

namespace Law
variable (q : Law)

def pg (z : ℝ) := ∑' n, q.p n*z^n
def Thermal (d : ι → ℝ) :=
  ∀ z ∈ Ioo (0:ℝ) 1, (q.pg z)^2 = ∏ i, factor (d i) z

theorem at_one : Series q.p 1 1 := by simpa [Series] using q.one

theorem at_zero : Series q.p 0 (q.p 0) := by
  unfold Series
  have h := hasSum_ite_eq (0:ℕ) (q.p 0)
  convert h using 1
  funext n
  by_cases hn : n = 0 <;> simp [hn,zero_pow]

theorem at_interior {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    Series q.p z (q.pg z) := by
  exact (q.one.summable.of_nonneg_of_le
    (fun n => mul_nonneg (q.pos n) (pow_nonneg hz.1.le n))
    (fun n => mul_le_of_le_one_right (q.pos n) (pow_le_one₀ hz.1.le hz.2.le))).hasSum

theorem squared (h : q.Thermal d) (hd : ∀ i, |d i| ≤ 1/8) :
    ∀ z ∈ Icc (0:ℝ) 3, Series (join q.p q.p) z (∏ i, factor (d i) z) := by
  obtain ⟨f,hf⟩ := series_prod Finset.univ d hd
  have he : Agree (join q.p q.p) f := by
    intro z hz
    refine ⟨_,joined (q.at_interior hz) (q.at_interior hz),?_⟩
    rw [← sq,h _ hz]
    exact hf z ⟨hz.1.le,by linarith [hz.2]⟩
  rw [he.all (free (joined q.at_one q.at_one)) (free (hf 1 (by norm_num)))]
  exact hf

theorem vacuum (h : q.Thermal d) (hd : ∀ i, |d i| ≤ 1/8) : 0 < q.p 0 := by
  have he := (joined q.at_zero q.at_zero).unique (q.squared h hd 0 (by norm_num))
  have hp : 0 < q.p 0*q.p 0 := he.symm ▸
    Finset.prod_pos (fun i _ => (factor_bound (hd i) le_rfl (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 3)).1)
  exact lt_of_le_of_ne (q.pos 0) (fun h => by rw [← h,zero_mul] at hp;exact (lt_irrefl _ hp))

end Law

#print axioms Law.at_one
#print axioms Law.at_zero
#print axioms Law.at_interior
#print axioms Law.squared
#print axioms Law.vacuum
end SixBirdsBH.Closure.Smoothness.CompactReader
