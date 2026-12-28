import SixBirdsBH.Closure.Smoothness.HeldSectors

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.HeldDiary
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 750000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

namespace Sectors
variable {B : Type} [Fintype B] [DecidableEq B]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {e : Occ B → H} (he : Orthonormal ℂ e)

/-- Actual columns of the annihilator (false) and creator (true) on
the entire one-particle-per-bank code. The local vacuum term has
zero amplitude when the chosen rail is empty. -/
def acted (e : Occ B → H) (s : Bool) (i : B) (r : Qubit) (x : Words B) :=
  (gain s r (x i) : ℂ) • e (next s i r x)

def diag (s : Bool) (r a : Qubit) : ℂ := (bit a r : ℂ) + if s then 1 else 0

theorem gain_sq (s : Bool) (r a : Qubit) :
    (gain s r a : ℂ) * (gain s r a : ℂ) = diag s r a := by
  rw [← Complex.ofReal_mul,← sq,gain,Real.sq_sqrt (by split <;> positivity)]
  cases s <;> simp [diag]

include he

theorem first (s : Bool) (i : B) (r : Qubit) (x y : Words B) :
    ⟪e (code x), acted e s i r y⟫_ℂ = 0 := by
  rw [acted,inner_smul_right,orthonormal_iff_ite.mp he,if_neg (different _ _ _ _ _),mul_zero]

theorem both (s t : Bool) (i j : B) (r : Qubit) (x y : Words B) :
    ⟪acted e s i r x, acted e t j r y⟫_ℂ =
      if i=j ∧ s=t ∧ x=y then diag s r (x i) else 0 := by
  classical
  rw [acted,acted,inner_smul_left,inner_smul_right,orthonormal_iff_ite.mp he,Complex.conj_ofReal]
  by_cases hz : next s i r x = next t j r y
  · obtain ⟨rfl,rfl⟩ := separate hz
    rw [if_pos hz,mul_one]
    by_cases h : x=y
    · subst y
      simp only [gain_sq,if_true,and_self]
    · rw [if_neg (by tauto)]
      by_cases hx : gain s r (x i) = 0
      · simp [hx]
      by_cases hy : gain s r (y i) = 0
      · simp [hy]
      exact False.elim (h (same_word hz hx hy))
  · have hn : ¬ (i=j ∧ s=t ∧ x=y) := by
      rintro ⟨rfl,rfl,rfl⟩
      exact hz rfl
    simp [hz,hn]

theorem order (s t : Bool) (i j : B) (x y : Words B) :
    ∑ r : Qubit, ⟪acted e s i r x, acted e t j r y⟫_ℂ =
      if i=j ∧ s=t ∧ x=y then (if s then 3 else 1) else 0 := by
  simp only [both he,Fin.sum_univ_two]
  by_cases h : i=j ∧ s=t ∧ x=y
  · have ht : (bit (x i) 0 : ℂ) + bit (x i) 1 = 1 := by exact_mod_cast bit_one (x i)
    simp only [if_pos h,diag]
    split <;> linear_combination ht
  · simp [h]

end Sectors

#print axioms Sectors.gain_sq
#print axioms Sectors.first
#print axioms Sectors.both
#print axioms Sectors.order
end SixBirdsBH.Closure.Smoothness.HeldDiary
