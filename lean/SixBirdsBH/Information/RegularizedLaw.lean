import SixBirdsBH.Information.DeterministicDeficit

noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Information

variable {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]

/-- Smoothing is on the fixed entropy alphabet, never the reached set. -/
def regularizedPoint (a : Z) (η : ℝ) (hη : 0<η) (hη1 : η<1) : FiniteLaw Z where
  mass z := (if z=a then 1-η else 0)+η/Fintype.card Z
  nonneg z := by
    have hn : (0 : ℝ)<Fintype.card Z := by exact_mod_cast Fintype.card_pos
    have hb : 0<1-η := sub_pos.mpr hη1
    split_ifs <;> positivity
  total := by
    have hn : (Fintype.card Z : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
    ring

def mismatchCost (N : ℕ) (η : ℝ) : ℝ := Real.log (N/η)
def matchCost (N : ℕ) (η : ℝ) : ℝ := -Real.log (1-η+η/N)

theorem regularizedPoint_pos (a z : Z) (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    0<(regularizedPoint a η hη hη1).mass z := by
  have hn : (0 : ℝ)<Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hb : 0<1-η := sub_pos.mpr hη1
  simp only [regularizedPoint]
  split_ifs <;> positivity

theorem mismatchCost_eq_neg_log (N : ℕ) (hN : 0<N) (η : ℝ) (hη : 0<η) :
    mismatchCost N η = -Real.log (η/N) := by
  have hn : (N : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hN
  simp only [mismatchCost,Real.log_div (ne_of_gt hη) hn,Real.log_div hn (ne_of_gt hη)]
  ring

/-- Ordinary log KL equals cross entropy minus entropy under actual finite
support containment, including zero/zero entries. -/
theorem logSum_cross_entropy (p q : FiniteLaw Z) (hs : SupportedBy p q) :
    logSum p q = -p.entropy-∑ z,p.mass z*Real.log (q.mass z) := by
  have he (z : Z) : p.mass z*Real.log (p.mass z/q.mass z) =
      p.mass z*Real.log (p.mass z)-p.mass z*Real.log (q.mass z) := by
    by_cases hp : p.mass z=0
    · simp [hp]
    · have hq : q.mass z≠0 := fun h => hp (hs z h)
      rw [Real.log_div hp hq,mul_sub]
  simp only [logSum,he,Finset.sum_sub_distrib,FiniteLaw.entropy,neg_neg]

/-- A source-supported two-level row law. Outside the source support the
kernel can have zero mass; this is essential for clock-preserving smoothing. -/
theorem logSum_two_level (p q : FiniteLaw Z) (a : Z) (low high : ℝ)
    (hlow : 0<low) (hhigh : 0<high)
    (hrow : ∀ z,p.mass z≠0 → q.mass z=if z=a then high else low) :
    logSum p q = (1-p.mass a)*(-Real.log low)+p.mass a*(-Real.log high)-p.entropy := by
  have hs : SupportedBy p q := by
    intro z hz
    by_contra hp
    have hm := hrow z hp
    rw [hz] at hm
    split_ifs at hm <;> linarith
  rw [logSum_cross_entropy p q hs]
  have hterm (z : Z) : p.mass z*Real.log (q.mass z) =
      p.mass z*Real.log low + if z=a then p.mass z*(Real.log high-Real.log low) else 0 := by
    by_cases hp : p.mass z=0
    · simp [hp]
    · rw [hrow z hp]
      by_cases hz : z=a <;> simp [hz] <;> ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,p.total]
  simp only [one_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem logSum_regularizedPoint (p : FiniteLaw Z) (a : Z) (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    logSum p (regularizedPoint a η hη hη1) =
      (1-p.mass a)*mismatchCost (Fintype.card Z) η +
        p.mass a*matchCost (Fintype.card Z) η-p.entropy := by
  have hn : (0 : ℝ)<Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hlow : 0<η/(Fintype.card Z : ℝ) := div_pos hη hn
  have hhigh : 0<1-η+η/(Fintype.card Z : ℝ) := add_pos (sub_pos.mpr hη1) hlow
  rw [logSum_two_level p (regularizedPoint a η hη hη1) a _ _ hlow hhigh]
  · rw [mismatchCost_eq_neg_log _ Fintype.card_pos _ hη]
    rfl
  · intro z _
    by_cases hz : z=a <;> simp [regularizedPoint,hz]

theorem regularizedPoint_supported (p : FiniteLaw Z) (a : Z) (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    SupportedBy p (regularizedPoint a η hη hη1) := by
  intro z hz
  exact ((ne_of_gt (regularizedPoint_pos a z η hη hη1)) hz).elim

end SixBirdsBH.Information
