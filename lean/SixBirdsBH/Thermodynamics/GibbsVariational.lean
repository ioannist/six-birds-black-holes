import SixBirdsBH.Information.FiniteKL
import Mathlib.Tactic

/-! Variational helpers on the actual repository FiniteLaw/KL. Their
logarithmic recognition premise is instantiated by the normalized exponential
law in Gibbs.lean; feasibility and slackness remain explicit hypotheses. -/
noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsBH.Thermodynamics.GibbsVariational
open SixBirdsBH.Information
variable {K : Type*} [Fintype K]

def meanCost (p : FiniteLaw K) (u : K → ℝ) : ℝ := ∑ i,p.mass i*u i

theorem gibbs_KL_identity (p q : FiniteLaw K) (u : K → ℝ) (lam logZ : ℝ)
    (hq : ∀ i,0<q.mass i)
    (hlog : ∀ i,Real.log (q.mass i) = -lam*u i-logZ) :
    logSum p q = -p.entropy+lam*meanCost p u+logZ := by
  have ht (i : K) : p.mass i*Real.log (p.mass i/q.mass i)=
      p.mass i*Real.log (p.mass i)+lam*(p.mass i*u i)+p.mass i*logZ := by
    by_cases hp : p.mass i=0
    · simp [hp]
    · rw [Real.log_div hp (ne_of_gt (hq i)),hlog i]
      ring
  unfold logSum
  simp_rw [ht]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,p.total]
  simp [FiniteLaw.entropy,meanCost]

theorem gibbs_self_identity (q : FiniteLaw K) (u : K → ℝ) (lam logZ : ℝ)
    (hq : ∀ i,0<q.mass i)
    (hlog : ∀ i,Real.log (q.mass i) = -lam*u i-logZ) :
    0 = -q.entropy+lam*meanCost q u+logZ := by
  have hz : logSum q q=0 := by
    unfold logSum
    apply Finset.sum_eq_zero
    intro i _
    rw [div_self (ne_of_gt (hq i)),Real.log_one,mul_zero]
  rw [← gibbs_KL_identity q q u lam logZ hq hlog,hz]

theorem gibbs_gap (p q : FiniteLaw K) (u : K → ℝ) (lam logZ : ℝ)
    (hq : ∀ i,0<q.mass i)
    (hlog : ∀ i,Real.log (q.mass i) = -lam*u i-logZ) :
    logSum p q=q.entropy-p.entropy+lam*(meanCost p u-meanCost q u) := by
  have hs := gibbs_self_identity q u lam logZ hq hlog
  rw [gibbs_KL_identity p q u lam logZ hq hlog]
  linarith

theorem logSum_zero_iff_of_positive (p q : FiniteLaw K) (hq : ∀ i,0<q.mass i) :
    logSum p q=0 ↔ p=q := by
  have hs : SupportedBy p q := fun i hi => False.elim ((ne_of_gt (hq i)) hi)
  constructor
  · intro hz
    apply (kl_eq_zero_iff p q).mp
    rw [kl_eq_ofReal_logSum p q hs,hz,ENNReal.ofReal_zero]
  · rintro rfl
    rw [← kl_toReal_of_supported p p (fun _ h => h),kl_self,ENNReal.toReal_zero]

/-- The full unique constrained optimum follows from independently checked
positive Gibbs weights, feasibility, nonnegative price and slackness. These
are conditional algebraic helpers, not the five-regime/existence theorem. -/
theorem gibbs_budget_unique (p q : FiniteLaw K) (u : K → ℝ) (lam logZ b : ℝ)
    (hq : ∀ i,0<q.mass i)
    (hlog : ∀ i,Real.log (q.mass i) = -lam*u i-logZ)
    (hlam : 0≤lam) (hp : meanCost p u≤b) (hqfeas : meanCost q u≤b)
    (hslack : lam*(meanCost q u-b)=0) :
    p.entropy≤q.entropy ∧ (p.entropy=q.entropy ↔ p=q) := by
  have hnonneg := logSum_nonneg_of_supported p q
    (fun i hi => False.elim ((ne_of_gt (hq i)) hi))
  have hg := gibbs_gap p q u lam logZ hq hlog
  have hcost := mul_le_mul_of_nonneg_left hp hlam
  have hprice : lam*meanCost q u=lam*b := by nlinarith
  have he : p.entropy≤q.entropy := by nlinarith
  refine ⟨he,?_⟩
  constructor
  · intro hh
    apply (logSum_zero_iff_of_positive p q hq).mp
    nlinarith
  · rintro rfl
    rfl

theorem gibbs_shadow_support (p q : FiniteLaw K) (u : K → ℝ) (lam logZ b b' : ℝ)
    (hq : ∀ i,0<q.mass i)
    (hlog : ∀ i,Real.log (q.mass i) = -lam*u i-logZ)
    (hlam : 0≤lam) (hp : meanCost p u≤b')
    (hslack : lam*(meanCost q u-b)=0) :
    p.entropy≤q.entropy+lam*(b'-b) := by
  have hn := logSum_nonneg_of_supported p q
    (fun i hi => False.elim ((ne_of_gt (hq i)) hi))
  have hg := gibbs_gap p q u lam logZ hq hlog
  have hc := mul_le_mul_of_nonneg_left hp hlam
  nlinarith

end SixBirdsBH.Thermodynamics.GibbsVariational
