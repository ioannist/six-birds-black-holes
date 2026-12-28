import SixBirdsBH.Limits.EarlyClassical.Second

/-! UNCHECKED until focused receipt. The actual moment scalar ratio, separate
from the source incidence and actual recovery-time applicability. -/
noncomputable section
namespace SixBirdsBH.Limits.EarlyClassical

def firstScalar (N : ℝ) : ℝ := (N/2)*((N/4-1)/(N^2-1))
def secondScalar (N : ℝ) : ℝ := firstScalar N+
  (N/2)*(N/2-1)*(((N/4-1)*(N/8-2))/((N^2-1)*(N^2/2-2)))

theorem firstScalar_formula (N : ℝ) (hN:16≤N) :
    firstScalar N=N*(N-4)/(8*(N^2-1)) := by
  unfold firstScalar
  have h : N^2-1≠0 := by nlinarith
  field_simp [h]
  <;> ring

theorem secondScalar_formula (N : ℝ) (hN:16≤N) :
    secondScalar N=9*N^2*(N-4)/(64*(N^2-1)*(N+2)) := by
  unfold secondScalar firstScalar
  have h1 : N^2-1≠0 := by nlinarith
  have h2 : N^2/2-2≠0 := by nlinarith
  have h3 : N+2≠0 := by linarith
  have h4 : N^2-4≠0 := by nlinarith
  have hd : N^2/2-2=(N^2-4)/2 := by ring
  rw [hd]
  field_simp [h1,h3,h4]
  <;> ring

theorem secondScalar_positive (N : ℝ) (hN:16≤N) : 0<secondScalar N := by
  rw [secondScalar_formula N hN]
  have h1 : 0<N := by linarith
  have h2 : 0<N-4 := by linarith
  have h3 : 0<N^2-1 := by nlinarith
  exact div_pos (by positivity) (by positivity)

theorem early_classical_scalar_ratio (N : ℝ) (hN:16≤N) :
    (firstScalar N)^2/secondScalar N=(N-4)*(N+2)/(9*(N^2-1)) := by
  rw [firstScalar_formula N hN,secondScalar_formula N hN]
  have h1 : N≠0 := by linarith
  have h2 : N-4≠0 := by linarith
  have h3 : N^2-1≠0 := by nlinarith
  have h4 : N+2≠0 := by linarith
  field_simp [h1,h2,h3,h4]
  <;> ring

theorem early_classical_scalar_deficit (N : ℝ) (hN:16≤N) :
    (N-4)*(N+2)/(9*(N^2-1))=1/9-(2*N+7)/(9*(N^2-1)) := by
  have h : N^2-1≠0 := by nlinarith
  field_simp [h]
  <;> ring

theorem early_classical_scalar_lower (N : ℝ) (hN:16≤N) :
    1/9-1/N≤(N-4)*(N+2)/(9*(N^2-1)) := by
  rw [early_classical_scalar_deficit N hN]
  have h1 : 0<N := by linarith
  have h2 : 0<9*(N^2-1) := by nlinarith
  have h3 : (2*N+7)/(9*(N^2-1))≤1/N := by
    apply (div_le_div_iff₀ h2 h1).2
    nlinarith [sq_nonneg (N-1)]
  linarith

#print axioms firstScalar_formula
#print axioms secondScalar_formula
#print axioms secondScalar_positive
#print axioms early_classical_scalar_ratio
#print axioms early_classical_scalar_lower
end SixBirdsBH.Limits.EarlyClassical
