import SixBirdsBH.Closure.Smoothness.FermiClockJets

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

/-- Radial Christoffel equation in the non-affine Fermi time. -/
def force (N Nx Nt Lx Lt v : ℝ) :=
  -N*Nx + Nt/N*v + 2*Nx/N*v^2 + (N^2-v^2)*(Lx+Lt/N^2*v)

def correction (N Nx Nt Lt v : ℝ) :=
  Nx*(-N+2*v^2/N) + Nt*(v/N) + Lt*((N^2-v^2)/N^2*v)

theorem split (N Nx Nt Lx Lt v : ℝ) (hp : 0 < N) :
    force N Nx Nt Lx Lt v = (N^2-v^2)*Lx + correction N Nx Nt Lt v := by
  unfold force correction
  field_simp
  ring

theorem coefficients {N v : ℝ} (hn : N ∈ Icc (1/2:ℝ) 2) (hv : |v| ≤ 1/4) :
    3/16 ≤ N^2-v^2 ∧ N^2-v^2 ≤ 4 ∧ |-N+2*v^2/N| ≤ 2 ∧
    |v/N| ≤ 1 ∧ |(N^2-v^2)/N^2*v| ≤ 1 := by
  have hh : 0 < N := by linarith [hn.1]
  have h₀ : v^2 ≤ (1/4:ℝ)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg v) hv 2
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hn.1 2
  have hu := pow_le_pow_left₀ hh.le hn.2 2
  have hm : 0 ≤ N^2-v^2 := by linarith
  refine ⟨by linarith,by linarith [sq_nonneg v],abs_le.mpr ⟨?_,?_⟩,?_,?_⟩
  · linarith [hn.2,show 0 ≤ 2*v^2/N by positivity]
  · have h : 2*v^2/N ≤ N := (div_le_iff₀ hh).mpr (by nlinarith)
    linarith
  · rw [abs_div,abs_of_pos hh,div_le_iff₀ hh]
    linarith [hn.1]
  · rw [abs_mul,abs_of_nonneg (div_nonneg hm (sq_nonneg _))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀
      (sub_le_self _ (sq_nonneg v)) (sq_nonneg _))).trans (by linarith)

namespace Jet
variable {s : Data} {q x : ℝ} (j : Jet s q x)
theorem error (h : s.Ready q) (hx : x ∈ Icc 0 (s.X q)) (hy : j.Y x ≤ s.δ q)
    {v : ℝ} (hv : |v| ≤ 1/4) :
    |correction j.N j.Nx j.Nt j.Lt v| ≤ s.k*x := by
  obtain ⟨hn,h₁,h₂⟩ := j.lapse_bounds h hx
  obtain ⟨_,_,ha,hb,hc⟩ := coefficients hn hv
  have hz := hx.1
  have hq := h.small.1
  have hd := s.dp
  have hl := j.time_bound h hx hy
  unfold correction
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  have hs := mul_le_mul h₁ ha (abs_nonneg _) (by positivity)
  have ht := (mul_le_of_le_one_right (abs_nonneg _) hb).trans h₂
  have hu := (mul_le_of_le_one_right (abs_nonneg _) hc).trans hl
  have hx₂ : x^2 ≤ x := by nlinarith [hx.2.trans h.radius]
  have h₃ := mul_le_mul_of_nonneg_right hx₂ (show 0 ≤ s.D^3*q by positivity)
  have h₄ := mul_le_mul_of_nonneg_right s.cube (show 0 ≤ x*q by positivity)
  linarith only [hs,ht,hu,h₃,h₄,mul_le_mul_of_nonneg_right h.error hz,
    show 0 ≤ s.D^3*q*x by positivity]
end Jet

#print axioms split
#print axioms coefficients
#print axioms Jet.error
end SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
