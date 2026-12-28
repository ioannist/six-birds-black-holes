import SixBirdsBH.Closure.Smoothness.FermiJet

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Jet
variable {s : Data} {q x : ℝ} (j : Jet s q x)

theorem time_bound (h : s.Ready q) (hx : x ∈ Icc 0 (s.X q)) (hy : j.Y x ≤ s.δ q) :
    |j.Lt| ≤ 2*s.D^3*x^2*q := by
  obtain ⟨hf,hu⟩ := j.shape h hx hy
  have ha := s.dp
  have hz := hx.1
  have hq := h.small.1
  have he := s.near.1
  have hs := s.slope
  have hf₀ := (j.factor h hx hy).1
  have hp := (s.floor.trans_le j.level.1).le
  have hh : 0 ≤ s.p.slope (s.δ q) (j.Y x) := le_trans (by positivity) hu.1
  unfold Lt
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le hf₀)]
  apply le_trans (div_le_self (abs_nonneg _) hf₀)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hf.1,abs_mul,abs_of_nonneg hp,abs_mul,abs_of_nonneg hh]
  have h₁ := mul_le_mul j.time hf.2 hf.1 (mul_nonneg ha.le hq.le)
  have h₂ := mul_le_mul j.level.2
    (mul_le_mul hu.2 j.drift (abs_nonneg _) (mul_nonneg ha.le hz))
    (mul_nonneg hh (abs_nonneg _)) ha.le
  linarith only [h₁,h₂]

theorem lapse_bounds (h : s.Ready q) (hx : x ∈ Icc 0 (s.X q)) :
    j.N ∈ Icc (1/2:ℝ) 2 ∧ |j.Nx| ≤ s.D*x*q ∧ |j.Nt| ≤ s.D*x*q := by
  have hz := hx.1
  have hu := hx.2.trans h.radius
  have hq := h.small.1
  have hd := s.dp
  have h₁ : x^2 ≤ x := by nlinarith
  have h₂ : q^2 ≤ q := by nlinarith [h.small.2]
  have h₃ : q^3 ≤ q := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right h₂ hq.le).trans (by nlinarith)
  have hg : |j.N-1| ≤ s.D*1*q := by
    refine j.seed.trans ?_
    have h₄ := h₁.trans hu
    gcongr
  rw [mul_one] at hg
  have hh := abs_le.mp (hg.trans h.lapse)
  refine ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,j.step.trans ?_,j.clock.trans ?_⟩ <;> gcongr
end Jet

#print axioms Jet.time_bound
#print axioms Jet.lapse_bounds
end SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
