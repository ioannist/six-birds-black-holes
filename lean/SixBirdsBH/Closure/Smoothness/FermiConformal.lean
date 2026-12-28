import SixBirdsBH.Closure.Smoothness.FermiJet

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Jet
variable {s : Data} {q x : ℝ} (j : Jet s q x)

theorem log_derivative {A Y : ℝ → ℝ} {a z t : ℝ}
    (h : s.Ready q) (hx : x ∈ Icc 0 (s.X q)) (hy : j.Y x ≤ s.δ q)
    (hA : HasDerivAt A a t) (hY : HasDerivAt Y z t)
    (ha : A t = j.A) (hz : Y t = j.Y x) :
    HasDerivAt (fun u => Real.log (1 + A u * s.p.f (s.δ q) (Y u)))
      ((a*s.p.f (s.δ q) (j.Y x) + j.A*(s.p.slope (s.δ q) (j.Y x)*z))/j.F) t := by
  have hh := (hA.mul ((s.p.first (s.δ q) (Y t)).comp t hY)).const_add 1
  have hp := zero_lt_one.trans_le (j.factor h hx hy).1
  have hn : 1 + A t * s.p.f (s.δ q) (Y t) ≠ 0 := by rw [ha,hz]; exact hp.ne'
  simpa only [Function.comp_def,Pi.mul_apply,ha,hz,F] using hh.log hn

theorem space_bound (h : s.Ready q) (hx : x ∈ Icc 0 (s.X q)) (hy : j.Y x ≤ s.δ q) :
    s.c*x ≤ j.Lx ∧ j.Lx ≤ 2*s.D^3*x := by
  have ha := s.dp
  have hp := s.floor
  have hs := s.slope
  have he := s.near.1
  have hz := hx.1
  have hq := h.small.1
  obtain ⟨hf,hu⟩ := j.shape h hx hy
  have hd := (j.limits hx).2.2
  have hb := j.factor h hx hy
  have hF := zero_lt_one.trans_le hb.1
  have hm := show x^2 ≤ x by nlinarith [hx.2.trans h.radius]
  have hs₀ : 0 ≤ s.η * (s.m*x)/2 := by positivity
  have hl := mul_le_mul j.level.1 (mul_le_mul hu.1 hd.1 hs.le (hs₀.trans hu.1))
    (mul_nonneg hs₀ hs.le) (s.floor.le.trans j.level.1)
  have ht := mul_le_mul j.level.2 (mul_le_mul hu.2 hd.2 (hs.le.trans hd.1)
    (mul_nonneg ha.le hz)) (mul_nonneg (hs₀.trans hu.1) (hs.le.trans hd.1)) ha.le
  have herr := mul_le_mul j.space hf.2 hf.1 (mul_nonneg ha.le hq.le)
  rw [← abs_of_nonneg hf.1,← abs_mul] at herr
  obtain ⟨h₁,h₂⟩ := abs_le.mp herr
  have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ s.D^3*q by positivity)
  have hlow : 4*s.c*x = s.a*(s.η*(s.m*x)/2*s.m) := by unfold Data.c; ring
  unfold Lx
  constructor
  · rw [le_div_iff₀ hF]
    linarith only [mul_le_mul_of_nonneg_left hb.2 (mul_nonneg s.cp.le hz),
      mul_le_mul_of_nonneg_right h.principal hz,hh,h₁,hl,hlow,mul_nonneg s.cp.le hz]
  · rw [div_le_iff₀ hF]
    linarith only [mul_le_mul_of_nonneg_left hb.1 (show 0 ≤ 2*s.D^3*x by positivity),
      mul_le_mul_of_nonneg_left h.small.2 (show 0 ≤ s.D^3*x by positivity),hh,h₂,ht]
end Jet

#print axioms Jet.log_derivative
#print axioms Jet.space_bound
end SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
