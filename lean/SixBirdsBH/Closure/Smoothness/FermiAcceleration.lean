import SixBirdsBH.Closure.Smoothness.FermiConformal
import SixBirdsBH.Closure.Smoothness.FermiForce

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Jet
variable {s : Data} {q x : ℝ} (j : Jet s q x)

def acceleration (v : ℝ) := force j.N j.Nx j.Nt j.Lx j.Lt v

theorem acceleration_bounds (h : s.Ready q) (hx : x ∈ Icc 0 (s.X q)) (hy : j.Y x ≤ s.δ q)
    {v : ℝ} (hv : |v| ≤ 1/4) :
    s.k*x ≤ j.acceleration v ∧ j.acceleration v ≤ s.K*x := by
  have hn := (j.lapse_bounds h hx).1
  obtain ⟨hl,hu,_⟩ := coefficients hn hv
  obtain ⟨he,hf⟩ := j.space_bound h hx hy
  have herr := abs_le.mp (j.error h hx hy hv)
  have hz := hx.1
  have hd := s.dp
  have hp := mul_nonneg s.cp.le hz
  have hs := mul_le_mul hl he hp (by linarith)
  have ht := mul_le_mul hu hf (hp.trans he) (by norm_num)
  have hk : s.k = 3*s.c/32 := rfl
  rw [acceleration,split _ _ _ _ _ _ (by linarith [hn.1])]
  constructor
  · linarith only [hs,herr.1,congrArg (fun z => z*x) hk]
  · unfold Data.K; linarith only [ht,herr.2]
end Jet

/-- Truncate the actual geodesic inside the smooth chart at the first
boundary of a closed compact box, or the end of the available time.
The terminal disjunction allows any of the four spatial or speed faces. -/
structure Segment (s : Data) (q T : ℝ) where
  stop : ℝ
  duration : stop ∈ Icc 0 T
  x : ℝ → ℝ
  v : ℝ → ℝ
  𝒜 : ℝ → ℝ
  N : ℝ → ℝ
  F : ℝ → ℝ
  ξ : ℝ → ℝ
  start : 0 < x 0
  inside : ξ 0 < s.δ q
  rest : v 0 = 0
  xd : ∀ t ∈ Icc 0 stop, HasDerivAt x (v t) t
  vd : ∀ t ∈ Icc 0 stop, HasDerivAt v (𝒜 t) t
  nc : ContinuousOn N (Icc 0 stop)
  fc : ContinuousOn F (Icc 0 stop)
  jets : ∀ t ∈ Icc 0 stop, ∃ j : Jet s q (x t),
    N t = j.N ∧ F t = j.F ∧ ξ t = j.Y (x t) ∧ 𝒜 t = j.acceleration (v t)
  box : ∀ t ∈ Icc 0 stop, x t ∈ Icc 0 (s.X q) ∧ |v t| ≤ 1/4 ∧ ξ t ≤ s.δ q
  earlier : ∀ t ∈ Ico 0 stop, ξ t < s.δ q
  face : stop = T ∨ x stop = 0 ∨ x stop = s.X q ∨ |v stop| = 1/4 ∨ ξ stop = s.δ q

#print axioms Jet.acceleration_bounds
end SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
