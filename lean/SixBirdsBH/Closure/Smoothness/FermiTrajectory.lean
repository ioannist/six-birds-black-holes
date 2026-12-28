import SixBirdsBH.Closure.Smoothness.FermiAcceleration

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

/-- A local spacetime geodesic in a padded chart. Continuation is
needed only up to the end of the chart interval or outside the
smaller open test box. No monotonicity or cone conclusion is given. -/
structure Flight (s : Data) (q T : ℝ) where
  P : ℝ
  duration : P ∈ Icc 0 T
  x : ℝ → ℝ
  v : ℝ → ℝ
  𝒜 : ℝ → ℝ
  N : ℝ → ℝ
  F : ℝ → ℝ
  ξ : ℝ → ℝ
  start : 0 < x 0
  inside : ξ 0 < s.δ q
  radius : ∃ u : ℝ → ℝ, u 0 = 0 ∧ u (x 0) = ξ 0 ∧
    ∀ z ∈ Icc 0 (x 0), ∃ d ∈ Icc s.m s.D, HasDerivAt u d z
  rest : v 0 = 0
  xd : ∀ t ∈ Icc 0 P, HasDerivAt x (v t) t
  vd : ∀ t ∈ Icc 0 P, HasDerivAt v (𝒜 t) t
  nc : ContinuousOn N (Icc 0 P)
  fc : ContinuousOn F (Icc 0 P)
  yc : ContinuousOn ξ (Icc 0 P)
  jets : ∀ t ∈ Icc 0 P, x t ∈ Icc 0 (s.X q) → |v t| ≤ 1/4 → ξ t ≤ s.δ q →
    ∃ j : Jet s q (x t), N t = j.N ∧ F t = j.F ∧ ξ t = j.Y (x t) ∧
      𝒜 t = j.acceleration (v t)
  local_chart : P = T ∨ x P ≤ 0 ∨ s.X q ≤ x P ∨ 1/4 ≤ |v P| ∨ s.δ q ≤ ξ P

namespace Flight
variable {s : Data} {q T : ℝ} (p : Flight s q T)

def slack (t : ℝ) := min (min (p.x t) (s.X q - p.x t))
  (min (1/4 - |p.v t|) (s.δ q - p.ξ t))

theorem open_start : 0 < p.slack 0 := by
  obtain ⟨u,h₀,he,h⟩ := p.radius
  have hh := (compare p.start.le h₀ h).1
  rw [he,mul_comm] at hh
  have hx : p.x 0 < s.X q := (lt_div_iff₀ s.slope).mpr (hh.trans_lt p.inside)
  exact lt_min (lt_min p.start (sub_pos.mpr hx))
    (lt_min (by rw [p.rest]; norm_num) (sub_pos.mpr p.inside))

theorem regular : ContinuousOn p.slack (Icc 0 p.P) := by
  have hx : ContinuousOn p.x (Icc 0 p.P) :=
    fun z hz => (p.xd z hz).continuousAt.continuousWithinAt
  have hv : ContinuousOn p.v (Icc 0 p.P) :=
    fun z hz => (p.vd z hz).continuousAt.continuousWithinAt
  exact (hx.inf (continuousOn_const.sub hx)).inf
    ((continuousOn_const.sub hv.abs).inf (continuousOn_const.sub p.yc))

theorem terminal : p.P = T ∨ p.slack p.P ≤ 0 := by
  simpa only [slack,min_le_iff,sub_nonpos,or_assoc] using p.local_chart

end Flight

#print axioms Flight.open_start
#print axioms Flight.regular
#print axioms Flight.terminal
end SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
