import SixBirdsBH.Singularity.RetirementOutsideJet

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1300000

open SixBirdsBH.Closure.Smoothness.NarrowStation
namespace Wide
open Real
variable {b K a r : ℝ} {w : Clock} {p : Frozen}

def slopeAt (p : Frozen) (b a : ℝ) (w : Clock) (u r : ℝ) :=
  share b a w u r*p.slope r

/-- On the whole open exterior the time derivative of the taper
    costs nothing in the angular lower bound. -/
theorem favorable (a u r : ℝ) (w : Clock) (hf : 0 ≤ p.slope r) :
    deriv (fun v => slopeAt p b a w v r) u ≤ 0 := by
  have hw := W_pos b a r
  have hx := mul_pos (w.q_pos u) hw
  have hd := ((sat_deriv _).comp u ((w.q_rate u).mul_const (W b a r))).mul_const (p.slope r)
  apply le_trans (le_of_eq hd.deriv)
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (Shield.slope hx) (mul_nonpos_of_nonpos_of_nonneg (w.falling u) hw.le)) hf

theorem moving (p : Frozen) (h : p.Room) :
    ∃ a : ℝ, 0 < a ∧ a < p.k ∧ ∀ᶠ b in atTop, Wide p b ∧
      ∀ w : Clock, w.Fits → ∀ u r : ℝ, b < r →
      let m := Readout.enclosed p b a w u
      let f := slopeAt p b a w u
      ∀ B : ℝ, 0 < B →
      0 < share b a w u r*p.density r/(2*r^2) ∧
      share b a w u r*p.density r/(2*r^2) ≤ Shield.angular r (m r) (deriv m r)
        (deriv (deriv m) r) (f r) (deriv f r) -
        deriv (fun v => slopeAt p b a w v r) u /B := by
  obtain ⟨a,K,ha,hk,hK,hs⟩ := slower p
  obtain ⟨D,hD⟩ := eventually_atTop.mp ((p.reserves h).and (p.density_rate.1.and p.slope_rate.1))
  refine ⟨a,ha,hk,?_⟩
  filter_upwards [p.wide,eventually_ge_atTop D] with b hb hd
  refine ⟨hb,?_⟩
  intro w hw u r hr m f B hB
  have hh := hD r (hd.trans hr.le)
  obtain ⟨hp,_,_,hn,hf,ht,hl,hg⟩ := hh.1
  have hc : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ p.density x :=
    (eventually_gt_nhds hr).mono fun _ hx => (hD _ (hd.trans hx.le)).2.1.1
  obtain ⟨hz,hz',h₀,h₁⟩ := taper_rate hK hs ha.le hb.t.pos hr.le w u
  have hm := hb.physical_bound hw a u hr.le
  have he := hb.enclosed_radial (w:=w) a u hr hh.2.1.1.continuousAt
  have hg' := hb.enclosed_second a u hr hc hz'
  have hv : w.lam u ∈ Icc (3/4:ℝ) 1 := ⟨(w.safe hw u).le,level hw u⟩
  have hdf : HasDerivAt f (deriv (share b a w u) r*p.slope r+
      share b a w u r*deriv p.slope r) r := hz'.hasDerivAt.mul hh.2.2.1.hasDerivAt
  refine ⟨by positivity,?_⟩
  apply le_sub_iff_add_le.mpr
  refine le_trans (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (favorable a u r w hf.le) hB.le)) ?_
  dsimp only [m]
  rw [he.deriv,hg'.deriv,hdf.deriv]
  rw [← mul_assoc (w.lam u) (share b a w u r) (p.density r)]
  exact Frozen.angular_strip hp hm.1 hm.2 hn.le hf.le ht hl hg hv (share_range _ _ _ _ _) h₀ h₁
end Wide

#print axioms Wide.slopeAt
#print axioms Wide.favorable
#print axioms Wide.moving
end SixBirdsBH.Singularity.Retirement
