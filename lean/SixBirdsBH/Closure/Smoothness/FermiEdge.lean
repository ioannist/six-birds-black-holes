import SixBirdsBH.Closure.Smoothness.FermiRestriction
import SixBirdsBH.Closure.Smoothness.FermiStop
import SixBirdsBH.Closure.Smoothness.FermiProper

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Flight
variable {s : Data} {q T : ℝ} (p : Flight s q T)

def Arrives : Prop := ∃ t ∈ Ioc 0 T, t ≤ p.P ∧ p.ξ t = s.δ q ∧
  (∀ z ∈ Ico 0 t, p.ξ z < s.δ q) ∧
  (∀ z ∈ Icc 0 t, p.x 0*Real.cosh (Real.sqrt s.k*z) ≤ p.x z ∧
     p.v z ∈ Ico (0:ℝ) (s.b*p.x z) ∧ |p.v z| < p.N z/2) ∧
  (∫ z in (0:ℝ)..t, Real.sqrt ((p.N z)^2 - (p.v z)^2) / p.F z) ∈ Ioc 0 (2*T)

theorem arrival (h : s.Ready q) (hd : s.δ q/s.m ≤ p.x 0*Real.cosh (Real.sqrt s.k*T)) :
    p.Arrives := by
  obtain ⟨w,ht,hx,hv,hy,hn,hf⟩ := p.truncate
  rw [← hx] at hd
  obtain ⟨hp,he⟩ := w.hit h hd
  unfold Arrives
  rw [← hx,← hv,← hy,← hn,← hf]
  refine ⟨w.stop,⟨hp,w.duration.2⟩,ht,he,w.earlier,?_,?_⟩
  · intro z hz
    exact ⟨w.stretch h hz,⟨w.outward h hz,w.barrier h hz⟩,
      (w.cone h hz).trans_le (by linarith [(w.point h hz).1.1])⟩
  · change w.time ∈ Ioc 0 (2*T)
    obtain ⟨hl,hu⟩ := w.proper h
    exact ⟨by linarith,by linarith [w.duration.2]⟩

end Flight

/-- The order of quantifiers includes displacements that depend
on the selected member. No extra lower bound on starting distance. -/
theorem history (s : Data) {c ℓ : ℝ} (hc : 0 < c) (hl : 0 < ℓ) (C : ℝ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ),
    let q := (tiedPhysicalMass a c)⁻¹
    (∀ R E L : ℝ, 0 < L → |R| ≤ C*q^2 → |E| ≤ C*q^2 →
      let H := amplitude R L * deriv (s.p.slope (s.δ q)) 0 * L
      let normalized := (R + 6*H) * tiedPhysicalMass a c ^ 2
      normalized = (physical a c ℓ/ℓ)^2 ∧
      ℓ^2 * (normalized / (physical a c ℓ)^2) = 1 ∧
      0 < 1/6-7*(C*q^2)/6 ∧ 1/6-7*(C*q^2)/6 ≤ -(E-H)) ∧
    ∀ T, ∀ p : Flight s q T, s.δ q/s.m ≤ p.x 0*Real.cosh (Real.sqrt s.k*T) →
      p.Arrives := by
  have hh : ∀ᶠ q in 𝓝[>] (0:ℝ), C*q^2 < (1:ℝ)/7 :=
    ((show Continuous (fun q : ℝ => C*q^2) by fun_prop).continuousAt
      (x:=0) |>.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,(inverse_scale hc).eventually (s.cofinal.and hh)]
    with a ha h
  exact ⟨fun R E L hl' hr he => event ha hc hl s.p _ R E L hl' hr he h.2,
    fun _ p hd => p.arrival h.1 hd⟩

#print axioms Flight.arrival
#print axioms history
end SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
