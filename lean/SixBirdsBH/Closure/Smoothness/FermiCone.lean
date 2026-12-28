import SixBirdsBH.Closure.Smoothness.FermiAcceleration

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Segment
variable {s : Data} {q T t : ℝ} (p : Segment s q T) (h : s.Ready q)
include h

theorem point (ht : t ∈ Icc 0 p.stop) :
    p.N t ∈ Icc (1/2:ℝ) 2 ∧ p.F t ∈ Icc (1:ℝ) 2 ∧
    s.m*p.x t ≤ p.ξ t ∧ s.k*p.x t ≤ p.𝒜 t ∧ p.𝒜 t ≤ s.K*p.x t := by
  obtain ⟨j,hn,hf,hy,ha⟩ := p.jets t ht
  obtain ⟨hx,hv,hh⟩ := p.box t ht
  rw [hy] at hh
  rw [hn,hf,hy,ha]
  exact ⟨(j.lapse_bounds h hx).1,j.factor h hx hh,(j.limits hx).1,
    j.acceleration_bounds h hx hh hv⟩

theorem outward (ht : t ∈ Icc 0 p.stop) : 0 ≤ p.v t := by
  have hm : MonotoneOn p.v (Icc 0 p.stop) := by
    apply increasing
    intro z hz
    exact ⟨_,(mul_nonneg s.kp.le (p.box z hz).1.1).trans
      (p.point h hz).2.2.2.1,p.vd z hz⟩
  exact p.rest ▸ hm ⟨le_rfl,p.duration.1⟩ ht ht.1

theorem positive (ht : t ∈ Icc 0 p.stop) : 0 < p.x t := by
  have hm : MonotoneOn p.x (Icc 0 p.stop) :=
    increasing fun z hz => ⟨_,p.outward h hz,p.xd z hz⟩
  exact p.start.trans_le (hm ⟨le_rfl,p.duration.1⟩ ht ht.1)

theorem barrier (ht : t ∈ Icc 0 p.stop) : p.v t < s.b*p.x t := by
  let w (z : ℝ) := Real.exp (s.b*z)*(s.b*p.x z-p.v z)
  have hm : MonotoneOn w (Icc 0 p.stop) := by
    apply increasing
    intro z hz
    have hu := (p.point h hz).2.2.2.2.trans
      (mul_le_mul_of_nonneg_right s.speed.2.le (p.box z hz).1.1)
    have he : HasDerivAt (fun z => Real.exp (s.b*z)) (Real.exp (s.b*z)*s.b) z := by
      simpa using ((hasDerivAt_id' z).const_mul s.b).exp
    exact ⟨_,mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hu),
      (he.mul (((p.xd z hz).const_mul s.b).sub (p.vd z hz))).congr_deriv (by simp only [Pi.sub_apply]; ring)⟩
  have h₀ : 0 < w 0 := by
    simpa [w,p.rest] using mul_pos s.speed.1 p.start
  exact sub_pos.mp (pos_of_mul_pos_right
    (h₀.trans_le (hm ⟨le_rfl,p.duration.1⟩ ht ht.1)) (Real.exp_pos _).le)

theorem cone (ht : t ∈ Icc 0 p.stop) : |p.v t| < 1/4 := by
  rw [abs_of_nonneg (p.outward h ht)]
  exact (p.barrier h ht).trans_le ((mul_le_mul_of_nonneg_left (p.box t ht).1.2
    s.speed.1.le).trans h.guard.le)
end Segment

#print axioms Segment.point
#print axioms Segment.outward
#print axioms Segment.positive
#print axioms Segment.barrier
#print axioms Segment.cone
end SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
