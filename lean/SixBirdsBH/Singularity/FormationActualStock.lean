import SixBirdsBH.Singularity.FormationHeldMember
import SixBirdsBH.Singularity.MatchedSourceRadialOffset

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
open SixBirdsBH.Singularity.MatchedSource.Weyl
open SixBirdsBH.Singularity.MatchedSource.Weyl.Radial

namespace Pulse
theorem primitive_eq {S T v₀ : ℝ} (p : Pulse S T) (h : v₀ ≤ S) (v : ℝ) :
    (∫ x in v₀..v, p.rate x) = p.value v := by
  have he := p.early h
  rw [value,intervalIntegral.integral_symm] at he
  have ht := intervalIntegral.integral_add_adjacent_intervals
    (p.regular.intervalIntegrable v₀ S (μ:=volume)) (p.regular.intervalIntegrable S v)
  unfold value
  linarith
end Pulse

namespace Held
variable {f : FrontData} {μ w a t r : ℝ} (e : Held f μ)

theorem agreement {p : Calendar} (hv : p.v₀ ≤ f.S) (hs : p.H = f.H.rate)
    (w : Calendar.Seed) (hu : e.U = w.U) (v : ℝ) :
    f.H.value v = p.prim p.H v ∧ e.remain v = p.remaining w e.h.rate v := by
  rw [remain,Calendar.remaining,Calendar.prim,Calendar.prim,hs,
    f.H.primitive_eq hv]
  have hi := f.H.regular.intervalIntegrable p.v₀ v (μ:=volume)
  have hj := e.h.regular.intervalIntegrable p.v₀ v (μ:=volume)
  rw [intervalIntegral.integral_add (hi.const_mul w.U) (hj.div_const 16),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_div,e.h.primitive_eq hv,
    f.H.primitive_eq hv,hu]
  exact ⟨rfl,rfl⟩

end Held

namespace Profile
variable (s : Profile)

theorem due_far {r : ℝ} (hr : 4 ≤ r) :
    s.due r = Radial.integral 1 s.k r := by
  let G := fun z => s.loss z + Radial.integral 1 s.k z
  have hd (x : ℝ) (hx : 4 ≤ x) : HasDerivAt G 0 x := by
    have hp : 0 < x := by linarith
    refine ((s.dl x).add (Radial.primitive 1 s.slow.1 hp)).congr_deriv ?_
    rw [(s.powers hx).2,Radial.base,show -(s.k+1)-1 = -s.k-2 by ring,Real.rpow_sub hp,
      Real.rpow_neg hp.le,Real.rpow_two]
    field_simp <;> ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=r) (b:=16) (f:=G) (f':=fun _ => 0) (by
      intro x hx
      exact hd x ((le_min hr (by norm_num)).trans hx.1)) intervalIntegrable_const
  have hh : Radial.integral 1 s.k 16 = s.tailLoss := by
    rw [Radial.integral,Profile.tailLoss,show -(1+s.k) = -s.k-1 by ring]
    ring
  simp only [G,intervalIntegral.integral_zero,hh] at he
  unfold due debit
  linarith

end Profile

end Source
end Plant

#print axioms Plant.Source.Pulse.primitive_eq
#print axioms Plant.Source.Held.agreement
#print axioms Plant.Source.Profile.due_far
end SixBirdsBH.Singularity.Formation
