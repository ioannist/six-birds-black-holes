import SixBirdsBH.Singularity.FormationNullCollar
import SixBirdsBH.Singularity.MatchedSourcePulse

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
namespace Mean
variable {f : FrontData} {μ w a t r d c K l η : ℝ} {e : Held f μ} {u : ℝ → ℝ}
variable (m : Mean e a d u η)

def k (t r : ℝ) := (m.dv t r + (e.plant a).G d t r * m.dr t r)/e.B (t,r)
def n (t r : ℝ) := -m.dr t r

theorem charges {C : ℝ} (hb : CutoffBounds C) (hl : Good f l) (he : η = l*(e.ζ*μ))
    (ht : dist t (f.S+8) ≤ 2*η) (hr : r ∈ window) :
    |m.k t r| ≤ Source.price f C/l ∧ |m.n t r| ≤ Source.price f C*(e.ζ*μ) := by
  obtain ⟨_,h⟩ := m.admissible
  have hh : e.ζ*μ ∈ Ioc (0:ℝ) 1 :=
    ⟨mul_pos e.small.1 h.stock.1,(mul_le_of_le_one_left h.stock.1.le e.small.2).trans
      (by linarith [h.stock.2.1])⟩
  have hv := m.temporal_bound hb hl he ht r
  have hu := m.radial_bound hb ht hr
  have ho := budget_pos (f:=f) hb
  obtain ⟨hB,hg⟩ := m.cone ht hr
  refine ⟨outward_bill hg hB hh ⟨hl.1,hl.2.1⟩ ho hu hv,?_⟩
  rw [n,abs_neg]
  exact hu.trans (mul_le_mul_of_nonneg_right (by unfold Source.price; linarith) hh.1.le)

open SixBirdsBH.Singularity.MatchedSource
theorem costs {C c : ℝ} (hb : CutoffBounds C) (hl : Good f l) (he : η = l*(e.ζ*μ))
    (hc : 6*(Source.price f C)^2*(e.ζ*μ) ≤ c) (hc' : 6*(Source.price f C)^2*e.ζ ≤ c*l)
    (ht : dist t (f.S+8) ≤ 2*η) (hr : r ∈ window) :
    3/2*(m.k t r)^2 ≤ c*μ/η/4 ∧ 3/2*(m.n t r)^2 ≤ c*(e.ζ*μ)/4 ∧
    |3/2*m.k t r*m.n t r| ≤ c*μ/4 := by
  obtain ⟨_,h⟩ := m.admissible
  obtain ⟨hv,hu⟩ := m.charges hb hl he ht hr
  have hh := Pulse.mean h.stock.1 e.small.1 hl.1 hc hc' hv hu
  rw [Pulse.width,← he] at hh
  exact hh
end Mean

end Source
end Plant

#print axioms Plant.Source.Mean.charges
#print axioms Plant.Source.Mean.costs
end SixBirdsBH.Singularity.Formation
