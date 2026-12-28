import SixBirdsBH.Singularity.FormationRadialJets
import SixBirdsBH.Singularity.FormationSourceRows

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
def out (_ : Mean e a d u η) (t r : ℝ) :=
  Rows.kk r (e.B (t,r)) ((e.plant a).C d (t,r)) (lapseSlope e t r)
    (deriv (fun v => (e.plant a).M d v r) t)
def inn (_ : Mean e a d u η) (t r : ℝ) := Rows.nn r (lapseSlope e t r)
def mix (_ : Mean e a d u η) (t r : ℝ) :=
  Rows.angular r ((e.plant a).C d (t,r)) (cJet e a d t r)
    (lapseSlope e t r) (deriv (lapseSlope e t) r) (deriv (density e a d t) r)

theorem available_rows (hk : f.s.k ≤ 1/2) (hz : e.ζ ≤ 1/4)
    (hs : 3*f.s.L*a ≤ 1) (ht : dist t (f.S+8) ≤ 2*η) (hr : r ∈ window) :
    Rows.c*μ/η ≤ m.out t r ∧ Rows.c*(e.ζ*μ) ≤ m.inn t r ∧ Rows.c*μ ≤ m.mix t r := by
  obtain ⟨_,h⟩ := m.admissible
  have hm := h.stock.1
  obtain ⟨hb,hc,h₁⟩ := m.axis ht hr
  have he := e.small.1
  have ho := (f.s.shape_bounds r).1
  have hp : 0 < r := by linarith [hr.1]
  rw [out,inn,mix,slope,lapse_jet,m.density_jet hs ht hr]
  exact ⟨Rows.outgoing hm m.pos hr hb (by positivity) (m.paid hk ht hr).2,
         Rows.ingoing hm he hr (f.s.floor hr),
         Rows.mixed hm ⟨he,hz⟩ hr ⟨by linarith,h₁⟩ (m.c_jet hs ht hr) (m.stock_left ht)
           ho.le (f.s.strict_drop hr)⟩

def affordable (m : Mean e a d u η) (t r : ℝ) :=
  0 < m.out t r ∧ 0 < m.inn t r ∧ 0 < m.mix t r ∧
  3/2*(m.k t r)^2 ≤ m.out t r/4 ∧ 3/2*(m.n t r)^2 ≤ m.inn t r/4 ∧
  |3/2*m.k t r*m.n t r| ≤ m.mix t r/4

theorem reserved {C : ℝ} (hb : CutoffBounds C) (hl : Good f l) (he : η = l*(e.ζ*μ))
    (hc : 6*(Source.price f C)^2*(e.ζ*μ) ≤ Rows.c)
    (hc' : 6*(Source.price f C)^2*e.ζ ≤ Rows.c*l)
    (hk : f.s.k ≤ 1/2) (hz : e.ζ ≤ 1/4)
    (hs : 3*f.s.L*a ≤ 1) (ht : dist t (f.S+8) ≤ 2*η) (hr : r ∈ window) :
    m.affordable t r := by
  obtain ⟨_,h⟩ := m.admissible
  have hm := h.stock.1
  have ho := Rows.pos
  have hζ := e.small.1
  have hη := m.pos
  obtain ⟨ha,hb',hd⟩ := m.available_rows hk hz hs ht hr
  obtain ⟨hv,hu,hw⟩ := m.costs hb hl he hc hc' ht hr
  exact ⟨lt_of_lt_of_le (by positivity) ha,lt_of_lt_of_le (by positivity) hb',
    lt_of_lt_of_le (by positivity) hd, hv.trans (by linarith),hu.trans (by linarith),
    hw.trans (by linarith)⟩

end Mean

end Source
end Plant

#print axioms Plant.Source.Mean.available_rows
#print axioms Plant.Source.Mean.reserved
end SixBirdsBH.Singularity.Formation
