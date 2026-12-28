import SixBirdsBH.Replica.Gravitational.ThermalWindowMatched
import SixBirdsBH.Replica.Gravitational.ThermalWindowWork

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Seeds
variable {f : Flow H} {m : Meter f} (v : Seeds m)

variable (w : Work m) (d : Family)
def Loss (e : ℝ) (i : Fin 2) : Prop :=
  let T := d.clock e
  let z := v.ψ i
  let E := m.heat T z
  (d.r/32)*e^((3:ℝ)/2)*d.μ^(-70:ℤ) ≤ E ∧
  0 < E ∧ 16*cg^2 ≤ E/f.η^2 ∧
  2*|f.η| * cg*√E ≤ E/2 ∧
  |-f.η * w.form T z| ≤ E/2 ∧
  w.body T z - w.body 0 z ≤ -E/2 ∧ w.body T z - w.body 0 z < 0

theorem charged (hs : m.Spectrum d (v.y 0)) {e : ℝ} (he : 0 < e)
    (h0 : e ≤ (d.r/2304)^2) (hc : |f.η| = d.q e)
    (hg : e ≤ (d.r/(512*cg^2))^2) (i : Fin 2) : v.Loss w d e i := by
  exact thermal_cooling_and_release_work d.r cg d.μ e f.η v.p
    (m.heat (d.clock e) (v.y 0)) (m.heat (d.clock e) (v.ψ i))
    (w.form (d.clock e) (v.ψ i)) (w.body 0 (v.ψ i)) (w.body (d.clock e) (v.ψ i))
    d.r_pos cg_pos d.large he hg (hc.trans (d.q_eq e)) v.bounds.1
    (m.hh_energy d _ v.hh hs he h0 hc) (v.floor i (d.clock e))
    (w.dominate _ _ (v.unit i)) (w.total _ _)

end Seeds

#print axioms Seeds.Loss
#print axioms Seeds.charged
end SixBirdsBH.Replica.Gravitational.ThermalWindow
