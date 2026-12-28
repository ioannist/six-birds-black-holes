import SixBirdsBH.Replica.Gravitational.ThermalWindowEarly
import SixBirdsBH.Replica.Gravitational.ThermalWindowConstant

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
theorem joint (hs : m.Spectrum d (v.y 0)) {e : ℝ} (he : 0 < e)
    (hu : e ≤ d.ceiling) (hc : |f.η| = d.q e) :
    (∀ ν : ℝ, 0 < ν → d.response ν =
      ENNReal.ofReal (exp (-d.β*ν)) * d.response (-ν)) ∧
    (∀ i, v.Loss w d e i) ∧
    (∀ {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℂ J] (D : Decoder f J),
      (∀ t : ℝ, 0 ≤ t → D.overlap v t ≤ 1/4 + min 1 (|f.η| * t)) ∧
      D.overlap v (d.clock e) ≤ 1/4 + √e / d.μ^22 ∧
      ∀ a t : ℝ, 0 ≤ t → 1/4+a ≤ D.overlap v t → a/e*d.μ^44 ≤ t) := by
  obtain ⟨h0,hg⟩ := le_min_iff.mp hu
  refine ⟨fun _ h => d.detailed h,v.charged w d hs he h0 hc hg,?_⟩
  intro J _ _ D
  exact ⟨fun _ ht => D.early v ht,D.at_cooling v d he hc,fun _ _ => D.access v d he hc⟩

end Seeds

#print axioms Seeds.joint
end SixBirdsBH.Replica.Gravitational.ThermalWindow
