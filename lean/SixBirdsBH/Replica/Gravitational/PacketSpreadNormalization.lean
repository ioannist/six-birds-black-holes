import SixBirdsBH.Replica.Gravitational.PacketSpreadChart
import SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem normalization (b : Band) {p : ι → ℝ → ℝ} (hp : ∀ i, Continuous (p i)) :
    (∫ x, (detAt p x)^2 ∂b.joint ι) = ((Fintype.card ι).factorial : ℝ) * (b.mass p).det := by
  simp only [sq,detAt,Band.joint,Band.mass,Band.moments,mul_one]
  exact CanonicalPacketTilt.integral_det_mul_det b.μ p p fun i j => b.ok ((hp i).mul (hp j))

#print axioms normalization
end SixBirdsBH.Replica.Gravitational.PacketSpread
